// xphage_sema — lambda summaries (split from semantic_analyzer.cpp, structural refactor 2026-12-22)
#include <cctype>
#include <climits>
#include "trait_expand.hpp"
#include "semantic_analyzer.hpp"
#include "sema_detail.hpp"
#include "xphage/fn_type.hpp"
#include <sstream>
#include <unordered_set>
#include <algorithm>
#include <functional>
#include <fstream>

namespace xphage::sema {

using diag::Diagnostic;
using diag::Severity;
using namespace detail;


// ── Lambda region summary ───────────────────────────────────
// Research basis: Tofte & Talpin, POPL 1994 (all runtime
// values, including closures, live in regions; region
// inference decides where they may be allocated and when
// the region may be deallocated) and the ML Kit region
// inference algorithm (TOPLAS 1998). A lambda literal whose
// body is visible at the binding site is summarised like a
// pulse: parameters the body stores beyond the call (into a
// captured/global container, a field, a storing or unknown
// callee, or a nested closure's environment) are named, and
// an aggregate result is fresh, a forwarded parameter, or
// unknown. Anything unprovable marks the parameter stored
// — never guessed safe. A closure forwarded through a
// parameter has no visible body and stays unknown.


ASTNodePtr SemanticAnalyzer::returned_receiver_of(
    const ASTNodePtr& call) {
    if (!call || call->kind != NodeKind::CallExpr ||
        call->children.empty() || !call->children[0])
        return nullptr;
    const PulseSummary* cs =
        summary_for_call(call->children[0]);
    if (!cs || !cs->known || cs->calls_unknown ||
        cs->return_receiver_unknown ||
        cs->return_receiver < -1)
        return nullptr;
    // Exactly the receiver on every return path, and the
    // method does not mutate it: the result holds the
    // receiver's closure fields as supplied.
    if (cs->return_receiver == -1) {
        if (cs->mutates_self) return nullptr;
        const ASTNodePtr& callee = call->children[0];
        if (callee->kind == NodeKind::MemberExpr &&
            !callee->children.empty())
            return callee->children[0];
        return nullptr;
    }
    int pi = cs->return_receiver;
    if (cs->mutates_params.count(pi) ||
        cs->escapes_params.count(pi) ||
        cs->stores_params.count(pi))
        return nullptr;
    if ((size_t)pi + 1 < call->children.size())
        return call->children[pi + 1];
    return nullptr;
}

ASTNodePtr SemanticAnalyzer::closure_field_lambda_of(
    const ASTNodePtr& expr) {
    if (!expr || expr->kind != NodeKind::MemberExpr)
        return nullptr;
    auto [root, path] = lys_member_path(expr);
    if (!root.empty()) {
        if (auto* sym = symtab_.lookup(root)) {
            auto fit = sym->field_lambda_literals.find(path);
            if (fit != sym->field_lambda_literals.end())
                return fit->second;
        }
        return nullptr;
    }
    // Returned-receiver root: `h.me().score`,
    // `pick(w).outer.inner.handler.score` — any number
    // of field segments above the call; the supplied
    // value's field-path summaries resolve the whole
    // path, however deep the supplied value itself was
    // extracted (`pick(w.outer.inner.handler).score`).
    std::string field_path;
    ASTNodePtr base = expr;
    while (base && base->kind == NodeKind::MemberExpr &&
           !base->children.empty() && base->children[0]) {
        field_path = field_path.empty()
                         ? base->value
                         : base->value + "." + field_path;
        base = base->children[0];
    }
    // Direct tuple literal root: `(h, 7).0.score` —
    // the literal's index-path summaries resolve the
    // whole path, like a bound tuple's.
    if (base && base->kind == NodeKind::TupleExpr) {
        Symbol tmp;
        note_field_lambda_literals(tmp, base);
        auto fit = tmp.field_lambda_literals.find(field_path);
        if (fit != tmp.field_lambda_literals.end())
            return fit->second;
        return nullptr;
    }
    if (!base || base->kind != NodeKind::CallExpr)
        return nullptr;
    // Vec-element root: `hs.get(0).score` — every element
    // the Vec may hold agrees on this field closure.
    if (ASTNodePtr lam =
            elem_field_lambda_of(base, field_path))
        return lam;
    ASTNodePtr supplied = returned_receiver_of(base);
    if (!supplied) return nullptr;
    Symbol tmp;
    note_field_lambda_literals(tmp, supplied);
    auto fit = tmp.field_lambda_literals.find(field_path);
    if (fit != tmp.field_lambda_literals.end())
        return fit->second;
    return nullptr;
}

ASTNodePtr SemanticAnalyzer::returned_lambda_of(
    const ASTNodePtr& call) {
    if (!call || call->kind != NodeKind::CallExpr ||
        call->children.empty())
        return nullptr;
    const PulseSummary* cs =
        summary_for_call(call->children[0]);
    if (!cs || !cs->known || cs->return_lambda_unknown)
        return nullptr;
    if (cs->return_lambda) return cs->return_lambda;
    // Field summaries resolve against the value actually
    // supplied — a binding with a visible field lambda, or
    // a spawn literal whose field is visible. The
    // parameter-field summary names an argument; the
    // self-field summary names the method receiver.
    const ASTNodePtr* supplied = nullptr;
    std::string field_name;
    int pi = cs->return_param_field_param;
    if (pi >= 0 && (size_t)pi + 1 < call->children.size()) {
        supplied = &call->children[pi + 1];
        field_name = cs->return_param_field_name;
    } else if (!cs->return_self_field_name.empty() &&
               call->children[0]->kind ==
                   NodeKind::MemberExpr &&
               !call->children[0]->children.empty()) {
        supplied = &call->children[0]->children[0];
        field_name = cs->return_self_field_name;
    }
    if (!supplied || !*supplied) return nullptr;
    // The supplied value may itself be extracted at any
    // depth (`via(w.outer.inner.handler)`,
    // `via(pick(h))`, a nested spawn literal): its
    // field-path summaries name the returned closure.
    Symbol tmp;
    note_field_lambda_literals(tmp, *supplied);
    auto fit = tmp.field_lambda_literals.find(field_name);
    if (fit != tmp.field_lambda_literals.end())
        return fit->second;
    return nullptr;
}

void SemanticAnalyzer::note_field_lambda_literals(
    Symbol& sym, const ASTNodePtr& init) {
    if (!init) return;
    if (init->kind == NodeKind::SpawnExpr) {
        // Direct fields, plus every nesting level keyed
        // by field path (`outer.inner.handler.score`):
        // region summaries are polymorphic in the
        // supplied closure at any depth (Tofte & Talpin
        // region polymorphism), so the recorded path is
        // not depth-bounded.
        std::function<void(const ASTNodePtr&,
                           const std::string&)>
            collect = [&](const ASTNodePtr& spawn,
                          const std::string& prefix) {
            for (auto& child : spawn->children) {
                if (!child) continue;
                auto fit = child->attrs.find("field");
                if (fit == child->attrs.end() ||
                    fit->second.empty())
                    continue;
                std::string path = prefix.empty()
                                       ? fit->second
                                       : prefix + "." +
                                             fit->second;
                if (child->kind == NodeKind::LambdaExpr)
                    sym.field_lambda_literals[path] = child;
                else if (child->kind ==
                         NodeKind::Identifier) {
                    if (auto* src =
                            symtab_.lookup(child->value))
                        if (src->lambda_literal)
                            sym.field_lambda_literals[path] =
                                src->lambda_literal;
                } else if (child->kind ==
                           NodeKind::MemberExpr) {
                    // Field initialised from another
                    // closure field (direct or nested)
                    // keeps that field's summary.
                    auto [root, src_path] =
                        lys_member_path(child);
                    if (!root.empty())
                        if (auto* src =
                                symtab_.lookup(root)) {
                            auto fit2 = src
                                            ->field_lambda_literals
                                            .find(src_path);
                            if (fit2 !=
                                src->field_lambda_literals
                                    .end())
                                sym.field_lambda_literals
                                    [path] = fit2->second;
                        }
                } else if (child->kind ==
                               NodeKind::CallExpr &&
                           !child->children.empty()) {
                    // Field initialised from a maker call
                    // keeps the closure return summary.
                    if (ASTNodePtr lam =
                            returned_lambda_of(child))
                        sym.field_lambda_literals[path] =
                            lam;
                }
                if (child->kind == NodeKind::SpawnExpr)
                    collect(child, path);
                else if (child->kind ==
                             NodeKind::MemberExpr ||
                         child->kind == NodeKind::CallExpr ||
                         child->kind == NodeKind::TupleExpr ||
                         child->kind ==
                             NodeKind::Identifier) {
                    // A nested field supplied by extraction
                    // or a returned receiver keeps its own
                    // field summaries under this path.
                    Symbol tmp;
                    note_field_lambda_literals(tmp, child);
                    for (auto& kv :
                         tmp.field_lambda_literals)
                        sym.field_lambda_literals
                            [path + "." + kv.first] =
                                kv.second;
                }
            }
        };
        collect(init, "");
    } else if (init->kind == NodeKind::TupleExpr) {
        // Tuple element closure chains: `shadow t =
        // (h, 7)` keys the element's field summaries by
        // index path (`0.score`), exactly the path
        // `t.0.score` resolves through, and a closure
        // element itself under its index (`0`). Tuples
        // are value copies, so the summary describes
        // the snapshot the binding holds; reassigning
        // `t.0` erases and reinstalls under the same
        // path, and a tuple stored as a Vec/Map element
        // contributes `0.score` to the element summary
        // like any other field path.
        for (size_t i = 0; i < init->children.size();
             i++) {
            auto& elem = init->children[i];
            if (!elem) continue;
            std::string idx = std::to_string(i);
            if (elem->kind == NodeKind::LambdaExpr) {
                sym.field_lambda_literals[idx] = elem;
                continue;
            }
            if (elem->kind == NodeKind::Identifier)
                if (auto* src =
                        symtab_.lookup(elem->value))
                    if (src->lambda_literal)
                        sym.field_lambda_literals[idx] =
                            src->lambda_literal;
            Symbol tmp;
            note_field_lambda_literals(tmp, elem);
            for (auto& kv : tmp.field_lambda_literals)
                sym.field_lambda_literals
                    [idx + "." + kv.first] = kv.second;
        }
    } else if (init->kind == NodeKind::Identifier) {
        if (auto* src = symtab_.lookup(init->value))
            sym.field_lambda_literals =
                src->field_lambda_literals;
    } else if (init->kind == NodeKind::MemberExpr) {
        // Extraction at any depth: `shadow a = o.inner`,
        // `shadow a = pick(w).outer.inner` — the binding
        // holds that sub-value, so every field summary
        // under the extracted path is re-rooted here.
        std::string strip;
        ASTNodePtr base = init;
        while (base &&
               base->kind == NodeKind::MemberExpr &&
               !base->children.empty() &&
               base->children[0]) {
            strip = strip.empty()
                        ? base->value
                        : base->value + "." + strip;
            base = base->children[0];
        }
        if (base) {
            Symbol tmp;
            note_field_lambda_literals(tmp, base);
            std::string pre = strip + ".";
            for (auto& kv : tmp.field_lambda_literals)
                if (kv.first.rfind(pre, 0) == 0)
                    sym.field_lambda_literals
                        [kv.first.substr(pre.size())] =
                            kv.second;
        }
    } else if (init->kind == NodeKind::CallExpr) {
        // Vec/Map element extraction: `shadow a =
        // hs.get(0)` / `m.get(k)` / `m.values().get(0)` /
        // `outer.get(k).get(j)` holds an element whose
        // closure fields are the container's element
        // summaries (one `*.` level stripped per nested
        // extraction).
        if (!init->children.empty() && init->children[0] &&
            init->children[0]->kind ==
                NodeKind::MemberExpr &&
            init->children[0]->value == "get" &&
            !init->children[0]->children.empty() &&
            init->children[0]->children[0]) {
            std::map<std::string, ASTNodePtr> summary;
            if (elem_summary_of(
                    init->children[0]->children[0],
                    summary))
                sym.field_lambda_literals = summary;
            return;
        }
        // Returned receiver: `shadow a = h.me()` /
        // `shadow b = pick(h)` holds the supplied value
        // itself, closure fields and summaries included.
        if (ASTNodePtr supplied =
                returned_receiver_of(init))
            note_field_lambda_literals(sym, supplied);
    }
}

void SemanticAnalyzer::note_elem_field_literals(
    Symbol& sym, const ASTNodePtr& init) {
    sym.elem_field_tracked = false;
    sym.elem_field_seen = false;
    sym.elem_field_lambda_literals.clear();
    if (!init) return;
    if (init->kind == NodeKind::SpawnExpr) {
        // A fresh Vec/Map spawn holds no elements yet
        // (the surface forms are `spawn Vec<T> {}` and
        // `spawn Map<K, V> {}`; elements arrive by
        // push/set), so element summaries may be built
        // up by intersection from here. The summary is
        // element-insensitive (Andersen's points-to
        // abstraction, DIKU 1994): one field-closure set
        // for every element the container may hold,
        // merged by intersection, so a Map value read
        // back by any key summarises soundly.
        std::string base;
        split_type_args(
            fntype::strip_qualifiers(init->value), base);
        if ((bare_type_name(base) == "Vec" ||
             bare_type_name(base) == "Map") &&
            init->children.empty())
            sym.elem_field_tracked = true;
    } else if (init->kind == NodeKind::Identifier) {
        if (auto* src = symtab_.lookup(init->value)) {
            sym.elem_field_tracked =
                src->elem_field_tracked;
            sym.elem_field_seen = src->elem_field_seen;
            sym.elem_field_lambda_literals =
                src->elem_field_lambda_literals;
        }
    } else if (init->kind == NodeKind::CallExpr) {
        // Map values projection: `shadow vs =
        // m.values()` is a snapshot Vec holding exactly
        // the values the Map may hold, so it inherits
        // the Map's element summaries (Andersen's
        // element-insensitive abstraction projected
        // through the container read; a later `m.set`
        // cannot reach into the snapshot, and a push
        // into `vs` merges by intersection as usual).
        if (auto* src = elem_container_symbol(init)) {
            sym.elem_field_tracked =
                src->elem_field_tracked;
            sym.elem_field_seen = src->elem_field_seen;
            sym.elem_field_lambda_literals =
                src->elem_field_lambda_literals;
            return;
        }
        // Nested-container extraction: `shadow inners =
        // vs.get(0)` / `outer.get(k)` holds an element
        // container whose own element summaries are the
        // outer summary with one `*.` level stripped.
        // `seen` is forced: the extracted container may
        // already hold elements, so a later `set` into
        // it may only intersect, never adopt afresh and
        // summarise a pre-existing element by the new
        // one's closure.
        if (!init->children.empty() && init->children[0] &&
            init->children[0]->kind ==
                NodeKind::MemberExpr &&
            init->children[0]->value == "get" &&
            !init->children[0]->children.empty() &&
            init->children[0]->children[0]) {
            std::map<std::string, ASTNodePtr> summary;
            if (elem_summary_of(init, summary)) {
                sym.elem_field_tracked = true;
                sym.elem_field_seen = true;
                sym.elem_field_lambda_literals = summary;
            }
        }
    }
}

void SemanticAnalyzer::merge_elem_field_literals(
    Symbol& sym, const ASTNodePtr& elem) {
    if (!sym.elem_field_tracked) return;
    Symbol tmp;
    note_field_lambda_literals(tmp, elem);
    // Nested container element: its own element summary
    // joins under a `*.` prefix, so the intersection
    // below keeps `*.score` only while every stored
    // inner container agrees on it (an invisible inner
    // container contributes no `*.` path and drops it).
    // The store is a value copy, so mutating the inner
    // container after storing cannot reach the snapshot
    // this summary describes.
    {
        std::map<std::string, ASTNodePtr> inner;
        if (elem_summary_of(elem, inner))
            for (auto& kv : inner)
                tmp.field_lambda_literals["*." + kv.first] =
                    kv.second;
    }
    if (!sym.elem_field_seen) {
        // First element into a provably fresh Vec/Map: adopt
        // its field summaries.
        sym.elem_field_lambda_literals =
            tmp.field_lambda_literals;
        sym.elem_field_seen = true;
        return;
    }
    // Intersection: a path survives only when the new
    // element's field is the very same lambda literal
    // every earlier element agreed on; a differing or
    // invisible field closure drops the path, so a read
    // back out can never summarise by the wrong body.
    for (auto it = sym.elem_field_lambda_literals.begin();
         it != sym.elem_field_lambda_literals.end();) {
        auto fit = tmp.field_lambda_literals.find(it->first);
        if (fit == tmp.field_lambda_literals.end() ||
            fit->second != it->second)
            it = sym.elem_field_lambda_literals.erase(it);
        else
            ++it;
    }
}

Symbol* SemanticAnalyzer::elem_container_symbol(
    const ASTNodePtr& expr) {
    if (!expr) return nullptr;
    if (expr->kind == NodeKind::Identifier)
        return symtab_.lookup(expr->value);
    // `m.values()`: the snapshot Vec's elements are
    // exactly the Map's values, so the Map binding
    // carries the element summaries for both. Only a
    // Map-typed receiver qualifies — a same-named
    // method on another type is not this projection.
    if (expr->kind == NodeKind::CallExpr &&
        expr->children.size() == 1 &&
        expr->children[0] &&
        expr->children[0]->kind ==
            NodeKind::MemberExpr &&
        expr->children[0]->value == "values" &&
        !expr->children[0]->children.empty() &&
        expr->children[0]->children[0] &&
        expr->children[0]->children[0]->kind ==
            NodeKind::Identifier) {
        auto* sym = symtab_.lookup(
            expr->children[0]->children[0]->value);
        if (!sym) return nullptr;
        std::string base;
        split_type_args(
            fntype::strip_qualifiers(sym->type), base);
        if (bare_type_name(base) == "Map")
            return sym;
    }
    return nullptr;
}

bool SemanticAnalyzer::elem_summary_of(
    const ASTNodePtr& expr,
    std::map<std::string, ASTNodePtr>& out) {
    out.clear();
    if (!expr) return false;
    if (auto* sym = elem_container_symbol(expr)) {
        if (!sym->elem_field_tracked) return false;
        out = sym->elem_field_lambda_literals;
        return true;
    }
    // `get` extraction from a tracked container: the
    // extracted element's own element summary is the
    // container summary with one `*.` level stripped
    // (paths without the prefix describe the element's
    // fields, not its elements, and do not carry over).
    if (expr->kind == NodeKind::CallExpr &&
        !expr->children.empty() && expr->children[0] &&
        expr->children[0]->kind ==
            NodeKind::MemberExpr &&
        expr->children[0]->value == "get" &&
        !expr->children[0]->children.empty() &&
        expr->children[0]->children[0]) {
        std::map<std::string, ASTNodePtr> outer;
        if (!elem_summary_of(
                expr->children[0]->children[0], outer))
            return false;
        for (auto& kv : outer)
            if (kv.first.rfind("*.", 0) == 0)
                out[kv.first.substr(2)] = kv.second;
        return true;
    }
    // A fresh empty Vec/Map spawn holds no elements, so
    // its element summary is tracked and empty.
    if (expr->kind == NodeKind::SpawnExpr &&
        expr->children.empty()) {
        std::string base;
        split_type_args(
            fntype::strip_qualifiers(expr->value), base);
        if (bare_type_name(base) == "Vec" ||
            bare_type_name(base) == "Map")
            return true;
    }
    return false;
}

ASTNodePtr SemanticAnalyzer::elem_field_lambda_of(
    const ASTNodePtr& get_call,
    const std::string& field_path) {
    if (!get_call ||
        get_call->kind != NodeKind::CallExpr ||
        get_call->children.empty() || !get_call->children[0] ||
        get_call->children[0]->kind !=
            NodeKind::MemberExpr ||
        get_call->children[0]->value != "get" ||
        get_call->children[0]->children.empty() ||
        !get_call->children[0]->children[0])
        return nullptr;
    std::map<std::string, ASTNodePtr> summary;
    if (!elem_summary_of(
            get_call->children[0]->children[0], summary))
        return nullptr;
    auto fit = summary.find(field_path);
    if (fit != summary.end()) return fit->second;
    return nullptr;
}

SemanticAnalyzer::LambdaRegion
SemanticAnalyzer::lambda_region_summary(const ASTNodePtr& lambda) {
    LambdaRegion out;
    if (!lambda || lambda->kind != NodeKind::LambdaExpr ||
        lambda->children.empty())
        return out;
    // name -> parameter indices whose value the name may hold
    std::map<std::string, std::set<int>> alias;
    std::set<std::string> locals;
    for (size_t i = 0; i + 1 < lambda->children.size(); i++) {
        auto& p = lambda->children[i];
        if (p && !p->value.empty()) {
            alias[p->value] = {(int)i};
            locals.insert(p->value);
        }
    }
    static const std::unordered_set<std::string> builtin_methods = {
        "push", "pop", "set", "clear", "remove", "remove_at",
        "reserve", "add", "insert", "sort", "reverse", "len",
        "size", "is_empty", "get", "at", "first", "last", "has",
        "keys", "values", "to_vec", "clone", "split", "upper",
        "lower", "trim", "replace", "slice", "contains",
        "starts_with", "ends_with", "index_of", "byte_at",
        "char_at",
    };
    static const std::unordered_set<std::string> scalar_methods = {
        "len", "size", "is_empty", "has", "contains",
        "starts_with", "ends_with", "index_of", "byte_at",
        "char_at", "remove", "pop", "remove_at",
    };
    // Parameter indices whose aggregate value may flow out of
    // this expression (a scalar read like v.len() flows none).
    std::function<std::set<int>(const ASTNodePtr&)> value_idx =
        [&](const ASTNodePtr& n) -> std::set<int> {
        std::set<int> idx;
        if (!n) return idx;
        switch (n->kind) {
            case NodeKind::Identifier: {
                auto it = alias.find(n->value);
                if (it != alias.end()) idx = it->second;
                return idx;
            }
            case NodeKind::MemberExpr:
            case NodeKind::IndexExpr:
                return n->children.empty()
                           ? idx
                           : value_idx(n->children[0]);
            case NodeKind::CallExpr: {
                if (n->children.empty() || !n->children[0])
                    return idx;
                auto& callee = n->children[0];
                if (callee->kind == NodeKind::MemberExpr &&
                    !callee->children.empty()) {
                    if (scalar_methods.count(callee->value))
                        return idx;
                    return value_idx(callee->children[0]);
                }
                const PulseSummary* sum = summary_for_call(callee);
                if (sum && sum->known) {
                    for (int pi : sum->return_region_params)
                        if (pi >= 0 &&
                            (size_t)pi + 1 < n->children.size()) {
                            auto sub = value_idx(n->children[pi + 1]);
                            idx.insert(sub.begin(), sub.end());
                        }
                    for (int pi : sum->return_param_sources)
                        if (pi >= 0 &&
                            (size_t)pi + 1 < n->children.size()) {
                            auto sub = value_idx(n->children[pi + 1]);
                            idx.insert(sub.begin(), sub.end());
                        }
                    return idx;
                }
                if (callee->kind == NodeKind::LambdaExpr) {
                    LambdaRegion inner =
                        lambda_region_summary(callee);
                    for (int pi : inner.return_params)
                        if (pi >= 0 &&
                            (size_t)pi + 1 < n->children.size()) {
                            auto sub = value_idx(n->children[pi + 1]);
                            idx.insert(sub.begin(), sub.end());
                        }
                    return idx;
                }
                return idx;
            }
            case NodeKind::SpawnExpr:
            case NodeKind::TupleExpr:
            case NodeKind::BinaryOp:
                for (auto& c : n->children) {
                    auto sub = value_idx(c);
                    idx.insert(sub.begin(), sub.end());
                }
                return idx;
            default:
                return idx;
        }
    };
    auto mark_stored = [&](const std::set<int>& idx) {
        out.stores_params.insert(idx.begin(), idx.end());
    };
    std::function<void(const ASTNodePtr&, bool)> scan =
        [&](const ASTNodePtr& n, bool in_return) {
        if (!n) return;
        switch (n->kind) {
            case NodeKind::LambdaExpr: {
                // A nested closure capturing a parameter stores
                // it in an environment that may outlive the call.
                std::set<std::string> bound;
                for (size_t i = 0; i + 1 < n->children.size(); i++)
                    if (n->children[i])
                        bound.insert(n->children[i]->value);
                std::function<void(const ASTNodePtr&)> cap =
                    [&](const ASTNodePtr& m) {
                    if (!m) return;
                    if (m->kind == NodeKind::Identifier) {
                        if (!bound.count(m->value)) {
                            auto it = alias.find(m->value);
                            if (it != alias.end())
                                mark_stored(it->second);
                        }
                        return;
                    }
                    if ((m->kind == NodeKind::AtomDecl ||
                         m->kind == NodeKind::ShadowDecl) &&
                        !m->value.empty()) {
                        for (auto& c : m->children) cap(c);
                        bound.insert(m->value);
                        return;
                    }
                    if (m->kind == NodeKind::MemberExpr) {
                        if (!m->children.empty()) cap(m->children[0]);
                        return;
                    }
                    for (auto& c : m->children) cap(c);
                };
                if (!n->children.empty()) cap(n->children.back());
                return;
            }
            case NodeKind::AtomDecl:
            case NodeKind::ShadowDecl:
            case NodeKind::ConstDecl:
            case NodeKind::FluxDecl: {
                ASTNodePtr init = n->children.empty()
                                      ? nullptr
                                      : n->children[0];
                if (init) scan(init, false);
                if (!n->value.empty()) {
                    locals.insert(n->value);
                    alias[n->value] =
                        init ? value_idx(init) : std::set<int>{};
                }
                return;
            }
            case NodeKind::AssignExpr: {
                if (n->children.size() < 2) return;
                auto& target = n->children[0];
                auto& rhs = n->children[1];
                scan(rhs, false);
                std::set<int> val = value_idx(rhs);
                std::string root = root_name_of(target);
                if (target->kind == NodeKind::Identifier &&
                    locals.count(root)) {
                    // Rebinding a local: it now holds rhs's value.
                    alias[root] = val;
                } else if (!val.empty() &&
                           !(alias.count(root) &&
                             (target->kind == NodeKind::MemberExpr ||
                              target->kind == NodeKind::IndexExpr))) {
                    // Stored into captured/global/other storage.
                    // (A field/index store into the parameter
                    // itself mutates the caller's aggregate in
                    // its own region and is not a store beyond
                    // the call.)
                    mark_stored(val);
                }
                return;
            }
            case NodeKind::ReturnStmt:
            case NodeKind::YieldStmt: {
                for (auto& c : n->children) {
                    scan(c, true);
                    auto val = value_idx(c);
                    out.return_params.insert(val.begin(), val.end());
                    if (c->kind == NodeKind::SpawnExpr ||
                        c->kind == NodeKind::TupleExpr ||
                        c->kind == NodeKind::StringLit ||
                        c->kind == NodeKind::FStringLit)
                        out.return_fresh = true;
                }
                return;
            }
            case NodeKind::SpawnExpr:
            case NodeKind::TupleExpr: {
                for (auto& c : n->children) scan(c, in_return);
                if (!in_return) mark_stored(value_idx(n));
                return;
            }
            case NodeKind::CallExpr: {
                if (n->children.empty() || !n->children[0]) return;
                auto& callee = n->children[0];
                if (callee->kind == NodeKind::MemberExpr &&
                    !callee->children.empty()) {
                    auto& recv = callee->children[0];
                    scan(recv, false);
                    std::set<int> recv_idx = value_idx(recv);
                    bool builtin =
                        builtin_methods.count(callee->value) > 0;
                    if (!recv_idx.empty() && !builtin)
                        mark_stored(recv_idx); // unknown method on param
                    for (size_t i = 1; i < n->children.size(); i++) {
                        scan(n->children[i], false);
                        // A container store, or any argument to a
                        // non-builtin method, may keep the value.
                        if (lys_mutating_methods().count(callee->value) ||
                            !builtin)
                            mark_stored(value_idx(n->children[i]));
                    }
                    return;
                }
                if (callee->kind == NodeKind::LambdaExpr) {
                    LambdaRegion inner =
                        lambda_region_summary(callee);
                    for (size_t i = 1; i < n->children.size(); i++) {
                        scan(n->children[i], false);
                        if (inner.stores_params.count((int)i - 1))
                            mark_stored(value_idx(n->children[i]));
                    }
                    return;
                }
                const PulseSummary* sum = summary_for_call(callee);
                bool panic_call =
                    callee->kind == NodeKind::Identifier &&
                    callee->value == "panic";
                for (size_t i = 1; i < n->children.size(); i++) {
                    scan(n->children[i], false);
                    if (panic_call) continue;
                    int pi = (int)i - 1;
                    if (!sum || !sum->known ||
                        sum->stores_params.count(pi) ||
                        sum->stores_params_into.count(pi) ||
                        sum->escapes_params.count(pi))
                        mark_stored(value_idx(n->children[i]));
                    else if (sum->stores_params_via_closure
                                 .count(pi)) {
                        // Conditional on the closure supplied
                        // here: a visible literal decides,
                        // anything else stays stored.
                        bool safe = true;
                        for (auto& pr :
                             sum->stores_params_via_closure
                                 .at(pi)) {
                            ASTNodePtr supplied;
                            if (pr.first >= 0 &&
                                (size_t)pr.first + 1 <
                                    n->children.size() &&
                                n->children[pr.first + 1] &&
                                n->children[pr.first + 1]->kind ==
                                    NodeKind::LambdaExpr)
                                supplied =
                                    n->children[pr.first + 1];
                            if (!supplied ||
                                lambda_region_summary(supplied)
                                    .stores_params.count(pr.second))
                                safe = false;
                        }
                        if (!safe)
                            mark_stored(value_idx(n->children[i]));
                    }
                }
                return;
            }
            case NodeKind::ForStmt: {
                if (!n->children.empty()) scan(n->children[0], false);
                if (!n->value.empty()) {
                    locals.insert(n->value);
                    alias[n->value] = n->children.empty()
                        ? std::set<int>{}
                        : value_idx(n->children[0]);
                }
                for (size_t i = 1; i < n->children.size(); i++)
                    scan(n->children[i], false);
                return;
            }
            default:
                for (auto& c : n->children) scan(c, in_return);
                return;
        }
    };
    ASTNodePtr body = lambda->children.back();
    if (body && body->kind != NodeKind::Block) {
        // Expression body: implicit return.
        scan(body, true);
        auto val = value_idx(body);
        out.return_params.insert(val.begin(), val.end());
        if (body->kind == NodeKind::SpawnExpr ||
            body->kind == NodeKind::TupleExpr ||
            body->kind == NodeKind::StringLit ||
            body->kind == NodeKind::FStringLit)
            out.return_fresh = true;
    } else {
        scan(body, false);
    }
    return out;
}

void SemanticAnalyzer::check_capsule_call(const ASTNodePtr& call) {
    if (!call || call->children.empty() || !call->children[0]) return;
    auto& callee = call->children[0];
    // Container round-trip provenance: a mutating builtin store
    // (`box.push(v)`, `m.set(k, v)`, `s.add(v)`) adds the stored
    // value's ref origin to the receiver binding's Andersen-lite
    // store set, so a later read back can name the local the
    // value was borrowed from (see ref_origin_of IndexExpr).
    if (callee->kind == NodeKind::MemberExpr && !callee->children.empty() &&
        lys_mutating_methods().count(callee->value)) {
        std::string root = root_name_of(callee->children[0]);
        if (auto* sym = symtab_.lookup(root)) {
            for (size_t i = 1; i < call->children.size(); i++) {
                std::string o = ref_origin_of(call->children[i]);
                if (!o.empty()) sym->elem_ref_origins.insert(o);
            }
        }
    }
    // Vec/Map element closure-field summaries: a push/store
    // merges the element by intersection, element-
    // preserving builtins keep the map, and any other
    // call that may mutate a tracked Vec (unknown or
    // mutating callee, mutating method) drops it — a
    // read back out must never summarise by a closure
    // some other element may not hold.
    {
        bool receiver_tracked_call = false;
        if (callee->kind == NodeKind::MemberExpr &&
            !callee->children.empty() &&
            callee->children[0] &&
            callee->children[0]->kind ==
                NodeKind::Identifier) {
            if (auto* sym = symtab_.lookup(
                    callee->children[0]->value)) {
                if (sym->elem_field_tracked) {
                    receiver_tracked_call = true;
                    const std::string& m = callee->value;
                    if ((m == "push" || m == "add") &&
                        call->children.size() > 1)
                        merge_elem_field_literals(
                            *sym, call->children[1]);
                    else if ((m == "set" ||
                              m == "insert") &&
                             call->children.size() > 2)
                        merge_elem_field_literals(
                            *sym, call->children[2]);
                    else if (m == "clear") {
                        sym->elem_field_lambda_literals
                            .clear();
                        sym->elem_field_seen = false;
                    } else if (m == "get" || m == "len" ||
                               m == "pop" ||
                               m == "remove" ||
                               m == "remove_at" ||
                               m == "reserve" ||
                               m == "sort" ||
                               m == "reverse" ||
                               m == "contains" ||
                               m == "is_empty" ||
                               m == "has" ||
                               m == "get_or" ||
                               m == "keys" ||
                               m == "values" ||
                               m == "first" || m == "last") {
                        // Element-preserving read or
                        // removal: remaining elements
                        // still agree.
                    } else {
                        sym->elem_field_tracked = false;
                        sym->elem_field_lambda_literals
                            .clear();
                    }
                }
            }
        }
        if (!receiver_tracked_call) {
            const PulseSummary* cs =
                summary_for_call(callee);
            for (size_t i = 1; i < call->children.size();
                 i++) {
                auto& arg = call->children[i];
                if (!arg ||
                    arg->kind != NodeKind::Identifier)
                    continue;
                auto* sym = symtab_.lookup(arg->value);
                if (!sym || !sym->elem_field_tracked)
                    continue;
                int pi = (int)i - 1;
                bool safe = cs && cs->known &&
                    !cs->calls_unknown &&
                    !cs->mutates_params.count(pi) &&
                    !cs->escapes_params.count(pi) &&
                    !cs->stores_params.count(pi) &&
                    !cs->stores_params_via_closure
                         .count(pi);
                if (!safe) {
                    sym->elem_field_tracked = false;
                    sym->elem_field_lambda_literals.clear();
                }
            }
        }
    }
    std::string callee_name;
    if (callee->kind == NodeKind::Identifier) callee_name = callee->value;
    bool thread_spawn = callee_name == "task_spawn" ||
                        callee_name == "task_with_lock";
    CallInfo info = call_info_of(call);
    // Region depth of an argument value: a binding's capsule
    // depth, or the current depth for a fresh aggregate built
    // here (spawn/tuple/call/concat/closure). A value from an
    // outer region outlives this capsule, so handing it to a
    // storing or unknown callee inside the capsule is safe;
    // only a value allocated in this capsule can dangle.
    auto arg_depth = [&](const ASTNodePtr& arg) -> int {
        if (!arg) return 0;
        switch (arg->kind) {
            case NodeKind::SpawnExpr:
            case NodeKind::TupleExpr:
            case NodeKind::CallExpr:
            case NodeKind::LambdaExpr:
                return capsule_depth_;
            case NodeKind::BinaryOp:
                return arg->value == "+" ? capsule_depth_ : 0;
            case NodeKind::Identifier:
            case NodeKind::MemberExpr:
            case NodeKind::IndexExpr:
                return root_capsule_depth(arg);
            default:
                return 0; // literal / scalar expression
        }
    };
    // Known-shape callees that need no region summary: builtin
    // collection/str methods, enum construction, panic.
    bool builtin_method = false;
    bool enum_ctor = false;
    if (callee->kind == NodeKind::MemberExpr && !callee->children.empty()) {
        auto& obj = callee->children[0];
        if ((obj->kind == NodeKind::Identifier ||
             obj->kind == NodeKind::PathExpr) &&
            enum_decl_nodes_.count(obj->value))
            enum_ctor = true;
        std::string rt = infer_type_quiet(obj);
        std::string rbase;
        split_type_args(fntype::strip_qualifiers(rt), rbase);
        std::string rbare = bare_type_name(rbase);
        builtin_method = rbare == "Vec" || rbare == "Map" ||
                         rbare == "Set" ||
                         fntype::strip_qualifiers(rt) == "str";
    }
    if (callee->kind == NodeKind::PathExpr) {
        size_t cc = callee->value.rfind("::");
        if (cc != std::string::npos &&
            enum_decl_nodes_.count(callee->value.substr(0, cc)))
            enum_ctor = true;
    }
    // A let-bound lambda literal (never reassigned), a
    // closure field initialised from a literal, or a
    // directly called literal has a visible body, so its
    // region summary is inferred like a pulse's. A closure
    // forwarded through a parameter is conditional
    // (stores_params_via_closure): the closure supplied at
    // the call site decides below.
    ASTNodePtr lambda_node;
    if (callee->kind == NodeKind::LambdaExpr)
        lambda_node = callee;
    else if (callee->kind == NodeKind::CallExpr &&
             !callee->children.empty()) {
        // Directly called returned closure:
        // `make_reader()(users)` summarises by the maker's
        // closure return summary.
        lambda_node = returned_lambda_of(callee);
    }
    else if (callee->kind == NodeKind::Identifier) {
        if (auto* sym = symtab_.lookup(callee_name))
            lambda_node = sym->lambda_literal;
    }
    else if (callee->kind == NodeKind::MemberExpr) {
        // Closure-typed field initialised from a literal:
        // `h.score(users)` (or nested `o.inner.score(users)`)
        // summarises like the let-bound closure it holds.
        auto [root, path] = lys_member_path(callee);
        if (!root.empty())
            if (auto* sym = symtab_.lookup(root)) {
                auto fit =
                    sym->field_lambda_literals.find(path);
                if (fit != sym->field_lambda_literals.end())
                    lambda_node = fit->second;
            }
        if (!lambda_node)
            // Returned-receiver root: `h.me().score(users)`
            // / `pick(h).score(users)` summarises by the
            // supplied value's field closure.
            lambda_node = closure_field_lambda_of(callee);
    }
    LambdaRegion lambda_region;
    if (lambda_node) lambda_region = lambda_region_summary(lambda_node);
    bool known_callee = builtin_method || enum_ctor ||
        callee_name == "panic" || lambda_node ||
        (info.summary && info.summary->known);
    // Receiver region: a method that stores `self` beyond the
    // call, or an unknown method that may, escapes a receiver
    // allocated in this capsule.
    if (capsule_depth_ > 0 && callee->kind == NodeKind::MemberExpr &&
        !callee->children.empty() && !builtin_method && !enum_ctor) {
        auto& recv = callee->children[0];
        std::string rt = infer_type_quiet(recv);
        if (!rt.empty() && rt != "auto" && !lys_is_scalar(rt) &&
            arg_depth(recv) >= capsule_depth_) {
            if (info.summary && info.summary->known &&
                info.summary->stores_self)
                capsule_escape_error(recv->span,
                    "calling method `" + callee->value +
                    "`, which stores `self` beyond the call, on a "
                    "value allocated inside a capsule");
            else if (!known_callee)
                capsule_escape_error(recv->span,
                    "calling method `" + callee->value +
                    "` with no inferred region summary on a value "
                    "allocated inside a capsule (it may store "
                    "`self` beyond the call)");
        }
    }
    bool is_extern = false;
    if (callee->kind == NodeKind::Identifier)
        if (auto* sym = symtab_.lookup(callee_name))
            if (sym->fn_sig) is_extern = sym->fn_sig->is_extern;

    // Mutating builtin on a container declared outside the
    // capsule stores the argument into outer storage.
    if (capsule_depth_ > 0 && callee->kind == NodeKind::MemberExpr &&
        !callee->children.empty() &&
        lys_mutating_methods().count(callee->value) &&
        root_capsule_depth(callee->children[0]) < capsule_depth_) {
        for (size_t i = 1; i < call->children.size(); i++) {
            std::string t = infer_type_quiet(call->children[i]);
            if (!t.empty() && t != "auto" && !lys_is_scalar(t) &&
                arg_depth(call->children[i]) >= capsule_depth_)
                capsule_escape_error(call->children[i]->span,
                    "storing an aggregate value into `" +
                    root_name_of(callee->children[0]) +
                    "`, which is declared outside the capsule");
        }
    }

    for (size_t i = 1; i < call->children.size(); i++) {
        auto& arg = call->children[i];
        size_t pi = i - 1;
        std::string pt = pi < info.param_types.size()
                             ? info.param_types[pi] : "";
        std::string t = pt.empty() ? infer_type_quiet(arg) : pt;
        if (t.empty() || t == "auto" || lys_is_scalar(t)) continue;
        if (thread_spawn) {
            if (capsule_depth_ > 0)
                capsule_escape_error(arg->span,
                    "passing an aggregate value to `" + callee_name +
                    "` inside a capsule (the task outlives the arena)");
            else
                note_alloc_escape(arg, "thread-escape");
            continue;
        }
        if (is_extern) {
            if (capsule_depth_ > 0)
                capsule_escape_error(arg->span,
                    "passing an aggregate value to extern `" +
                    callee_name + "` inside a capsule (FFI escape)");
            else
                note_alloc_escape(arg, "ffi-escape");
            continue;
        }
        // A callee whose summary stores this parameter escapes it
        // beyond the call; inside a capsule that storage would
        // outlive the arena — unless the value itself comes
        // from an outer region that outlives the capsule.
        if (info.summary && info.summary->known &&
            info.summary->stores_params.count((int)pi)) {
            if (capsule_depth_ > 0 &&
                arg_depth(arg) >= capsule_depth_)
                capsule_escape_error(arg->span,
                    "passing an aggregate value to a pulse that "
                    "stores it beyond the call, inside a capsule");
            else if (capsule_depth_ == 0)
                note_alloc_escape(arg, "global-escape");
            continue;
        }
        // Conditional store through a closure parameter:
        // the callee passes this argument to its closure
        // parameter, so the closure supplied here decides.
        // A visible literal / let-bound lambda / closure
        // field with a non-storing summary is safe in its
        // own region; a storing or unresolvable closure is
        // XP3009 for a capsule aggregate.
        if (info.summary && info.summary->known &&
            info.summary->stores_params_via_closure.count(
                (int)pi)) {
            bool bad = false;
            for (auto& pr : info.summary
                                ->stores_params_via_closure
                                .at((int)pi)) {
                ASTNodePtr supplied;
                if (pr.first >= 0 &&
                    (size_t)pr.first + 1 < call->children.size()) {
                    auto& cexpr = call->children[pr.first + 1];
                    if (cexpr &&
                        cexpr->kind == NodeKind::LambdaExpr)
                        supplied = cexpr;
                    else if (cexpr &&
                             cexpr->kind == NodeKind::Identifier) {
                        if (auto* sym =
                                symtab_.lookup(cexpr->value))
                            supplied = sym->lambda_literal;
                    } else if (cexpr &&
                               cexpr->kind == NodeKind::CallExpr &&
                               !cexpr->children.empty()) {
                        supplied = returned_lambda_of(cexpr);
                    }
                    else if (cexpr &&
                             cexpr->kind ==
                                 NodeKind::MemberExpr) {
                        auto [root, path] =
                            lys_member_path(cexpr);
                        if (!root.empty())
                            if (auto* sym =
                                    symtab_.lookup(root)) {
                                auto fit = sym
                                               ->field_lambda_literals
                                               .find(path);
                                if (fit !=
                                    sym->field_lambda_literals
                                        .end())
                                    supplied = fit->second;
                            }
                    }
                }
                if (!supplied ||
                    lambda_region_summary(supplied)
                        .stores_params.count(pr.second))
                    bad = true;
            }
            if (bad) {
                if (capsule_depth_ > 0 &&
                    arg_depth(arg) >= capsule_depth_)
                    capsule_escape_error(arg->span,
                        "passing an aggregate value to a pulse "
                        "that forwards it to a closure with no "
                        "non-storing region summary, inside a "
                        "capsule");
                else if (capsule_depth_ == 0)
                    note_alloc_escape(arg, "global-escape");
            }
            continue;
        }
        // A summarised lambda that stores this parameter
        // beyond the call escapes it exactly like a storing
        // pulse; a non-storing lambda may read/mutate the
        // capsule aggregate in its own region.
        if (lambda_node && lambda_region.stores_params.count((int)pi)) {
            if (capsule_depth_ > 0 &&
                arg_depth(arg) >= capsule_depth_)
                capsule_escape_error(arg->span,
                    "passing an aggregate value to a closure that "
                    "stores it beyond the call, inside a capsule");
            else if (capsule_depth_ == 0)
                note_alloc_escape(arg, "global-escape");
            continue;
        }
        // Region-relative store: the callee stores this
        // argument into self's or another parameter's region.
        // Safe exactly when that target region is at least as
        // deep (lives at least as long) as the argument's.
        if (info.summary && info.summary->known &&
            info.summary->stores_params_into.count((int)pi) &&
            capsule_depth_ > 0 && arg_depth(arg) >= capsule_depth_) {
            for (int tj : info.summary->stores_params_into.at((int)pi)) {
                int target_depth = 0;
                if (tj == -1 && callee->kind == NodeKind::MemberExpr &&
                    !callee->children.empty())
                    target_depth = arg_depth(callee->children[0]);
                else if (tj >= 0 && (size_t)tj + 1 < call->children.size())
                    target_depth = arg_depth(call->children[tj + 1]);
                if (target_depth < arg_depth(arg))
                    capsule_escape_error(arg->span,
                        "passing an aggregate value allocated inside "
                        "a capsule to a pulse that stores it into "
                        "storage outside the capsule");
            }
            continue;
        }
        // Unknown region boundary: a closure value, an extern
        // without a summarised body, or any callee the summary
        // pass could not see may store the argument beyond the
        // call. That was a silent trusted boundary; now it is
        // XP3009 for a capsule-allocated aggregate, with the
        // same teaching fix. Scalar arguments, outer-region
        // values, and calls outside a capsule are unaffected.
        if (!known_callee && capsule_depth_ > 0 &&
            arg_depth(arg) >= capsule_depth_) {
            std::string who = callee_name.empty()
                ? (callee->kind == NodeKind::MemberExpr
                       ? "method `" + callee->value + "`"
                       : std::string("a closure value"))
                : "`" + callee_name + "`";
            capsule_escape_error(arg->span,
                "passing an aggregate value allocated inside a "
                "capsule to " + who +
                ", which has no inferred region summary (it may "
                "store the value beyond the call)");
        }
    }
}

std::string SemanticAnalyzer::check_call(const ASTNodePtr& n, const std::string& expected) {
    check_capsule_call(n);
    check_assoc_path_call(n);
    // Declared-only stdlib pulses (ai/solver): hard error with a
    // clear diagnostic, never a linker error or silent stub.
    if (n->children.size() > 0 && n->children[0] &&
        n->children[0]->kind == NodeKind::Identifier) {
        auto dit = declared_only_fns_.find(n->children[0]->value);
        if (dit != declared_only_fns_.end()) {
            error("XP2072", n->children[0]->span,
                  "`" + n->children[0]->value + "` is declared only: the `" +
                      dit->second + "` module has no implementation yet",
                  (uint32_t)n->children[0]->value.size(),
                  dit->second == "ai"
                      ? "ai needs a model runtime (GGUF/ONNX or similar) that is not "
                        "wired up yet; remove the call or use a package"
                      : "solver is a long-term roadmap item (constraint-solving "
                        "engine); remove the call or implement it in your own code");
        }
    }
    if (n->children.empty()) return "auto";
    auto& callee = n->children[0];
    if (!callee) {
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return "auto";
    }

    // Member callee: enum construction, method call, closure field
    // call, or builtin collection method.
    if (callee->kind == NodeKind::MemberExpr && !callee->children.empty() &&
        callee->children[0]) {
        auto& obj = callee->children[0];
        if (obj->kind == NodeKind::Identifier ||
            obj->kind == NodeKind::PathExpr) {
            auto eit = enum_decl_nodes_.find(obj->value);
            auto* osym = symtab_.lookup(obj->value);
            if (eit != enum_decl_nodes_.end() &&
                (!osym || osym->kind == SymbolKind::Enum)) {
                if (osym) osym->is_used = true;
                const ASTNode* variant = nullptr;
                for (auto& v : eit->second->children)
                    if (v && v->kind == NodeKind::EnumVariant && v->value == callee->value)
                        variant = v.get();
                if (!variant) {
                    error("XP2019", callee->span,
                          "enum `" + obj->value + "` has no variant `" + callee->value + "`",
                          (uint32_t)callee->value.size());
                    for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
                    return obj->value;
                }
                if (variant->children.size() != n->children.size() - 1) {
                    error("XP2004", n->span,
                          "variant `" + obj->value + "." + callee->value + "` takes " +
                              std::to_string(variant->children.size()) + " argument(s) but " +
                              std::to_string(n->children.size() - 1) + " were supplied",
                          (uint32_t)callee->value.size());
                }
                // Payload types, with the expected type's arguments
                // substituted when the context names this enum.
                std::string ebase;
                auto targs = split_type_args(fntype::strip_qualifiers(expected), ebase);
                std::vector<std::string> tparams;
                for (auto& c : eit->second->children)
                    if (c && c->kind == NodeKind::TypeParamDecl) tparams.push_back(c->value);
                for (size_t i = 1; i < n->children.size(); i++) {
                    std::string want;
                    if (i - 1 < variant->children.size() && variant->children[i - 1])
                        want = substitute_type_words(variant->children[i - 1]->extra,
                                                     tparams, targs);
                    std::string got = check_expr(n->children[i], want);
                    if (!want.empty()) {
                        check_assignable(want, got, span_with_extent(n->children[i]), "argument");
                        // An `own` payload is an own sink.
                        apply_own_sink(want, n->children[i], "enum payload");
                    }
                }
                if (bare_type_name(ebase) == obj->value && !expected.empty()) return expected;
                return obj->value;
            }
        }

        std::string obj_type = check_expr(obj);
        std::string base;
        auto targs = split_type_args(fntype::strip_qualifiers(obj_type), base);
        std::string bare = bare_type_name(base);

        // XP3003: a mutating method on a read-only `ref` receiver
        // (`v.push(x)` where v: ref Vec<int>, `c.bump()` where
        // c: ref Counter and bump assigns self fields), including
        // through a field/index chain rooted at a `ref`
        // (`p.v.push(x)` where p: ref P). User-method mutation
        // comes from the Lysogen summary (self-field assignment,
        // a mutating builtin on a self field, forwarding self to
        // a mut_ref/own sink, or calling a mutating method on
        // self). These shapes used to fall through to raw C++
        // const errors or silent copy mutation.
        {
            bool mutating_builtin =
                lys_mutating_methods().count(callee->value) > 0;
            const PulseSummary* msum = summary_for_call(callee);
            bool mutating_method = mutating_builtin ||
                (msum && msum->known && msum->mutates_self);
            if (mutating_method) {
                check_iteration_invalidation(place_path_of(obj),
                                             callee->span, "mutate");
                if (expr_qualifier(obj) == "ref") {
                    std::string root_name = root_name_of(obj);
                    if (root_name.empty()) root_name = obj->value;
                    error("XP3003", callee->span,
                          "cannot call mutating method `" + callee->value +
                              "` through `" + root_name +
                              "`, as it is a read-only `ref`",
                          (uint32_t)callee->value.size(),
                          "declare the parameter `mut_ref " +
                              fntype::strip_qualifiers(obj_type) +
                              "` if this pulse should change the "
                              "caller's value, or bind a copy with "
                              "`shadow` and mutate that");
                }
            }
        }

        // Builtin collection methods first for Vec/Map/Set receivers.
        // (Qualifier-stripped: a `ref Vec<int>` receiver is still a Vec.)
        if ((bare == "Vec" || bare == "Map" || bare == "Set") &&
            fntype::strip_qualifiers(obj_type).compare(0, bare.size(), bare) == 0) {
            const std::string& m = callee->value;
            auto arg_want = [&](size_t i) -> std::string {
                if (bare == "Vec" && targs.size() == 1 &&
                    (m == "push" || (m == "set" && i == 1))) return targs[0];
                if (bare == "Map" && targs.size() == 2) {
                    if (i == 0) return targs[0];
                    if (m == "set" || m == "get_or") return targs[1];
                }
                if (bare == "Set" && targs.size() == 1 && (m == "add" || m == "has"))
                    return targs[0];
                return "";
            };
            for (size_t i = 1; i < n->children.size(); i++) {
                std::string want = arg_want(i - 1);
                std::string got = check_expr(n->children[i], want);
                if (!want.empty()) {
                    check_assignable(want, got, span_with_extent(n->children[i]), "argument");
                    // Storing into an `own` element is an own sink.
                    if (m == "push" || m == "set" || m == "add")
                        apply_own_sink(want, n->children[i], "element");
                }
            }
            // Unknown builtin method / wrong arity: name it here
            // (XP2019/XP2004) instead of leaking a raw C++ member
            // error from the transpiler/XIL or a backend exception
            // from LLVM. A user impl method on the builtin type
            // (method_sigs_) still wins.
            {
                static const std::vector<std::pair<std::string, int>> vec_methods = {
                    {"push",1},{"get",1},{"at",1},{"set",2},{"pop",0},{"len",0},
                    {"size",0},{"clear",0},{"is_empty",0},{"remove_at",1},
                    {"first",0},{"last",0},{"reserve",1}};
                static const std::vector<std::pair<std::string, int>> map_methods = {
                    {"set",2},{"get",1},{"get_or",2},{"has",1},{"remove",1},
                    {"len",0},{"size",0},{"clear",0},{"is_empty",0},
                    {"keys",0},{"values",0}};
                static const std::vector<std::pair<std::string, int>> set_methods = {
                    {"add",1},{"has",1},{"remove",1},{"len",0},{"size",0},
                    {"clear",0},{"is_empty",0},{"to_vec",0}};
                const auto& known = bare == "Vec" ? vec_methods
                                  : bare == "Map" ? map_methods : set_methods;
                auto kit = std::find_if(known.begin(), known.end(),
                    [&](const auto& kv) { return kv.first == m; });
                if (kit == known.end()) {
                    if (!method_sigs_.count(bare + "::" + m)) {
                        std::string avail;
                        for (auto& kv : known) { if (!avail.empty()) avail += ", "; avail += kv.first; }
                        error("XP2019", callee->span,
                              "`" + bare + "` has no method `" + m + "`",
                              (uint32_t)m.size(),
                              "available " + bare + " methods: " + avail +
                              " (richer operations are library functions in "
                              "~link \"collections\")");
                    }
                } else if ((int)(n->children.size() - 1) != kit->second) {
                    error("XP2004", n->span,
                          "`" + bare + "." + m + "` takes " +
                              std::to_string(kit->second) + " argument(s) but " +
                              std::to_string(n->children.size() - 1) + " were supplied",
                          (uint32_t)m.size());
                }
            }
            if (bare == "Vec" && targs.size() == 1) {
                if (m == "get" || m == "at" || m == "pop" || m == "remove_at" ||
                    m == "first" || m == "last" || m == "set") return targs[0];
                if (m == "len" || m == "size") return "int";
                if (m == "is_empty") return "bool";
                if (m == "push" || m == "clear" || m == "reserve") return "void";
            }
            if (bare == "Map" && targs.size() == 2) {
                if (m == "get" || m == "get_or" || m == "set") return targs[1];
                if (m == "has" || m == "is_empty") return "bool";
                if (m == "len" || m == "size" || m == "remove") return "int";
                if (m == "keys") return "Vec<" + targs[0] + ">";
                if (m == "values") return "Vec<" + targs[1] + ">";
                if (m == "clear") return "void";
            }
            if (bare == "Set" && targs.size() == 1) {
                if (m == "add" || m == "has" || m == "is_empty") return "bool";
                if (m == "len" || m == "size" || m == "remove") return "int";
                if (m == "to_vec") return "Vec<" + targs[0] + ">";
                if (m == "clear") return "void";
            }
            return "auto";
        }

        // A real impl method wins over a same-named closure field
        // (the field is still reachable by binding it first).
        auto mit = method_sigs_.find(base + "::" + callee->value);
        if (mit == method_sigs_.end()) mit = method_sigs_.find(bare + "::" + callee->value);
        if (mit != method_sigs_.end() && !mit->second.is_assoc) {
            auto& sig = mit->second.sig;
            if (sig.param_types.size() != n->children.size() - 1)
                error("XP2004", n->span,
                      "method `" + callee->value + "` takes " +
                          std::to_string(sig.param_types.size()) + " argument(s) but " +
                          std::to_string(n->children.size() - 1) + " were supplied",
                      (uint32_t)callee->value.size());
            // The method's own type parameters (`pulse map<U>(...)`
            // inside `impl<T> Box<T>`) are inference variables at
            // the call site, exactly as for a generic pulse: the
            // receiver fixes the impl parameters, then each
            // argument — a closure's annotated parameter/return
            // types or its body's return type included — binds or
            // conflicts with the method parameters via unify.
            std::vector<std::string> mtparams;
            std::unordered_map<std::string, std::string> mbounds;
            for (auto& tp : sig.type_params) {
                mtparams.push_back(tp.name);
                mbounds[tp.name] = tp.bound;
            }
            std::unordered_map<std::string, std::string> msubst;
            auto msubst_type = [&](const std::string& t) {
                std::string r = substitute_type_words(
                    t, mit->second.type_params, targs);
                std::vector<std::string> args;
                for (auto& tp : mtparams)
                    args.push_back(msubst.count(tp) ? msubst[tp] : tp);
                return substitute_type_words(r, mtparams, args);
            };
            std::string ret_pattern = substitute_type_words(
                sig.return_type, mit->second.type_params, targs);
            if (!expected.empty() && !mtparams.empty())
                unify_pattern(ret_pattern, expected, mtparams, msubst);
            std::vector<std::string> patterns;
            for (auto& pt : sig.param_types)
                patterns.push_back(substitute_type_words(
                    pt, mit->second.type_params, targs));
            for (size_t i = 1; i < n->children.size(); i++) {
                std::string pattern = i - 1 < patterns.size() ? patterns[i - 1] : "";
                std::string want = pattern.empty() ? "" : msubst_type(pattern);
                std::vector<std::string> saved_inference = inference_tparams_;
                for (auto& tp : mtparams)
                    if (!msubst.count(tp)) inference_tparams_.push_back(tp);
                std::string got = check_expr(n->children[i], want);
                inference_tparams_ = saved_inference;
                if (pattern.empty() || got.empty() || got == "auto") continue;
                if (mtparams.empty() || !mentions_any(pattern, mtparams)) {
                    check_assignable(want, got, span_with_extent(n->children[i]),
                                     "argument");
                    continue;
                }
                std::unordered_map<std::string, std::string> before = msubst;
                if (!unify_pattern(pattern, got, mtparams, msubst)) {
                    msubst = before;
                    std::vector<std::string> abstract = mtparams;
                    abstract.insert(abstract.end(), current_fn_tparams_.begin(),
                                    current_fn_tparams_.end());
                    auto numericish = [](const std::string& t) {
                        std::string b = fntype::strip_qualifiers(t);
                        return b == "bool" || is_numeric_type_name(b) ||
                               b == "i64" || b == "f64" || b == "double" ||
                               b == "byte";
                    };
                    if (!mentions_any(want, abstract) &&
                        !mentions_any(got, abstract) &&
                        !(numericish(want) && numericish(got))) {
                        error("XP2013", n->children[i]->span,
                              "mismatched types in argument: expected `" +
                                  fntype::strip_qualifiers(want) +
                                  "`, found `" + got + "`",
                              1, "the type parameter was already fixed by "
                                 "an earlier argument; every argument using "
                                 "it must agree on the concrete type");
                    }
                    continue;
                }
                for (auto& tp : mtparams) {
                    if (before.count(tp) || !msubst.count(tp)) continue;
                    std::string unmet = mbounds[tp].empty()
                        ? "" : first_unsatisfied_bound(msubst[tp], mbounds[tp]);
                    if (!unmet.empty())
                        error("XP2012", n->children[i]->span,
                              "type `" + msubst[tp] +
                                  "` does not satisfy bound `" + unmet +
                                  "` required by type parameter `" + tp + "`",
                              1, "`" + unmet + "` requires an `impl " + unmet +
                                     " for " + msubst[tp] +
                                     "` (or, for Numeric, int/float)");
                }
            }
            std::vector<std::string> subst_params;
            for (auto& pattern : patterns) subst_params.push_back(msubst_type(pattern));
            // XP3002: the receiver is borrowed for the call, so a
            // `mut_ref`/`own` argument naming the same place
            // (`c.add_other(c)`) aliases the receiver borrow.
            {
                std::string recv_place = place_path_of(obj);
                if (!recv_place.empty()) {
                    for (size_t i = 0; i < subst_params.size() &&
                                       i + 1 < n->children.size(); i++) {
                        std::string qa = qualifier_of(subst_params[i]);
                        if (qa != "mut_ref" && qa != "own") continue;
                        std::string pa = place_path_of(n->children[i + 1]);
                        if (pa.empty() || !lys_paths_alias(recv_place, pa))
                            continue;
                        error("XP3002", n->children[i + 1]->span,
                              "cannot borrow `" + pa + "` as `" + qa +
                                  "` because the receiver `" + recv_place +
                                  "` is already borrowed for this call",
                              (uint32_t)pa.size(),
                              "`" + recv_place + "` and `" + pa +
                                  "` are the same place, so the receiver "
                                  "and the argument alias mid-call; bind "
                                  "a copy for one side (`shadow copy = " +
                                  pa + "`) and pass that instead");
                    }
                }
            }
            apply_call_ownership(subst_params, n);
            std::string ret = msubst_type(ret_pattern);
            if (mentions_any(ret, mtparams)) return "auto";
            return ret;
        }

        // Closure stored in a forge field: `obj.handler(x)`.
        auto fit = forge_fields_.find(base);
            if (fit == forge_fields_.end()) fit = forge_fields_.find(bare);
        if (fit != forge_fields_.end()) {
            auto it = fit->second.find(callee->value);
            if (it != fit->second.end()) {
                std::vector<std::string> tparams;
                auto tpit = forge_tparams_.find(bare);
                if (tpit != forge_tparams_.end()) tparams = tpit->second;
                std::string field_type = substitute_type_words(it->second, tparams, targs);
                if (fntype::is_fn_type(field_type))
                    return check_closure_call(n, field_type,
                                              "closure field `" + callee->value + "`");
                error("XP2003", callee->span,
                      "field `" + callee->value + "` of type `" + field_type +
                          "` is not a function and cannot be called",
                      (uint32_t)callee->value.size());
                for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
                return "auto";
            }
        }
        if (fit != forge_fields_.end()) {
            // Known forge, unknown method/field: XP2019 here rather
            // than a raw C++ member error downstream.
            std::string avail;
            for (auto& kv : fit->second) { if (!avail.empty()) avail += ", "; avail += kv.first; }
            for (auto& kv : method_sigs_) {
                if (kv.first.rfind(bare + "::", 0) == 0 && !kv.second.is_assoc) {
                    if (!avail.empty()) avail += ", ";
                    avail += kv.first.substr(bare.size() + 2);
                }
            }
            error("XP2019", callee->span,
                  "no method `" + callee->value + "` found for type `" + bare + "`",
                  (uint32_t)callee->value.size(),
                  avail.empty() ? std::string("declare it in an `impl " + bare + " { ... }` block")
                                : "available fields/methods: " + avail);
            for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
            return "auto";
        }
        if (obj_type == "str") {
            for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
            if (callee->value == "len" || callee->value == "char_len_at") return "int";
            if (callee->value == "byte_at") return "u8";
            if (callee->value == "char_at") return "char";
            if (callee->value == "slice") return "str";
            return "auto";
        }
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return "auto";
    }

    // Computed callee: immediate lambda, closure returned from a
    // call, closure out of a Vec, tuple element, ...
    if (callee->kind != NodeKind::Identifier && callee->kind != NodeKind::PathExpr) {
        std::string callee_type = check_expr(callee);
        if (fntype::is_fn_type(callee_type))
            return check_closure_call(n, callee_type, "this closure");
        if (!callee_type.empty() && callee_type != "auto")
            error("XP2003", callee->span,
                  "a value of type `" + callee_type + "` is not a function and cannot be called",
                  1, "only pulses and closures (type `pulse(...) -> ...`) can be called");
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return "auto";
    }

    // Path callee: Realm::pulse(...) / Type::assoc(...) /
    // Realm::Enum::Variant(...) construction outside the realm.
    if (callee->kind == NodeKind::PathExpr) {
        {
            size_t cc0 = callee->value.rfind("::");
            if (cc0 != std::string::npos) {
                std::string enum_name = callee->value.substr(0, cc0);
                std::string variant_name = callee->value.substr(cc0 + 2);
                auto eit = enum_decl_nodes_.find(enum_name);
                if (eit != enum_decl_nodes_.end()) {
                    const ASTNode* variant = nullptr;
                    for (auto& v : eit->second->children)
                        if (v && v->kind == NodeKind::EnumVariant &&
                            v->value == variant_name)
                            variant = v.get();
                    if (!variant) {
                        error("XP2019", callee->span,
                              "enum `" + enum_name + "` has no variant `" +
                                  variant_name + "`",
                              (uint32_t)variant_name.size());
                        for (size_t i = 1; i < n->children.size(); i++)
                            check_expr(n->children[i]);
                        return enum_name;
                    }
                    if (variant->children.size() != n->children.size() - 1)
                        error("XP2004", n->span,
                              "variant `" + callee->value + "` takes " +
                                  std::to_string(variant->children.size()) +
                                  " argument(s) but " +
                                  std::to_string(n->children.size() - 1) +
                                  " were supplied",
                              (uint32_t)variant_name.size());
                    std::string ebase;
                    auto targs = split_type_args(
                        fntype::strip_qualifiers(expected), ebase);
                    std::vector<std::string> tparams;
                    for (auto& c : eit->second->children)
                        if (c && c->kind == NodeKind::TypeParamDecl)
                            tparams.push_back(c->value);
                    for (size_t i = 1; i < n->children.size(); i++) {
                        std::string want;
                        if (i - 1 < variant->children.size() &&
                            variant->children[i - 1])
                            want = substitute_type_words(
                                variant->children[i - 1]->extra, tparams, targs);
                        std::string got = check_expr(n->children[i], want);
                        if (!want.empty()) {
                            check_assignable(want, got, span_with_extent(n->children[i]),
                                             "argument");
                            apply_own_sink(want, n->children[i],
                                           "enum payload");
                        }
                    }
                    if (!expected.empty() &&
                        (ebase == enum_name ||
                         bare_type_name(ebase) == bare_type_name(enum_name)))
                        return expected;
                    return enum_name;
                }
            }
        }
        size_t cc = callee->value.rfind("::");
        std::string last = cc == std::string::npos ? callee->value
                                                   : callee->value.substr(cc + 2);
        std::string head = cc == std::string::npos ? ""
            : bare_type_name(callee->value.substr(0, cc));
        auto mit = method_sigs_.find(head + "::" + last);
        const FunctionSig* sig = nullptr;
        if (mit != method_sigs_.end() && mit->second.is_assoc) sig = &mit->second.sig;
        else if (auto* sym = symtab_.lookup(callee->value) ? symtab_.lookup(callee->value)
                                                           : symtab_.lookup(last)) {
            if (sym->kind == SymbolKind::Function) { sym->is_used = true; sig = sym->fn_sig ? &*sym->fn_sig : nullptr; }
        }
        if (sig) {
            if (sig->param_types.size() != n->children.size() - 1)
                error("XP2004", n->span,
                      "this function takes " + std::to_string(sig->param_types.size()) +
                          " argument(s) but " + std::to_string(n->children.size() - 1) +
                          " were supplied",
                      (uint32_t)callee->value.size());
            // A generic associated function (`pulse apply<U>(...)`
            // inside `impl Runner`, or any associated function of a
            // generic impl, `Box::make(41)` for `impl<T> Box<T>`):
            // there is no receiver to fix the impl parameters, so
            // impl and method parameters alike are inference
            // variables at the call site, exactly as for a generic
            // pulse — explicit type arguments, the expected result,
            // each argument (a closure's annotated parameter/return
            // types or its body's return type included) bind or
            // conflict via unify. Explicit arguments name the
            // function's own parameters when it has any
            // (`Runner::apply<int>(...)`, `Box::wrap<str>(...)`);
            // with none of its own they name the impl parameters
            // (`Box::make<int>(...)`), and a full impl-then-method
            // list is also accepted.
            const bool is_assoc = mit != method_sigs_.end() && mit->second.is_assoc;
            std::vector<std::string> aparams;
            std::unordered_map<std::string, std::string> abounds;
            if (is_assoc) {
                for (auto& tp : mit->second.type_params) aparams.push_back(tp);
                for (auto& tp : sig->type_params) {
                    aparams.push_back(tp.name);
                    abounds[tp.name] = tp.bound;
                }
            }
            if (!aparams.empty()) {
                std::unordered_map<std::string, std::string> asubst;
                auto tait = callee->attrs.find("type_args");
                if (tait != callee->attrs.end()) {
                    auto given = fntype::split_top_level(tait->second);
                    size_t impl_n = mit->second.type_params.size();
                    size_t meth_n = sig->type_params.size();
                    if (meth_n > 0 && given.size() == meth_n) {
                        for (size_t i = 0; i < meth_n; i++)
                            asubst[sig->type_params[i].name] = given[i];
                    } else if (given.size() == aparams.size()) {
                        for (size_t i = 0; i < aparams.size(); i++)
                            asubst[aparams[i]] = given[i];
                    } else if (meth_n == 0 && given.size() == impl_n) {
                        for (size_t i = 0; i < impl_n; i++)
                            asubst[aparams[i]] = given[i];
                    }
                }
                auto asubst_type = [&](const std::string& t) {
                    std::vector<std::string> args;
                    for (auto& tp : aparams)
                        args.push_back(asubst.count(tp) ? asubst[tp] : tp);
                    return substitute_type_words(t, aparams, args);
                };
                if (!expected.empty())
                    unify_pattern(sig->return_type, expected, aparams, asubst);
                for (size_t i = 1; i < n->children.size(); i++) {
                    std::string pattern = i - 1 < sig->param_types.size()
                        ? sig->param_types[i - 1] : "";
                    std::string want = pattern.empty() ? "" : asubst_type(pattern);
                    std::vector<std::string> saved_inference = inference_tparams_;
                    for (auto& tp : aparams)
                        if (!asubst.count(tp)) inference_tparams_.push_back(tp);
                    std::string got = check_expr(n->children[i], want);
                    inference_tparams_ = saved_inference;
                    if (pattern.empty() || got.empty() || got == "auto") continue;
                    if (!mentions_any(pattern, aparams)) {
                        check_assignable(want, got, span_with_extent(n->children[i]),
                                         "argument");
                        continue;
                    }
                    std::unordered_map<std::string, std::string> before = asubst;
                    if (!unify_pattern(pattern, got, aparams, asubst)) {
                        asubst = before;
                        std::vector<std::string> abstract = aparams;
                        abstract.insert(abstract.end(), current_fn_tparams_.begin(),
                                        current_fn_tparams_.end());
                        auto numericish = [](const std::string& t) {
                            std::string b = fntype::strip_qualifiers(t);
                            return b == "bool" || is_numeric_type_name(b) ||
                                   b == "i64" || b == "f64" || b == "double" ||
                                   b == "byte";
                        };
                        if (!mentions_any(want, abstract) &&
                            !mentions_any(got, abstract) &&
                            !(numericish(want) && numericish(got))) {
                            error("XP2013", n->children[i]->span,
                                  "mismatched types in argument: expected `" +
                                      fntype::strip_qualifiers(want) +
                                      "`, found `" + got + "`",
                                  1, "the type parameter was already fixed by "
                                     "an earlier argument; every argument using "
                                     "it must agree on the concrete type");
                        }
                        continue;
                    }
                    for (auto& tp : aparams) {
                        if (before.count(tp) || !asubst.count(tp)) continue;
                        std::string unmet = abounds[tp].empty()
                            ? "" : first_unsatisfied_bound(asubst[tp], abounds[tp]);
                        if (!unmet.empty())
                            error("XP2012", n->children[i]->span,
                                  "type `" + asubst[tp] +
                                      "` does not satisfy bound `" + unmet +
                                      "` required by type parameter `" + tp + "`",
                                  1, "`" + unmet + "` requires an `impl " + unmet +
                                         " for " + asubst[tp] +
                                         "` (or, for Numeric, int/float)");
                    }
                }
                std::vector<std::string> subst_params;
                for (auto& pt : sig->param_types) subst_params.push_back(asubst_type(pt));
                apply_call_ownership(subst_params, n);
                std::string ret = asubst_type(sig->return_type);
                if (mentions_any(ret, aparams)) return "auto";
                return sig->is_async ? "auto" : ret;
            }
            for (size_t i = 1; i < n->children.size(); i++) {
                std::string want = i - 1 < sig->param_types.size() ? sig->param_types[i - 1] : "";
                std::string got = check_expr(n->children[i], want);
                if (!want.empty())
                    check_assignable(want, got, span_with_extent(n->children[i]), "argument");
            }
            apply_call_ownership(sig->param_types, n);
            return sig->is_async ? "auto" : sig->return_type;
        }
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return "auto";
    }

    // Plain identifier callee. Inside a realm, an unqualified
    // call resolves to that realm's own member first (same-named
    // members in other realms must not shadow it), then outward.
    Symbol* sym = nullptr;
    for (size_t depth = realm_stack_.size(); depth > 0 && !sym; depth--) {
        std::string q;
        for (size_t i = 0; i < depth; i++) q += realm_stack_[i] + "::";
        sym = symtab_.lookup(q + callee->value);
    }
    if (!sym) sym = symtab_.lookup(callee->value);
    if (!sym && is_extended_numeric_type_name(callee->value)) {
        // Extended numeric construction (decimal("1.20"),
        // f32x4(a, b, c, d)); argument shapes are checked by the
        // numeric typer, which runs after monomorphization.
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return callee->value;
    }
    if (!sym) {
        if (!current_decl_name_.empty() && callee->value == current_decl_name_) {
            error("XP2066", callee->span,
                  "closure `" + callee->value + "` cannot capture itself",
                  (uint32_t)callee->value.size(),
                  "captures snapshot values at creation, before `" + callee->value +
                      "` exists; use a named pulse for recursion");
            for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
            return "auto";
        }
        auto suggestion = symtab_.suggest_similar(callee->value, SymbolKind::Function);
        std::optional<std::string> help;
        if (callee->value == "println" || callee->value == "eprintln") {
            // Removed in favour of the one canonical output form.
            help = "`" + callee->value + "` was removed: `beam` is the "
                   "canonical way to print a value with a newline "
                   "(print/eprint write a str without one)";
        } else if (suggestion.has_value()) {
            help = "did you mean `" + *suggestion + "`?";
        } else if (std::string mod = stdlib_module_for(callee->value); !mod.empty()) {
            help = "`" + callee->value + "` is provided by the standard library `" +
                   mod + "` module; add ~link \"" + mod + "\" at the top of the file";
        } else if (callee->value.size() > 2) {
            help = "if this is a standard library function, check that the "
                   "module providing it is linked with ~link \"<module>\"";
        }
        error("XP2002", callee->span,
              "cannot find function `" + callee->value + "` in this scope",
              (uint32_t)callee->value.size(), help, std::nullopt, "",
              (callee->value != "println" &&
               callee->value != "eprintln")
                  ? suggestion
                  : std::nullopt);
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return "auto";
    }

    sym->is_used = true;

    if (sym->kind == SymbolKind::Variable) {
        // Calling through a closure variable — the whole point of
        // function values. Anything else is XP2003, as before.
        if (fntype::is_fn_type(sym->type))
            return check_closure_call(n, sym->type, "closure `" + callee->value + "`");
        error("XP2003", callee->span,
              "`" + callee->value + "` is not a function and cannot be called",
              (uint32_t)callee->value.size(),
              "`" + callee->value + "` has type `" + sym->type +
                  "`; only pulses and closures (type `pulse(...) -> ...`) can be called");
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return "auto";
    }
    if (sym->kind != SymbolKind::Function) {
        error("XP2003", callee->span,
              "`" + callee->value + "` is not a function and cannot be called",
              (uint32_t)callee->value.size());
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return "auto";
    }

    if (!sym->fn_sig) { // builtin placeholder (panic)
        for (size_t i = 1; i < n->children.size(); i++) check_expr(n->children[i]);
        return "auto";
    }

    const FunctionSig& sig = *sym->fn_sig;
    size_t expected_args = sig.param_types.size();
    size_t actual = n->children.size() - 1;
    bool has_auto_param = false;
    for (auto& t : sig.param_types) if (t == "auto") has_auto_param = true;
    if (!has_auto_param && expected_args != actual) {
        std::string params;
        for (size_t i = 0; i < sig.param_types.size(); i++) {
            if (i) params += ", ";
            params += sig.param_types[i];
        }
        error("XP2004", n->span,
              "this function takes " + std::to_string(expected_args) +
                  (expected_args == 1 ? " argument" : " arguments") + " but " +
                  std::to_string(actual) + (actual == 1 ? " was" : " were") + " supplied",
              (uint32_t)callee->value.size(),
              "`" + callee->value + "` expects (" + params + ")");
    }

    if (sig.type_params.empty()) {
        for (size_t i = 0; i < actual; i++) {
            std::string want = i < expected_args ? sig.param_types[i] : "";
            std::string got = check_expr(n->children[i + 1], want);
            if (!want.empty() && want != "auto")
                check_assignable(want, got, span_with_extent(n->children[i + 1]), "argument");
        }
        apply_call_ownership(sig.param_types, n);
        return sig.is_async ? "auto" : sig.return_type;
    }

    // Generic pulse: infer type arguments sequentially so a lambda
    // argument gets a concrete expected type whenever an earlier
    // argument (or explicit type arguments) already fixed it:
    // `map(v, |x| x * 2)` with map<T>(Vec<T>, pulse(T) -> T).
    std::vector<std::string> tparams;
    std::unordered_map<std::string, std::string> bounds;
    for (auto& tp : sig.type_params) { tparams.push_back(tp.name); bounds[tp.name] = tp.bound; }
    std::unordered_map<std::string, std::string> subst;
    auto tait = callee->attrs.find("type_args");
    if (tait != callee->attrs.end()) {
        auto given = fntype::split_top_level(tait->second);
        if (given.size() == tparams.size())
            for (size_t i = 0; i < tparams.size(); i++) subst[tparams[i]] = given[i];
    }
    auto subst_type = [&](const std::string& t) {
        std::vector<std::string> args;
        for (auto& tp : tparams) args.push_back(subst.count(tp) ? subst[tp] : tp);
        return substitute_type_words(t, tparams, args);
    };
    // The expected return type can fix type arguments too
    // (`atom f: pulse(int) -> int = make_adder(5)` shapes).
    if (!expected.empty()) unify_pattern(sig.return_type, expected, tparams, subst);

    for (size_t i = 0; i < actual; i++) {
        std::string pattern = i < expected_args ? sig.param_types[i] : "";
        std::string want = pattern.empty() ? "" : subst_type(pattern);
        // Still-unbound type parameters are inference variables
        // while this argument is checked: a closure argument may
        // bind them through its annotated parameter/return types
        // (`run(|bx: Box<int>| ...)` for run<T>(pulse(Box<T>) -> T))
        // or through its body's return type (`map2(v, |x| f"{x}")`
        // binding U = str). The unify below then binds/conflicts.
        std::vector<std::string> saved_inference = inference_tparams_;
        for (auto& tp : tparams)
            if (!subst.count(tp)) inference_tparams_.push_back(tp);
        std::string got = check_expr(n->children[i + 1], want);
        inference_tparams_ = saved_inference;
        if (pattern.empty() || got.empty() || got == "auto") continue;
        std::unordered_map<std::string, std::string> before = subst;
        if (!unify_pattern(pattern, got, tparams, subst)) {
            // Conflict: an earlier argument (or the expected return
            // type) already fixed this parameter's concrete type and
            // this argument disagrees — e.g. option_unwrap_or(o, 5)
            // where o: Option<Json> fixes T = Json and 5 is an int.
            // unify_pattern leaves subst unchanged on a direct
            // conflict, so compare the already-substituted `want`
            // against `got` instead of diffing subst (the old diff
            // never fired and the mismatch leaked downstream as a
            // raw backend/C++ error). Numeric-family coercions
            // (int literal for a float T) stay allowed, matching
            // check_assignable.
            subst = before;
            std::vector<std::string> abstract = tparams;
            abstract.insert(abstract.end(), current_fn_tparams_.begin(),
                            current_fn_tparams_.end());
            auto numericish = [](const std::string& t) {
                std::string b = fntype::strip_qualifiers(t);
                return b == "bool" || is_numeric_type_name(b) || b == "i64" ||
                       b == "f64" || b == "double" || b == "byte";
            };
            if (!mentions_any(want, abstract) && !mentions_any(got, abstract) &&
                !(numericish(want) && numericish(got))) {
                error("XP2013", n->children[i + 1]->span,
                      "mismatched types in argument: expected `" +
                          fntype::strip_qualifiers(want) + "`, found `" + got + "`",
                      1, "the type parameter was already fixed by an earlier "
                         "argument; every argument using it must agree on the "
                         "concrete type");
            }
            continue;
        }
        for (auto& tp : tparams) {
            if (before.count(tp) || !subst.count(tp)) continue;
            std::string unmet = bounds[tp].empty()
                ? "" : first_unsatisfied_bound(subst[tp], bounds[tp]);
            if (!unmet.empty())
                error("XP2012", n->children[i + 1]->span,
                      "type `" + subst[tp] + "` does not satisfy bound `" + unmet +
                          "` required by type parameter `" + tp + "`",
                      1, "`" + unmet + "` requires an `impl " + unmet + " for " +
                             subst[tp] + "` (or, for Numeric, int/float)");
        }
    }
    {
        // Ownership sees substituted types: `own T` with T fixed
        // to a scalar at this call site copies and does not move.
        std::vector<std::string> subst_params;
        for (auto& pt : sig.param_types) subst_params.push_back(subst_type(pt));
        apply_call_ownership(subst_params, n);
    }
    std::string ret = subst_type(sig.return_type);
    if (mentions_any(ret, tparams)) return "auto"; // unresolved: don't guess a binding type
    return sig.is_async ? "auto" : ret;
}

std::string SemanticAnalyzer::check_assign(const ASTNodePtr& n) {
    if (n->children.size() < 2) {
        for (auto& c : n->children) check_expr(c);
        return "auto";
    }
    auto& target = n->children[0];
    std::string target_type = "auto";
    bool target_known = false;
    bool compound = n->value != "=" && !n->value.empty();
    // XP3003: mutation through a read-only `ref` — a field or
    // index assignment rooted at a `ref` parameter/binding. This
    // used to be a raw C++ const error on the transpiler and
    // silently mutate (or mutate a copy) on LLVM.
    if (target && (target->kind == NodeKind::MemberExpr ||
                   target->kind == NodeKind::IndexExpr) &&
        expr_qualifier(target) == "ref") {
        std::string root_name = root_name_of(target);
        error("XP3003", target->span,
              "cannot assign through `" + root_name +
                  "`, as it is a read-only `ref`",
              (uint32_t)root_name.size(),
              "declare the parameter `mut_ref` if this pulse should "
              "change the caller's value, or bind a local copy "
              "with `shadow`");
    }
    // XP3008: assigning the container being iterated (or an
    // element/field of it) invalidates the iteration.
    if (target)
        check_iteration_invalidation(place_path_of(target), target->span,
                                     compound ? "mutate" : "assign to");
    // Container round-trip provenance: storing into an element
    // or field (`box[0] = v`, `h.items = v`) adds the value's
    // ref origin to the root binding's store set.
    if (!compound && target &&
        (target->kind == NodeKind::MemberExpr ||
         target->kind == NodeKind::IndexExpr)) {
        std::string root = root_name_of(target);
        if (auto* sym = symtab_.lookup(root)) {
            std::string o = ref_origin_of(n->children[1]);
            if (!o.empty()) sym->elem_ref_origins.insert(o);
        }
    }
    if (target && target->kind == NodeKind::Identifier) {
        auto* sym = symtab_.lookup(target->value);
        if (!sym) {
            check_identifier(target);
            check_expr(n->children[1]);
            return "auto";
        }
        sym->is_used = true;
        target_type = sym->type;
        target_known = true;
        if (compound) note_value_use(sym, target->span); // `xs += ...` reads xs
        if (qualifier_of(sym->type) == "ref") {
            error("XP3003", target->span,
                  "cannot assign to `" + target->value +
                      "`, as it is a read-only `ref` parameter",
                  (uint32_t)target->value.size(),
                  "declare the parameter `mut_ref " +
                      fntype::strip_qualifiers(sym->type) +
                      "` if this pulse should change the caller's value, or "
                      "bind a local copy with `shadow`");
        }
        if (!sym->is_mutable) {
            error("XP2030", target->span,
                  "cannot assign to `" + target->value + "`, as it is declared with `atom`",
                  (uint32_t)target->value.size(),
                  "consider using `shadow` instead of `atom` if this value needs to change");
        }
        if (sym->kind == SymbolKind::Variable && !sym->is_global_storage &&
            sym->decl_boundary != current_boundary())
            error("XP2062", target->span,
                  "`" + target->value + "` is declared outside this pulse and cannot be assigned here",
                  (uint32_t)target->value.size(),
                  "pass it in as a parameter or capture it in a closure created in the same pulse");
    } else if (target) {
        // A plain assignment target is written, not read: a
        // moved place may be reinitialised (`h.items = spawn
        // ...` after `take(h.items)`). A compound target reads.
        if (!compound) place_root_depth_++;
        target_type = check_expr(target);
        if (!compound) place_root_depth_--;
        target_known = target_type != "auto";
    }
    if (compound && fntype::is_fn_type(target_type))
        error("XP2064", n->span,
              "operator `" + n->value + "` is not defined for a closure",
              1, "assign a new closure with `=` instead");
    std::string got = check_expr(n->children[1], compound ? "" : target_type);
    // XP3009: storing an aggregate into storage declared
    // outside the innermost capsule. The stored copy is
    // allocated in the capsule arena and would dangle at bulk
    // exit. Compound str append is exempt: it copies bytes
    // into the target's own buffer. Scalar assignment crosses
    // freely.
    if (capsule_depth_ > 0 && target &&
        root_capsule_depth(target) < capsule_depth_ &&
        value_capsule_depth(n->children[1]) >= capsule_depth_ &&
        !lys_is_scalar(got) && got != "auto" && !got.empty() &&
        !(compound && fntype::strip_qualifiers(target_type) == "str"))
        capsule_escape_error(n->children[1]->span,
            "storing an aggregate value into `" +
            root_name_of(target) +
            "`, which is declared outside the capsule");
    if (capsule_depth_ == 0 && target &&
        (target->kind == NodeKind::MemberExpr ||
         target->kind == NodeKind::IndexExpr ||
         (target->kind == NodeKind::Identifier &&
          symtab_.lookup(target->value) &&
          symtab_.lookup(target->value)->is_global_storage)) &&
        !lys_is_scalar(got))
        note_alloc_escape(n->children[1], "global-escape");
    if (!compound && target_known) {
        check_assignable(target_type, got, span_with_extent(n->children[1]), "assignment");
        // Qualifier lattice at assignment: a `mut_ref` target
        // cannot be assigned a `ref` value (XP3003); an `own`
        // target (binding, field or element) is an own sink
        // (XP3006 for borrowed, move for owned).
        if (qualifier_of(target_type) == "mut_ref")
            check_qualifier_flow(target_type, n->children[1], "assignment");
        apply_own_sink(target_type, n->children[1], "assignment");
    }
    // A plain assignment to a moved place reinitialises it.
    if (!compound && target &&
        target->kind == NodeKind::MemberExpr) {
        // Reassigning a closure field may install a
        // different closure: the old summary no longer
        // applies (other fields keep theirs; reassigning
        // `o.inner` also kills `inner.score`). A
        // straight-line store of a visible closure (or an
        // aggregate whose closure fields are visible)
        // installs the new summary instead; a store
        // inside a branch/loop/lambda installs nothing,
        // since the other path may hold a different
        // closure at the join.
        auto [root, path] = lys_member_path(target);
        if (!root.empty())
            if (auto* root_sym = symtab_.lookup(root)) {
                lys_erase_field_path(
                    root_sym->field_lambda_literals, path);
                if (cond_depth_ == 0) {
                    if (ASTNodePtr lam =
                            visible_lambda_of(
                                n->children[1]))
                        root_sym->field_lambda_literals
                            [path] = lam;
                    else {
                        Symbol tmp;
                        note_field_lambda_literals(
                            tmp, n->children[1]);
                        for (auto& kv :
                             tmp.field_lambda_literals)
                            root_sym->field_lambda_literals
                                [path + "." + kv.first] =
                                kv.second;
                    }
                }
            }
    }
    if (!compound && target &&
        target->kind == NodeKind::IndexExpr &&
        !target->children.empty() && target->children[0] &&
        target->children[0]->kind ==
            NodeKind::Identifier) {
        // `hs[i] = elem` replaces one element: the
        // element summaries intersect with the stored
        // element, like a push.
        if (auto* root_sym = symtab_.lookup(
                target->children[0]->value))
            merge_elem_field_literals(*root_sym,
                                      n->children[1]);
    }
    if (target &&
        target->kind == NodeKind::MemberExpr) {
        // `hs[0].score = ..` / `m["a"].score = ..` writes
        // through an element place: that element may now
        // hold a different closure than every other
        // element agreed on, so the element summaries
        // drop (installing the new field closure for one
        // element only would summarise reads of the
        // others by the wrong body).
        ASTNodePtr node = target;
        bool through_index = false;
        while (node &&
               (node->kind == NodeKind::MemberExpr ||
                node->kind == NodeKind::IndexExpr) &&
               !node->children.empty() &&
               node->children[0]) {
            if (node->kind == NodeKind::IndexExpr)
                through_index = true;
            node = node->children[0];
        }
        if (through_index && node &&
            node->kind == NodeKind::Identifier)
            if (auto* root_sym =
                    symtab_.lookup(node->value)) {
                root_sym->elem_field_tracked = false;
                root_sym->elem_field_lambda_literals
                    .clear();
            }
    }
    if (!compound && target &&
        (target->kind == NodeKind::MemberExpr ||
         target->kind == NodeKind::IndexExpr)) {
        std::string place = place_path_of(target);
        if (auto* root_sym = symtab_.lookup(lys_place_root(place))) {
            for (auto it = root_sym->moved_places.begin();
                 it != root_sym->moved_places.end();) {
                if (lys_paths_alias(it->first, place))
                    it = root_sym->moved_places.erase(it);
                else
                    ++it;
            }
        }
    }
    // A plain reassignment gives a moved `shadow` a fresh value,
    // and re-roots its ref provenance at the new value.
    if (!compound && target && target->kind == NodeKind::Identifier) {
        if (auto* sym = symtab_.lookup(target->value)) {
            // Reassignment may install a different closure
            // (possibly on only one branch): the inferred
            // lambda region summary no longer applies.
            sym->lambda_literal = nullptr;
            sym->field_lambda_literals.clear();
            sym->elem_field_tracked = false;
            sym->elem_field_seen = false;
            sym->elem_field_lambda_literals.clear();
            if (cond_depth_ == 0) {
                sym->lambda_literal =
                    visible_lambda_of(n->children[1]);
                note_field_lambda_literals(
                    *sym, n->children[1]);
                note_elem_field_literals(
                    *sym, n->children[1]);
            }
            sym->moved = false;
            sym->moved_places.clear();
            sym->borrow_invalidated = false;
            sym->ref_origin = ref_origin_of(n->children[1]);
            sym->borrowed_origin =
                (qualifier_of(sym->type) == "ref" ||
                 qualifier_of(sym->type) == "mut_ref" ||
                 n->children[1]->kind == NodeKind::CallExpr)
                    ? borrowed_origin_of(n->children[1]) : std::string();
            sym->origin_place = place_path_of(n->children[1]);
            if (sym->origin_place.empty() && !sym->borrowed_origin.empty())
                sym->origin_place = sym->borrowed_origin;
            if (sym->origin_place.empty() && !sym->ref_origin.empty() &&
                sym->ref_origin != "<temporary>")
                sym->origin_place = sym->ref_origin;
            // Storing a ref to a local into a global escapes the
            // pulse exactly like returning it (XP3005).
            if (sym->is_global_storage && !sym->ref_origin.empty() &&
                (qualifier_of(sym->type) == "ref" ||
                 qualifier_of(sym->type) == "mut_ref"))
                error("XP3005", n->children[1]->span,
                      "cannot store a ref to `" + sym->ref_origin +
                          "` in global `" + target->value +
                          "`: the local is destroyed when this pulse "
                          "returns, so the borrow would dangle",
                      (uint32_t)sym->ref_origin.size(),
                      "store the value itself in the global so it owns "
                      "a copy");
        }
    }
    return target_type;
}

std::string SemanticAnalyzer::check_binary_op(const ASTNodePtr& n) {
    if (n->children.size() < 2) {
        for (auto& c : n->children) check_expr(c);
        return "auto";
    }
    std::string lt = check_expr(n->children[0]);
    const bool short_circuit = n->value == "&&" ||
        n->value == "||" || n->value == "and" ||
        n->value == "or";
    if (short_circuit) cond_depth_++;
    std::string rt = check_expr(n->children[1]);
    if (short_circuit) cond_depth_--;
    const std::string& op = n->value;
    const bool cmp = op == "==" || op == "!=" || op == "<" || op == "<=" ||
                     op == ">" || op == ">=";
    if (fntype::contains_fn_type(lt) || fntype::contains_fn_type(rt)) {
        if (cmp)
            error("XP2064", n->span,
                  "closures cannot be compared with `" + op +
                      "`: they have no equality or ordering",
                  (uint32_t)op.size(),
                  "compare the results of calling them instead");
        else if (op != "&&" && op != "||" && op != "and" && op != "or")
            error("XP2064", n->span,
                  "operator `" + op + "` is not defined for a closure",
                  (uint32_t)op.size(), "call the closure to get a value you can compute with");
    }
    // Raw pointers compare (==/!=/</<=/>/>=) but do not do
    // arithmetic: offset through an explicit integer cast so the
    // byte arithmetic is visible at the call site.
    {
        auto is_ptr = [](const std::string& t) {
            std::string s = fntype::strip_qualifiers(t);
            return s.compare(0, 5, "*mut ") == 0 || s.compare(0, 7, "*const ") == 0;
        };
        if (!cmp && op != "&&" && op != "||" && op != "and" && op != "or" &&
            (is_ptr(lt) || is_ptr(rt)))
            error("XP2064", n->span,
                  "operator `" + op + "` is not defined for a raw pointer",
                  (uint32_t)op.size(),
                  "cast to int, do the byte arithmetic, and cast back: "
                  "cast(cast(p, int) + 8, *mut void)");
    }
    if (cmp || op == "&&" || op == "||" || op == "and" || op == "or") return "bool";
    if (lt == "str" && rt == "str" && op == "+") return "str";
    if (is_numeric_type_name(lt) && is_numeric_type_name(rt)) {
        if (lt == rt) return lt;
        if ((lt == "int" && rt == "float") || (lt == "float" && rt == "int")) return "float";
        return lt;
    }
    return lt != "auto" ? lt : rt;
}

// ── Closures ──────────────────────────────────────────────────────
// Capture semantics (the contract every backend implements):
//   * Captures snapshot BY VALUE at creation: each captured
//     variable's current value is copied into a heap environment.
//     Later changes to the original local do not affect the closure,
//     and nothing can dangle.
//   * Copies of a closure SHARE that environment, so mutating a
//     captured `shadow` inside the closure persists across calls
//     and through copies — the counter pattern works:
//         shadow c = 0
//         atom inc = || -> int { c += 1; return c }
//         inc() == 1, inc() == 2, and the outer c is still 0.
//   * A nested closure snapshots from the outer closure's
//     environment at inner creation time; capturing another closure
//     copies the closure value, so the inner environment is shared.
namespace {

void collect_free_vars(const ASTNodePtr& n,
                       std::vector<std::unordered_set<std::string>>& scopes,
                       std::vector<std::string>& out,
                       std::unordered_set<std::string>& seen) {
    if (!n) return;
    auto is_bound = [&](const std::string& name) {
        for (auto& s : scopes) if (s.count(name)) return true;
        return false;
    };
    auto candidate = [&](const std::string& name) {
        if (!name.empty() && !is_bound(name) && !seen.count(name)) {
            seen.insert(name);
            out.push_back(name);
        }
    };
    switch (n->kind) {
        case NodeKind::Identifier:
            candidate(n->value);
            return;
        case NodeKind::LambdaExpr: {
            // A nested closure's captures are references HERE.
            auto it = n->attrs.find("captures");
            if (it != n->attrs.end())
                for (auto& c : fntype::parse_captures(it->second)) candidate(c.first);
            return;
        }
        case NodeKind::AtomDecl:
        case NodeKind::ShadowDecl:
            for (auto& c : n->children) collect_free_vars(c, scopes, out, seen);
            if (!n->value.empty() && !scopes.empty()) scopes.back().insert(n->value);
            return;
        case NodeKind::TupleDestructure: {
            if (n->children.empty()) return;
            collect_free_vars(n->children.back(), scopes, out, seen);
            for (size_t i = 0; i + 1 < n->children.size(); i++)
                if (n->children[i] && !scopes.empty())
                    scopes.back().insert(n->children[i]->value);
            return;
        }
        case NodeKind::Block:
            scopes.emplace_back();
            for (auto& c : n->children) collect_free_vars(c, scopes, out, seen);
            scopes.pop_back();
            return;
        case NodeKind::ForStmt: {
            if (!n->children.empty()) collect_free_vars(n->children[0], scopes, out, seen);
            scopes.emplace_back();
            if (!n->value.empty()) scopes.back().insert(n->value);
            for (size_t i = 1; i < n->children.size(); i++)
                collect_free_vars(n->children[i], scopes, out, seen);
            scopes.pop_back();
            return;
        }
        case NodeKind::ProbeStmt: {
            if (!n->children.empty()) collect_free_vars(n->children[0], scopes, out, seen);
            for (size_t i = 1; i < n->children.size(); i++) {
                auto& arm = n->children[i];
                if (!arm) continue;
                scopes.emplace_back();
                auto bit = arm->attrs.find("bindings");
                if (bit != arm->attrs.end()) {
                    size_t start = 0;
                    while (start <= bit->second.size()) {
                        size_t comma = bit->second.find(',', start);
                        std::string name = bit->second.substr(
                            start, comma == std::string::npos ? std::string::npos
                                                              : comma - start);
                        if (!name.empty()) scopes.back().insert(name);
                        if (comma == std::string::npos) break;
                        start = comma + 1;
                    }
                }
                for (auto& c : arm->children) collect_free_vars(c, scopes, out, seen);
                scopes.pop_back();
            }
            return;
        }
        case NodeKind::VortexStmt: {
            if (!n->children.empty()) collect_free_vars(n->children[0], scopes, out, seen);
            for (size_t i = 1; i < n->children.size(); i++) {
                if (!n->children[i]) continue;
                if (n->children[i]->kind == NodeKind::FinallyStmt) {
                    // Finally sees the enclosing scope only — the
                    // catch variable is not bound in it.
                    collect_free_vars(n->children[i], scopes, out, seen);
                } else {
                    scopes.emplace_back();
                    if (!n->value.empty()) scopes.back().insert(n->value);
                    collect_free_vars(n->children[i], scopes, out, seen);
                    scopes.pop_back();
                }
            }
            return;
        }
        case NodeKind::ScanStmt:
            candidate(n->value);
            return;
        case NodeKind::MemberExpr:
            if (!n->children.empty()) collect_free_vars(n->children[0], scopes, out, seen);
            return;
        case NodeKind::PulseDecl:
        case NodeKind::AsyncPulseDecl:
        case NodeKind::AbsorbStmt:
            // Boundaries: their free variables are not this closure's
            // captures (sema rejects cross-boundary references).
            return;
        default:
            for (auto& c : n->children) collect_free_vars(c, scopes, out, seen);
            return;
    }
}

} // namespace

std::string SemanticAnalyzer::check_lambda(const ASTNodePtr& expr,
                                           const std::string& expected) {
    // The body may run later or never: a closure-field
    // reassignment inside it installs no region summary.
    struct CondGuard {
        int& depth;
        explicit CondGuard(int& d) : depth(d) { depth++; }
        ~CondGuard() { depth--; }
    } cond_guard(cond_depth_);
    if (expr->children.empty()) return "auto";
    std::vector<ASTNodePtr> params(expr->children.begin(), expr->children.end() - 1);
    ASTNodePtr body = expr->children.back();

    std::vector<std::string> expected_params;
    std::string expected_ret;
    bool has_expected_fn = fntype::split_fn_type(expected, expected_params, expected_ret);
    if (!expected.empty() && expected != "auto" && !has_expected_fn &&
        !mentions_any(expected, current_fn_tparams_) &&
        !mentions_any(expected, inference_tparams_)) {
        error("XP2065", expr->span,
              "mismatched types: expected `" + expected + "`, found a closure",
              1, "a closure's type is written `pulse(int) -> int`");
    }
    if (has_expected_fn && expected_params.size() != params.size()) {
        error("XP2065", expr->span,
              "this closure takes " + std::to_string(params.size()) +
                  " parameter(s) but the expected type `" +
                  fntype::canonical(expected) + "` takes " +
                  std::to_string(expected_params.size()),
              1, "a closure's signature must match the expected type exactly");
    }

    // An annotated type against an expected type that mentions a
    // call-site inference variable is evidence for binding it, not
    // a mismatch — provided the shapes unify (`Box<int>` against
    // `Box<T>` binds T = int; `Vec<int>` against `Box<T>` is still
    // XP2065). The generic call's unify does the actual binding.
    auto check_shape = [&](const std::string& pattern, const std::string& actual,
                           const Span& span, const char* context) {
        if (!mentions_any(pattern, inference_tparams_)) {
            check_assignable(pattern, actual, span, context);
            return;
        }
        std::unordered_map<std::string, std::string> trial;
        if (!unify_pattern(pattern, actual, inference_tparams_, trial) &&
            !mentions_any(actual, current_fn_tparams_)) {
            error("XP2065", span,
                  std::string("mismatched types in ") + context + ": expected `" +
                      pattern + "`, found `" + actual + "`",
                  1,
                  "the annotated type must have the same shape as the "
                  "expected type `" + pattern + "`");
        }
    };

    // Parameter types: annotation wins, else the expected type.
    std::vector<std::string> param_types;
    for (size_t i = 0; i < params.size(); i++) {
        auto& p = params[i];
        if (!p->children.empty()) {
            error("XP2060", p->span,
                  "closure parameters cannot have default values",
                  (uint32_t)p->value.size(),
                  "give the parameter a type instead: `|" + p->value + ": int| ...`");
        }
        std::string t = p->extra;
        if (t.empty() && i < expected_params.size()) t = expected_params[i];
        if (t.empty() || t == "auto") {
            error("XP2060", p->span,
                  "cannot infer the type of closure parameter `" + p->value + "`",
                  (uint32_t)p->value.size(),
                  "annotate it, e.g. `|" + p->value + ": int| ...`, or annotate the "
                  "binding: `atom f: pulse(int) -> int = |" + p->value + "| ...`");
            t = "int"; // keep checking the body with something concrete
        } else if (!p->extra.empty() && i < expected_params.size()) {
            check_shape(expected_params[i], p->extra, span_with_extent(p), "closure parameter");
        }
        validate_type_string(t, p->span, "parameter", true);
        p->extra = t;
        param_types.push_back(t);
    }

    // Return type: annotation, else expected, else inferred. An
    // expected return mentioning a call-site inference variable
    // (`pulse(T) -> U` with U unbound) is instead inferred from
    // the body, so the body's return type binds the variable at
    // the call site; the shape is checked once it is known. A
    // function-typed expected return keeps the expected type, so
    // a nested closure still gets its parameter types from it.
    std::string ret = expr->extra2;
    const bool infer_from_body =
        ret.empty() && has_expected_fn && expected_ret != "auto" &&
        mentions_any(expected_ret, inference_tparams_) &&
        !fntype::contains_fn_type(expected_ret);
    if (ret.empty() && has_expected_fn && expected_ret != "auto" && !infer_from_body)
        ret = expected_ret;
    const bool infer_ret = ret.empty();
    if (!expr->extra2.empty() && has_expected_fn && expected_ret != "auto")
        check_shape(expected_ret, expr->extra2, span_with_extent(expr), "closure return type");
    if (!ret.empty()) validate_type_string(ret, expr->span, "return type", true);

    // Check the body with the closure as the enclosing function:
    // `?` and bare `return` mean the closure's return type.
    const std::string saved_name = current_fn_name_;
    const std::string saved_ret = current_fn_ret_;
    const std::string saved_decl = current_decl_name_;
    current_fn_name_ = "<closure>";
    current_fn_ret_ = infer_ret ? "auto" : ret;
    // Self-capture: the binding being initialised is not yet in scope
    // inside its own closure. Keep current_decl_name_ for the
    // immediate lambda so references report XP2066; a nested lambda
    // created when the outer body runs may legitimately capture it
    // by then, so clear it at depth > 0.
    if (lambda_depth_ > 0) current_decl_name_.clear();
    lambda_depth_++;
    // A closure body is a separate boundary: it runs when
    // called, not where written, so capsule depth resets (the
    // closure value itself may not escape a capsule, XP3009).
    int saved_capsule_depth = capsule_depth_;
    capsule_depth_ = 0;
    size_t deferred_before = deferred_propagate_.size();
    if (infer_ret) inferring_lambda_ret_++;

    // Captures snapshot by value, so moves inside the closure
    // body touch the snapshot, never the outer locals: snapshot
    // the moved state here and restore it after the body, or a
    // `take(xs)` inside a closure would poison the outer `xs`
    // with a false XP3001.
    MovedState lambda_entry = snapshot_moved();
    symtab_.push_scope();
    for (size_t i = 0; i < params.size(); i++) {
        Symbol sym;
        sym.name = params[i]->value;
        sym.kind = SymbolKind::Variable;
        sym.type = param_types[i];
        sym.declared_at = params[i]->span;
        sym.is_used = true;
        sym.is_parameter = true;
        declare_sym(sym);
    }

    std::string body_type;
    if (body->kind == NodeKind::Block) {
        return_types_stack_.emplace_back();
        check_block(body);
        std::vector<std::string> rets = return_types_stack_.back();
        return_types_stack_.pop_back();
        if (infer_ret) {
            ret = "void";
            for (auto& r : rets) {
                if (r.empty() || r == "void") continue;
                if (ret == "void") { ret = r; continue; }
                if (normalize_type(ret) == normalize_type(r)) continue;
                if ((ret == "int" && r == "float") || (ret == "float" && r == "int")) {
                    ret = "float";
                    continue;
                }
                if (r != "auto" && ret != "auto")
                    error("XP2065", expr->span,
                          "closure returns both `" + ret + "` and `" + r + "`",
                          1, "annotate the return type: `|...| -> " + ret + " { ... }`");
            }
            if (ret == "auto") {
                error("XP2060", expr->span,
                      "cannot infer this closure's return type",
                      1, "annotate it: `|x: int| -> int { ... }`");
                ret = "void";
            }
        }
    } else {
        body_type = check_expr(body, infer_ret ? "" : ret);
        if (infer_ret) {
            if (body_type.empty() || body_type == "auto") {
                error("XP2060", expr->span,
                      "cannot infer this closure's return type",
                      1, "annotate it: `|x: int| -> int ...`");
                ret = "void";
            } else {
                ret = body_type;
            }
        } else {
            check_assignable(ret, body_type, span_with_extent(body), "closure return value");
        }
    }

    if (infer_from_body && ret == "void" && expected_ret != "void") {
        // A void body binds nothing: without this, `T = void`
        // leaked into the backends as a raw C++ error.
        error("XP2065", span_with_extent(body),
              "mismatched types in closure return value: expected `" +
                  expected_ret + "`, found `void`",
              1, "the closure must return a value of type `" + expected_ret + "`");
    } else if (infer_from_body) {
        check_shape(expected_ret, ret, span_with_extent(body), "closure return value");
    }

    restore_moved(lambda_entry);
    if (infer_ret) inferring_lambda_ret_--;
    // Deferred `?` verdicts now that the return type is known.
    if (deferred_propagate_.size() > deferred_before) {
        std::vector<ASTNodePtr> deferred(deferred_propagate_.begin() + deferred_before,
                                         deferred_propagate_.end());
        deferred_propagate_.resize(deferred_before);
        current_fn_ret_ = ret;
        for (auto& d : deferred) check_propagate(d);
    }

    // Capture analysis: free variables of the body that resolve to
    // variables of THIS boundary (or globals) become captures.
    std::vector<std::unordered_set<std::string>> scopes;
    scopes.emplace_back();
    for (auto& p : params) scopes.back().insert(p->value);
    std::vector<std::string> free_vars;
    std::unordered_set<std::string> seen;
    collect_free_vars(body, scopes, free_vars, seen);

    std::vector<std::pair<std::string, std::string>> captures;
    for (auto& name : free_vars) {
        auto* sym = symtab_.lookup(name);
        if (!sym || sym->kind != SymbolKind::Variable) continue; // pulse/type/global fn
        if (in_field_default_ && !sym->is_global_storage) {
            error("XP2062", expr->span,
                  "a forge field default closure cannot capture `" + name + "`",
                  (uint32_t)name.size(),
                  "field defaults are evaluated at spawn time; capture a global, "
                  "or assign the closure after spawning");
            continue;
        }
        if (!sym->is_global_storage && sym->decl_boundary != current_boundary()) {
            error("XP2062", expr->span,
                  "closure cannot capture `" + name +
                      "`: it is declared outside this pulse",
                  (uint32_t)name.size(),
                  "captures snapshot values from the same pulse; pass `" + name +
                      "` in as a parameter instead");
            continue;
        }
        if (sym->type.empty() || sym->type == "auto") {
            error("XP2060", expr->span,
                  "cannot capture `" + name + "`: its type is not known",
                  (uint32_t)name.size(),
                  "annotate `" + name + "` with a type so the closure can snapshot it");
            continue;
        }
        // Captures are snapshots: the captured value is owned by
        // the closure environment, so a `ref`/`mut_ref`/`own`
        // qualifier on the source binding must not leak into the
        // capture encoding (backends would store a reference to
        // the caller's storage instead of a copy).
        captures.push_back({name, fntype::strip_qualifiers(sym->type)});
    }

    symtab_.pop_scope();
    current_fn_name_ = saved_name;
    current_fn_ret_ = saved_ret;
    capsule_depth_ = saved_capsule_depth;
    lambda_depth_--;
    current_decl_name_ = saved_decl;

    expr->extra2 = ret;
    std::string fn_type = fntype::make_fn_type(param_types, ret);
    expr->attrs["fn_type"] = fn_type;
    expr->attrs["captures"] = fntype::encode_captures(captures);
    return fn_type;
}


} // namespace xphage::sema
