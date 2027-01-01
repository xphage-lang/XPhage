// xphage_sema — typecheck (split from semantic_analyzer.cpp, structural refactor 2026-12-22)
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


namespace {

// XP2079 scan: a control transfer that would escape a `finally`
// block. `return`, `?` and `yield` always escape; `break` /
// `continue` escape only when they are not inside a loop nested
// in the finally block itself. A nested pulse/lambda/absorb is
// a boundary (its transfers are its own), and a nested
// FinallyStmt is left to its own check so one bad transfer is
// reported once. Returns the offending node, or nullptr.
const ASTNode* finally_escaping_transfer(const ASTNodePtr& n, int loop_depth) {
    if (!n) return nullptr;
    switch (n->kind) {
        case NodeKind::ReturnStmt:
        case NodeKind::PropagateExpr:
        case NodeKind::YieldStmt:
            return n.get();
        case NodeKind::BreakStmt:
        case NodeKind::ContinueStmt:
            return loop_depth == 0 ? n.get() : nullptr;
        case NodeKind::PulseDecl:
        case NodeKind::AsyncPulseDecl:
        case NodeKind::LambdaExpr:
        case NodeKind::AbsorbStmt:
        case NodeKind::FinallyStmt:
            return nullptr;
        case NodeKind::WhileStmt:
        case NodeKind::ForStmt:
            loop_depth++;
            break;
        default:
            break;
    }
    for (auto& c : n->children)
        if (const ASTNode* bad = finally_escaping_transfer(c, loop_depth))
            return bad;
    return nullptr;
}

} // namespace

bool SemanticAnalyzer::check_assignable(const std::string& expected, const std::string& actual,
                                        const Span& span, const char* context,
                                        const std::vector<std::string>& abstract_names) {
    if (expected.empty() || actual.empty() || expected == "auto" || actual == "auto")
        return true;
    if (normalize_type(expected) == normalize_type(actual)) return true;
    if (mentions_any(expected, {"auto"}) || mentions_any(actual, {"auto"}))
        return true; // unresolved element type: monomorphizer/backends own it
    // Abstract (generic) types are the monomorphizer's business.
    std::vector<std::string> abstract = abstract_names;
    abstract.insert(abstract.end(), current_fn_tparams_.begin(), current_fn_tparams_.end());
    // Call-site inference variables: the generic call's unify step
    // binds (or conflict-checks) them once the argument's own type
    // is known, so a mention here is not yet a mismatch.
    abstract.insert(abstract.end(), inference_tparams_.begin(), inference_tparams_.end());
    for (auto& kv : fn_type_params_) abstract.push_back(kv.first);
    if (mentions_any(expected, abstract) || mentions_any(actual, abstract)) return true;
    // Closure-involved mismatches are always reported. Other
    // mismatches are reported only when the categories are plainly
    // incompatible (str vs int, Vec vs Map, forge vs scalar, ...):
    // numeric-family coercions belong to the numeric typer and must
    // not be second-guessed here. Without this, `f("hi")` through a
    // closure `pulse(int) -> int` leaked a raw C++ error.
    if (!fntype::contains_fn_type(expected) && !fntype::contains_fn_type(actual)) {
        // Raw pointers (FFI): any pointer converts implicitly to
        // *mut void / *const void, and *mut T to *const T (the C
        // rules). The reverse -- void* to a typed pointer, or
        // dropping const -- needs an explicit cast, so it stays an
        // error here rather than a silent reinterpretation.
        {
            std::string e = fntype::strip_qualifiers(expected);
            std::string a = fntype::strip_qualifiers(actual);
            auto is_ptr = [](const std::string& t) {
                return t.compare(0, 5, "*mut ") == 0 || t.compare(0, 7, "*const ") == 0;
            };
            if (is_ptr(e) && is_ptr(a)) {
                if (e == "*mut void" || e == "*const void") return true;
                if (e.compare(0, 7, "*const ") == 0 &&
                    a == "*mut " + e.substr(7)) return true;
            }
        }
        auto category = [](const std::string& t_in) {
            std::string t = fntype::strip_qualifiers(t_in);
            if (t == "str" || t == "string") return std::string("str");
            if (t == "bool") return std::string("bool");
            if (t == "int" || t == "float" || t == "char" || t == "i8" || t == "i16" ||
                t == "i32" || t == "i64" || t == "isize" || t == "u8" || t == "u16" ||
                t == "u32" || t == "u64" || t == "usize" || t == "f32" || t == "f64" ||
                t == "double" || t == "byte" || is_extended_numeric_type_name(t))
                return std::string("numeric");
            // Composite types compare by their full normalised form:
            // Vec<str> is not Vec<int> (that mismatch used to leak a
            // raw C++ conversion error from the transpiler).
            if (t.rfind("Vec<", 0) == 0 || t.rfind("Map<", 0) == 0 ||
                t.rfind("Set<", 0) == 0)
                return std::string("composite:") + normalize_type(t);
            if (!t.empty() && t.front() == '(')
                return std::string("tuple:") + normalize_type(t);
            if (t == "void") return std::string("void");
            return std::string("named:") + t;
        };
        std::string ce = category(expected), ca = category(actual);
        if (ce == ca) return true;
        // bool/numeric and char/numeric coercions exist in the language.
        if ((ce == "numeric" && ca == "bool") || (ce == "bool" && ca == "numeric"))
            return true;
        error("XP2065", span,
              std::string("mismatched types in ") + context + ": expected `" + expected +
                  "`, found `" + actual + "`",
              1,
              "check the value's type against the declared type `" + expected + "`");
        return false;
    }
    error("XP2065", span,
          std::string("mismatched types in ") + context + ": expected `" + expected +
              "`, found `" + actual + "`",
          1,
          "a closure's signature must match exactly — parameter types, "
          "parameter count, and return type");
    return false;
}

void SemanticAnalyzer::check_bound_names(const ASTNodePtr& tp) {
    if (!tp || tp->extra.empty()) return;
    size_t start = 0;
    const std::string& b = tp->extra;
    while (start <= b.size()) {
        size_t plus = b.find('+', start);
        std::string one = b.substr(start, plus == std::string::npos ? std::string::npos : plus - start);
        if (!one.empty() && one != "Numeric" && !nexus_nodes_.count(one)) {
            error("XP2016", tp->span,
                  "unknown nexus `" + one + "` in the bound of type parameter `" + tp->value + "`",
                  (uint32_t)one.size(),
                  "declare it with `nexus " + one + " { ... }` or fix the name");
        }
        if (plus == std::string::npos) break;
        start = plus + 1;
    }
}

// ── nexus: impl conformance ───────────────────────────────────────
void SemanticAnalyzer::check_impl_conformance(const ASTNodePtr& impl) {
    if (!impl || impl->value.empty()) return;          // inherent impl: nothing to conform to
    auto nit = nexus_nodes_.find(impl->value);
    if (nit == nexus_nodes_.end()) {
        error("XP2016", impl->span, "unknown nexus `" + impl->value + "`",
              (uint32_t)impl->value.size(),
              "declare it with `nexus " + impl->value + " { ... }`");
        return;
    }
    const ASTNode* nx = nit->second;
    const std::string& recv = impl->extra;

    // Coherence: exactly one impl per (nexus, type) pair, so
    // resolution is deterministic (the overlap half of trait
    // coherence; the orphan half is XP2023 below). The receiver
    // is realm-qualified the same way check_program qualifies the
    // self type, so same-named types in different realms stay
    // distinct. Receivers are patterns: a generic impl
    // (`impl<T> N for Box<T>`) overlaps a concrete one
    // (`impl N for Box<int>`) and an alpha-renamed generic
    // (`Box<U>`), because some type matches both and
    // resolution would have to choose. Bounds on the type
    // parameters are not consulted — overlap is rejected
    // conservatively, as coherence requires.
    {
        std::string qrecv = recv;
        if (!realm_stack_.empty() &&
            qrecv.find("::") == std::string::npos && !qrecv.empty()) {
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            qrecv = q + qrecv;
        }
        std::vector<std::string> impl_params;
        for (auto& c : impl->children)
            if (c && c->kind == NodeKind::TypeParamDecl)
                impl_params.push_back(c->value);
        size_t pos = 0;
        RecvPat pat = parse_recv_pat(qrecv, pos);
        if (pos != qrecv.size()) pat.ok = false;
        for (auto& seen : seen_nexus_impls_) {
            if (seen.nexus != impl->value) continue;
            bool overlap;
            if (pat.ok) {
                size_t spos = 0;
                RecvPat spat = parse_recv_pat(seen.qrecv, spos);
                if (spos != seen.qrecv.size()) spat.ok = false;
                overlap = spat.ok
                    ? recv_pats_overlap(pat, impl_params,
                                        spat, seen.params)
                    : seen.qrecv == qrecv;
            } else {
                overlap = seen.qrecv == qrecv;
            }
            if (overlap) {
                bool duplicate = seen.qrecv == qrecv;
                error("XP2022", impl->span,
                      std::string(duplicate ? "duplicate" : "overlapping") +
                          " `impl " + impl->value + " for " + recv +
                          "`: this type already implements this nexus" +
                          (duplicate ? "" :
                              " (an earlier impl for `" + seen.qrecv +
                              "` also applies to some of the same types)"),
                      (uint32_t)impl->value.size(),
                      "merge the methods into the first impl or delete one "
                      "of the two; each (nexus, type) pair has exactly one impl");
                return;
            }
        }
        seen_nexus_impls_.push_back(
            {impl->value, qrecv, impl_params});
    }

    // Orphan rule (XP2023): an impl may live only in a package
    // that owns the nexus or the receiver type (Rust RFC 1023's
    // rule, in XPhage's merged-tree form). Two foreign
    // boundaries are visible through span.file: the stdlib
    // (`library/<mod>/<mod>.xh`) and dependency packages
    // (nearest `xpm.toml` ancestor — see package_origin). A
    // foreign nexus implemented for a receiver this package
    // does not own — a primitive, a builtin (`Vec<T>`), a
    // stdlib or dependency type, a type parameter — is an
    // orphan, because the owning package could add that impl
    // itself and coherence would break downstream. A nexus or
    // forge/enum receiver from this package makes the impl
    // definable here; the owning package's own impls are
    // exempt. When an origin is unknown (no manifest found)
    // the dependency boundary is not enforced for that side,
    // so manifest-less programs keep the old behaviour.
    {
        std::string head = recv.substr(0, recv.find('<'));
        std::string qhead = head;
        if (!realm_stack_.empty() &&
            qhead.find("::") == std::string::npos && !qhead.empty()) {
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            qhead = q + qhead;
        }
        std::string bare = head;
        size_t cc = bare.rfind("::");
        if (cc != std::string::npos) bare = bare.substr(cc + 2);
        auto origin_of = [](const std::unordered_map<std::string,
                                std::string>& m,
                            const std::string& a,
                            const std::string& b) -> std::string {
            auto it = m.find(a);
            if (it != m.end()) return it->second;
            it = m.find(b);
            if (it != m.end()) return it->second;
            return "";
        };
        const std::string impl_origin =
            package_origin(impl->span.file);
        const std::string nexus_origin = origin_of(
            nexus_origins_, impl->value, impl->value);
        const bool type_known = type_origins_.count(qhead) ||
                                type_origins_.count(bare);
        const std::string type_origin =
            origin_of(type_origins_, qhead, bare);
        const bool stdlib_orphan =
            !is_stdlib_module_path(impl->span.file) &&
            stdlib_nexus_names_.count(impl->value) &&
            !local_nexus_names_.count(impl->value) &&
            !local_type_names_.count(qhead) &&
            !local_type_names_.count(bare);
        const bool dependency_orphan =
            !impl_origin.empty() && impl_origin != "stdlib" &&
            !nexus_origin.empty() &&
            nexus_origin != impl_origin &&
            type_origin != impl_origin &&
            (type_known ? !type_origin.empty() : true);
        if (stdlib_orphan || dependency_orphan) {
            error("XP2023", impl->span,
                  "orphan `impl " + impl->value + " for " + recv +
                      "`: neither the nexus nor the type is defined "
                      "in this package",
                  (uint32_t)impl->value.size(),
                  "define the impl where the nexus or the type is "
                  "defined, or wrap `" + recv + "` in your own forge "
                  "and implement `" + impl->value + "` for that");
            return;
        }
    }

    auto is_method = [](const ASTNodePtr& m) {
        return m && (m->kind == NodeKind::MethodDecl || m->kind == NodeKind::PulseDecl) &&
               !m->value.empty();
    };
    // A member written with `pulse` and without a `self` parameter has no
    // receiver: an associated function (`Type::f()` / `T::f()`), not a method.
    auto is_assoc = [](const ASTNode& m) {
        if (m.kind != NodeKind::PulseDecl) return false;
        for (auto& c : m.children)
            if (c && c->kind == NodeKind::FieldDecl && c->value == "self") return false;
        return true;
    };
    auto has_block = [](const ASTNode& m) {
        for (auto& c : m.children) if (c && c->kind == NodeKind::Block) return true;
        return false;
    };
    auto params_of = [](const ASTNode& m) {
        std::vector<const ASTNode*> ps;
        for (auto& c : m.children)
            if (c && c->kind == NodeKind::FieldDecl && c->value != "self") ps.push_back(c.get());
        return ps;
    };
    // Realm prefixes are not part of a type's identity for conformance:
    // `Self` expands to the realm-qualified receiver (`Zoo::Lion`) while a
    // nexus written elsewhere names the bare type.
    auto strip_realms = [](const std::string& t) {
        std::string out;
        size_t i = 0;
        while (i < t.size()) {
            size_t j = i;
            while (j < t.size() && (std::isalnum((unsigned char)t[j]) || t[j] == '_')) j++;
            if (j > i && j + 1 < t.size() && t[j] == ':' && t[j + 1] == ':') { i = j + 2; continue; }
            if (j == i) { out += t[i++]; continue; }
            out += t.substr(i, j - i);
            i = j;
        }
        return out;
    };
    auto norm_ret = [&](const std::string& r) {
        std::string t = strip_realms(replace_self_type(r, recv));
        return t.empty() ? std::string("void") : t;
    };

    std::unordered_map<std::string, const ASTNode*> provided;
    for (auto& m : impl->children) if (is_method(m)) provided[m->value] = m.get();

    std::unordered_set<std::string> declared;
    for (auto& req : nx->children) {
        if (!req || (req->kind != NodeKind::MethodDecl && req->kind != NodeKind::PulseDecl) ||
            req->value.empty()) continue;
        declared.insert(req->value);
        auto pit = provided.find(req->value);
        if (pit == provided.end()) {
            if (!has_block(*req)) {
                error("XP2015", impl->span,
                      "`impl " + impl->value + " for " + recv + "` is missing method `" +
                          req->value + "`",
                      (uint32_t)impl->value.size(),
                      "`" + impl->value + "` requires `" + req->value + "`; add it to this impl");
            }
            continue;
        }
        const ASTNode* got = pit->second;
        if (is_assoc(*req) != is_assoc(*got)) {
            error("XP2017", got->span,
                  "`" + req->value + "` is " +
                      std::string(is_assoc(*req) ? "an associated function (no `self`)" : "a method (takes `self`)") +
                      " in nexus `" + impl->value + "` but " +
                      std::string(is_assoc(*got) ? "an associated function" : "a method") + " in this impl",
                  (uint32_t)req->value.size(),
                  is_assoc(*req) ? "write it as `pulse " + req->value + "(...)` with no `self` parameter"
                                 : "drop the `pulse` keyword or add a `self` parameter");
            continue;
        }
        auto want_ps = params_of(*req);
        auto got_ps  = params_of(*got);
        if (want_ps.size() != got_ps.size()) {
            error("XP2017", got->span,
                  "method `" + req->value + "` takes " + std::to_string(got_ps.size()) +
                      " parameter(s) but nexus `" + impl->value + "` declares " +
                      std::to_string(want_ps.size()),
                  (uint32_t)req->value.size());
            continue;
        }
        for (size_t i = 0; i < want_ps.size(); i++) {
            std::string w = strip_realms(replace_self_type(want_ps[i]->extra, recv));
            const std::string g = strip_realms(got_ps[i]->extra);
            if (!w.empty() && !g.empty() && w != g) {
                error("XP2017", got_ps[i]->span,
                      "parameter `" + got_ps[i]->value + "` of `" + req->value + "` has type `" + g +
                          "` but nexus `" + impl->value + "` declares `" + w + "`",
                      (uint32_t)g.size());
            }
        }
        if (norm_ret(req->extra2) != norm_ret(got->extra2)) {
            error("XP2017", got->span,
                  "method `" + req->value + "` returns `" + norm_ret(got->extra2) +
                      "` but nexus `" + impl->value + "` declares `" + norm_ret(req->extra2) + "`",
                  (uint32_t)req->value.size());
        }
    }
    for (auto& m : impl->children) {
        if (is_method(m) && !declared.count(m->value)) {
            error("XP2018", m->span,
                  "method `" + m->value + "` is not a member of nexus `" + impl->value + "`",
                  (uint32_t)m->value.size(),
                  "move it to an inherent `impl " + recv + " { ... }` block");
        }
    }
}

void SemanticAnalyzer::check_block(const ASTNodePtr& block) {
    symtab_.push_scope();
    for (auto& stmt : block->children) check_stmt(stmt);
    symtab_.pop_scope();
}

void SemanticAnalyzer::check_stmt(const ASTNodePtr& stmt) {
    if (!stmt) return;

    switch (stmt->kind) {
        case NodeKind::AtomDecl:
        case NodeKind::ShadowDecl: {
            validate_type_string(stmt->extra, stmt->span, "variable", true);
            std::string init_type;
            if (!stmt->children.empty() && stmt->children[0]) {
                // The annotation is the lambda's expected type:
                // `atom f: pulse(int) -> int = |x| x * 2`.
                std::string saved_decl = current_decl_name_;
                current_decl_name_ = stmt->value;
                init_type = check_expr(stmt->children[0], stmt->extra);
                current_decl_name_ = saved_decl;
                if (!stmt->extra.empty())
                    check_assignable(stmt->extra, init_type, span_with_extent(stmt->children[0]),
                                     "initializer");
            }
            const bool closure_init =
                (!stmt->children.empty() && stmt->children[0] &&
                 stmt->children[0]->kind == NodeKind::LambdaExpr) ||
                fntype::contains_fn_type(init_type);
            if (!stmt->value.empty()) {
                if (symtab_.is_at_root_scope()) {
                    // Top-level atom/shadow — Pass 1 already registered
                    // this symbol. Refine its type from the initializer
                    // (a closure binding's signature must be known to
                    // later statements), and reject the one shape with
                    // no storage on any backend: a top-level closure
                    // next to an explicit `pulse main`, where top-level
                    // statements never run.
                    if (auto* sym = symtab_.lookup_local(stmt->value)) {
                        if (sym->type == "auto" && !init_type.empty() && init_type != "auto")
                            sym->type = init_type;
                        if (!stmt->children.empty() && stmt->children[0] &&
                            stmt->children[0]->kind == NodeKind::LambdaExpr)
                            sym->lambda_literal = stmt->children[0];
                        else if (!stmt->children.empty() &&
                                 stmt->children[0] &&
                                 stmt->children[0]->kind ==
                                     NodeKind::MemberExpr) {
                            // Closure-field extraction:
                            // `shadow f = h.score` (nested
                            // `o.inner.score`, or a returned
                            // receiver `h.me().score`) keeps
                            // the field closure's summary.
                            sym->lambda_literal =
                                closure_field_lambda_of(
                                    stmt->children[0]);
                        } else if (!stmt->children.empty() &&
                                 stmt->children[0] &&
                                 stmt->children[0]->kind ==
                                     NodeKind::CallExpr &&
                                 !stmt->children[0]
                                      ->children.empty()) {
                            sym->lambda_literal =
                                returned_lambda_of(
                                    stmt->children[0]);
                        }
                        if (!stmt->children.empty() && stmt->children[0])
                            note_field_lambda_literals(
                                *sym, stmt->children[0]);
                            note_elem_field_literals(
                                *sym, stmt->children[0]);
                    }
                    if (closure_init && has_explicit_main_ && realm_depth_ == 0) {
                        error("XP2061", stmt->span,
                              "top-level closure `" + stmt->value +
                                  "` cannot be used with an explicit `pulse main`",
                              (uint32_t)stmt->value.size(),
                              "top-level statements do not run when `pulse main` exists; "
                              "move the closure inside `main`, or make it a named pulse");
                    }
                    if (!stmt->children.empty() && stmt->children[0] &&
                        stmt->children[0]->kind == NodeKind::LambdaExpr) {
                        auto caps = fntype::parse_captures(
                            stmt->children[0]->attrs.count("captures")
                                ? stmt->children[0]->attrs.at("captures") : "");
                        for (auto& c : caps)
                            if (c.first == stmt->value)
                                error("XP2066", stmt->span,
                                      "closure `" + stmt->value + "` cannot capture itself",
                                      (uint32_t)stmt->value.size(),
                                      "captures snapshot values at creation, before `" +
                                          stmt->value + "` exists; use a named pulse for recursion");
                    }
                } else {
                    if (symtab_.lookup_local(stmt->value)) {
                        warning("XP2020", stmt->span,
                            "variable `" + stmt->value + "` shadows a previous declaration in the same scope",
                            (uint32_t)stmt->value.size());
                    }
                    Symbol sym;
                    sym.name = stmt->value;
                    sym.kind = SymbolKind::Variable;
                    if (!stmt->extra.empty()) {
                        sym.type = stmt->extra;
                    } else if (!init_type.empty() && init_type != "auto") {
                        sym.type = init_type;
                    } else if (!stmt->children.empty() && stmt->children[0] &&
                               stmt->children[0]->kind == NodeKind::SpawnExpr) {
                        sym.type = stmt->children[0]->value;
                    } else if (!stmt->children.empty() && stmt->children[0] &&
                               !literal_type_of(*stmt->children[0]).empty()) {
                        sym.type = literal_type_of(*stmt->children[0]);
                    } else {
                        sym.type = "auto";
                    }
                    sym.declared_at = stmt->span;
                    sym.is_mutable = (stmt->kind == NodeKind::ShadowDecl);
                    // Region summary source: a direct lambda
                    // literal, or a copy of a binding that has
                    // one (the copy shares the same body).
                    if (!stmt->children.empty() && stmt->children[0]) {
                        if (stmt->children[0]->kind ==
                            NodeKind::LambdaExpr)
                            sym.lambda_literal = stmt->children[0];
                        else if (stmt->children[0]->kind ==
                                 NodeKind::Identifier) {
                            if (auto* src = symtab_.lookup(
                                    stmt->children[0]->value))
                                sym.lambda_literal = src->lambda_literal;
                        } else if (stmt->children[0]->kind ==
                                       NodeKind::MemberExpr) {
                            // Closure-field extraction:
                            // `shadow f = h.score` (nested
                            // `o.inner.score`, or a returned
                            // receiver `h.me().score`) keeps
                            // the field closure's summary
                            // (cleared on reassignment like a
                            // direct literal).
                            sym.lambda_literal =
                                closure_field_lambda_of(
                                    stmt->children[0]);
                        } else if (stmt->children[0]->kind ==
                                       NodeKind::CallExpr &&
                                   !stmt->children[0]
                                        ->children.empty()) {
                            // Closure return summary: the
                            // binding holds the maker's
                            // returned lambda, summary included
                            // (cleared on reassignment like a
                            // direct literal).
                            sym.lambda_literal =
                                returned_lambda_of(
                                    stmt->children[0]);
                        }
                        note_field_lambda_literals(
                            sym, stmt->children[0]);
                        note_elem_field_literals(
                            sym, stmt->children[0]);
                    }
                    // XP3005 provenance: a binding initialised from
                    // a ref to a local (directly or forwarded
                    // through a call) borrows that local.
                    if (!stmt->children.empty() && stmt->children[0] &&
                        (qualifier_of(sym.type) == "ref" ||
                         qualifier_of(sym.type) == "mut_ref" ||
                         stmt->children[0]->kind == NodeKind::CallExpr)) {
                        sym.ref_origin = ref_origin_of(stmt->children[0]);
                        sym.borrowed_origin =
                            borrowed_origin_of(stmt->children[0]);
                        sym.origin_place = place_path_of(stmt->children[0]);
                        if (sym.origin_place.empty() &&
                            !sym.borrowed_origin.empty())
                            sym.origin_place = sym.borrowed_origin;
                        if (sym.origin_place.empty() &&
                            !sym.ref_origin.empty() &&
                            sym.ref_origin != "<temporary>")
                            sym.origin_place = sym.ref_origin;
                    }
                    // Qualifier lattice at a binding: a `mut_ref`
                    // binding cannot be initialised from a `ref`
                    // (XP3003); an `own` binding is an own sink —
                    // borrowed storage is XP3006 and an owned
                    // source is moved (XP3001 on later use, XP3004
                    // for a loop-external source inside a loop).
                    if (!stmt->children.empty() && stmt->children[0] &&
                        !stmt->extra.empty()) {
                        // Only an explicit annotation is a sink: a
                        // plain binding inferred as `own T` from an
                        // own field/parameter is a value copy
                        // (`shadow copy = h.items`), not a move.
                        if (qualifier_of(stmt->extra) == "mut_ref")
                            check_qualifier_flow(stmt->extra,
                                                 stmt->children[0],
                                                 "binding");
                        apply_own_sink(stmt->extra, stmt->children[0],
                                       "binding");
                    }
                    declare_sym(sym);
                }
            }
            break;
        }

        case NodeKind::TupleDestructure: {
            // atom (lo, hi) = min_max(numbers) — children[0..n-2] are
            // the bound Identifier names, children[n-1] is the
            // initializer. Registers each bound name as a real
            // symbol (type "auto" — this pass doesn't attempt to
            // infer each tuple element's individual concrete type,
            // matching this pass's general "auto when not confidently
            // knowable" convention elsewhere) so a later reference to
            // e.g. `lo` resolves instead of failing with "cannot find
            // value `lo`" the way it would with no declaration at
            // all — TupleDestructure isn't handled by the generic
            // default: case (which only recurses into children, never
            // declares anything), so without this case here, every
            // name a tuple destructure binds would be entirely
            // unresolvable afterward.
            if (stmt->children.empty()) break;
            size_t init_idx = stmt->children.size() - 1;
            std::string init_type = check_expr(stmt->children[init_idx]);
            auto elems = tuple_elem_types(init_type);
            for (size_t i = 0; i < init_idx; i++) {
                if (!stmt->children[i] || stmt->children[i]->value.empty()) continue;
                Symbol sym;
                sym.name = stmt->children[i]->value;
                sym.kind = SymbolKind::Variable;
                sym.type = i < elems.size() ? elems[i] : "auto";
                sym.declared_at = stmt->span;
                sym.is_mutable = (stmt->value == "shadow");
                if (symtab_.is_at_root_scope()) {
                    if (auto* existing = symtab_.lookup_local(sym.name))
                        if (existing->type == "auto") existing->type = sym.type;
                } else {
                    declare_sym(sym);
                }
            }
            break;
        }

        case NodeKind::Block:
            check_block(stmt);
            break;

        case NodeKind::IfStmt:
        case NodeKind::ElifStmt: {
            if (!stmt->children.empty()) check_expr(stmt->children[0]);
            // Branch-aware moved state: the then-branch and each
            // elif/else alternative start from the same entry
            // state; afterwards a value is moved if any reachable
            // path moved it. Without an else, the not-taken path
            // (entry state) joins too. A branch that always
            // returns never reaches the join point, so its moves
            // do not poison the code after the branch.
            MovedState entry = snapshot_moved();
            std::vector<MovedState> ends;
            bool has_else = false;
            for (size_t i = 1; i < stmt->children.size(); i++) {
                if (!stmt->children[i]) continue;
                if (stmt->children[i]->kind == NodeKind::ElseStmt)
                    has_else = true;
                restore_moved(entry);
                cond_depth_++;
                if (stmt->children[i]->kind == NodeKind::Block)
                    check_block(stmt->children[i]);
                else
                    check_stmt(stmt->children[i]);
                cond_depth_--;
                if (!stmt_always_returns(stmt->children[i]))
                    ends.push_back(snapshot_moved());
            }
            if (!has_else) ends.push_back(entry);
            join_moved(entry, ends);
            break;
        }

        // `else { ... }`: its only child is the body block. It had no case of its
        // own, so it fell into the default handler, which walks children as
        // EXPRESSIONS: a declaration inside an else block was never registered
        // (`shadow n = 0` then `n += 1` on the next line failed with "cannot find
        // value `n`"), and an undefined name used there was never reported.
        case NodeKind::ElseStmt: {
            for (auto& c : stmt->children) {
                if (!c) continue;
                if (c->kind == NodeKind::Block) check_block(c);
                else                            check_stmt(c);
            }
            break;
        }

        case NodeKind::WhileStmt: {
            // The condition is re-evaluated every iteration, so a
            // move in the condition is a loop move (XP3004) just
            // like a move in the body: check it at loop depth.
            MovedState entry = snapshot_moved();
            loop_depth_++;
            cond_depth_++;
            if (!stmt->children.empty()) check_expr(stmt->children[0]);
            // The body may run zero or more times: join the entry
            // state with the body-end state (XP3004 separately
            // guards moving a loop-external value inside). A body
            // that always returns contributes no fall-through path.
            bool body_returns = stmt->children.size() > 1 &&
                stmt_always_returns(stmt->children[1]);
            for (size_t i = 1; i < stmt->children.size(); i++) check_stmt(stmt->children[i]);
            cond_depth_--;
            loop_depth_--;
            if (body_returns) join_moved(entry, {entry});
            else join_moved(entry, {entry, snapshot_moved()});
            break;
        }

        case NodeKind::ForStmt: {
            // for i in range { ... } — the loop variable is scoped to
            // the loop body only. The iterable is checked FIRST, in
            // the outer scope, so `for f in fs` sees the outer `fs`
            // even when the loop variable shadows a name it uses.
            std::string iter_type;
            if (!stmt->children.empty() && stmt->children[0])
                iter_type = check_expr(stmt->children[0]);
            std::string var_type = "auto";
            std::string iter_base;
            {
                auto args = split_type_args(fntype::strip_qualifiers(iter_type), iter_base);
                if (iter_base == "Vec" && args.size() == 1) var_type = args[0];
                else if (!stmt->children.empty() && stmt->children[0] &&
                         stmt->children[0]->kind == NodeKind::RangeExpr) var_type = "int";
            }
            // XP2078: `for` iterates a Vec or a range only. A Map,
            // Set, str or scalar iterable used to reach a backend
            // and fail there (or silently iterate nothing); name
            // it here with the snapshot spelling that works.
            if (!stmt->children.empty() && stmt->children[0] &&
                stmt->children[0]->kind != NodeKind::RangeExpr &&
                !iter_type.empty() && iter_type != "auto" &&
                iter_base != "Vec") {
                std::string bare = bare_type_name(iter_base);
                bool abstract = false;
                for (auto& tp : current_fn_tparams_)
                    if (bare == tp) abstract = true;
                if (!abstract &&
                    (bare == "Map" || bare == "Set" || bare == "str" ||
                     bare == "string" || bare == "bool" || bare == "char" ||
                     is_numeric_type_name(bare) || bare == "i64" ||
                     bare == "f64")) {
                    std::string help =
                        bare == "Map"
                            ? "iterate a snapshot of the keys or values: "
                              "`for k in m.keys() { ... }` or "
                              "`for v in m.values() { ... }`"
                        : bare == "Set"
                            ? "iterate a snapshot vector: "
                              "`for x in s.to_vec() { ... }`"
                        : (bare == "str" || bare == "string")
                            ? "iterate byte/char positions instead: "
                              "`for i in 0..s.len() { ... s.char_at(i) ... }`"
                            : "iterate a range instead: "
                              "`for i in 0..n { ... }`";
                    error("XP2078", stmt->children[0]->span,
                          "cannot iterate a value of type `" + iter_type +
                              "`: `for` iterates a Vec or a range (`0..n`)",
                          (uint32_t)iter_type.size(), help);
                }
            }
            // Iteration frame (XP3008): mutating/moving the
            // container root in the body invalidates iteration.
            // Direct place (`for x in xs`), a field place
            // (`for x in h.items`), or a Map keys()/values()
            // snapshot naming its root (`for k in m.keys()`).
            std::string iter_place;
            if (!stmt->children.empty() && stmt->children[0]) {
                auto& iter = stmt->children[0];
                iter_place = place_path_of(iter);
                if (iter_place.empty() &&
                    iter->kind == NodeKind::CallExpr &&
                    !iter->children.empty() && iter->children[0] &&
                    iter->children[0]->kind == NodeKind::MemberExpr &&
                    (iter->children[0]->value == "keys" ||
                     iter->children[0]->value == "values") &&
                    !iter->children[0]->children.empty())
                    iter_place = place_path_of(iter->children[0]->children[0]);
            }
            MovedState entry = snapshot_moved();
            symtab_.push_scope();
            if (!stmt->value.empty()) {
                Symbol sym;
                sym.name = stmt->value;
                sym.kind = SymbolKind::Variable;
                sym.type = var_type;
                sym.declared_at = stmt->span;
                sym.is_used = true;
                // The element binding borrows from the iterable:
                // moving it into `own` is XP3006 (borrowed), not
                // a loop move, and moving the iterable root
                // invalidates it (XP3008).
                if (!stmt->children.empty() && stmt->children[0] &&
                    stmt->children[0]->kind != NodeKind::RangeExpr) {
                    std::string root = root_name_of(stmt->children[0]);
                    if (!root.empty()) {
                        sym.borrowed_origin = root;
                        sym.origin_place = iter_place;
                    }
                }
                declare_sym(sym);
            }
            loop_depth_++;
            cond_depth_++;
            if (!iter_place.empty())
                iter_stack_.push_back({lys_place_root(iter_place), iter_place});
            bool body_returns = stmt->children.size() > 1 &&
                stmt_always_returns(stmt->children[1]);
            for (size_t i = 1; i < stmt->children.size(); i++) {
                auto& c = stmt->children[i];
                if (c && c->kind == NodeKind::Block) check_block(c);
                else if (c) check_stmt(c);
            }
            if (!iter_place.empty()) iter_stack_.pop_back();
            cond_depth_--;
            loop_depth_--;
            MovedState end = snapshot_moved();
            symtab_.pop_scope();
            if (body_returns) join_moved(entry, {entry});
            else join_moved(entry, {entry, end});
            break;
        }

        case NodeKind::ReturnStmt: {
            std::string ret_type = "void";
            if (!stmt->children.empty() && stmt->children[0]) {
                ret_type = check_expr(stmt->children[0], current_fn_ret_);
                // XP3009: an aggregate returned from inside a
                // capsule would point into the arena after bulk
                // release. Scalar returns cross freely; a ref
                // return rooted at a parameter/global is fine
                // (XP3005 already rejects a ref to a local).
                if (capsule_depth_ > 0 && !lys_is_scalar(ret_type) &&
                    ret_type != "auto" && !ret_type.empty() &&
                    qualifier_of(current_fn_ret_) != "ref" &&
                    qualifier_of(current_fn_ret_) != "mut_ref")
                    capsule_escape_error(stmt->children[0]->span,
                        "returning an aggregate value from inside a "
                        "capsule");
                if (capsule_depth_ == 0 && !lys_is_scalar(ret_type))
                    note_alloc_escape(stmt->children[0], "caller-escape");
                if (!current_fn_ret_.empty())
                    check_assignable(current_fn_ret_, ret_type, span_with_extent(stmt->children[0]),
                                     "return value");
                // XP3005: returning a `ref`/`mut_ref` to storage
                // that dies with this pulse — a local, a by-value
                // parameter copy, a spawn temporary, or any of
                // those forwarded through a call returning a ref
                // (`return ident(xs)`) or through a binding
                // (`shadow r = ident(xs); return r`). A ref rooted
                // at a ref/mut_ref parameter, `self`, or a global
                // is fine — that storage is caller-/process-owned.
                if (qualifier_of(current_fn_ret_) == "own") {
                    if (std::string origin =
                            borrowed_origin_of(stmt->children[0]);
                        !origin.empty())
                        error("XP3006", stmt->children[0]->span,
                              "cannot return borrowed value `" + origin +
                                  "` as `own`: this pulse only borrows "
                                  "it, so it cannot give ownership away",
                              (uint32_t)origin.size(),
                              "return a copy (bind `shadow copy = " +
                                  origin + "` and return that), or "
                                  "declare the return as `ref " +
                                  fntype::strip_qualifiers(current_fn_ret_) +
                                  "`");
                    else
                        check_qualifier_flow(current_fn_ret_,
                                             stmt->children[0], "return");
                }
                if (qualifier_of(current_fn_ret_) == "mut_ref")
                    check_qualifier_flow(current_fn_ret_,
                                         stmt->children[0], "return");
                bool ref_ret = qualifier_of(current_fn_ret_) == "ref" ||
                               qualifier_of(current_fn_ret_) == "mut_ref";
                if (ref_ret) {
                    auto& e = stmt->children[0];
                    std::string origin = ref_origin_of(e);
                    if (!origin.empty()) {
                        std::string inner =
                            fntype::strip_qualifiers(current_fn_ret_);
                        std::string qual = current_fn_ret_.substr(
                            0, current_fn_ret_.size() - inner.size() - 1);
                        if (origin == "<temporary>")
                            error("XP3005", e->span,
                                  "cannot return a `" + qual +
                                      "` to a temporary value: it is "
                                      "destroyed when this pulse returns",
                                  5,
                                  "return the value itself (`-> " + inner +
                                      "`) so the caller owns it");
                        else
                            error("XP3005", e->span,
                                  "cannot return a `" + qual + "` to `" +
                                      origin +
                                      "`: it is destroyed when this pulse "
                                      "returns, so the borrow would dangle",
                                  (uint32_t)origin.size(),
                                  "return the value itself (`-> " + inner +
                                      "`) so the caller owns a copy, or take "
                                      "the value as a `ref " + inner +
                                      "` parameter and return a ref to that");
                    }
                }
            }
            if (!return_types_stack_.empty())
                return_types_stack_.back().push_back(ret_type);
            break;
        }

        case NodeKind::BeamStmt: {
            if (!stmt->children.empty() && stmt->children[0]) {
                std::string t = fntype::strip_qualifiers(
                    check_expr(stmt->children[0]));
                if (fntype::is_fn_type(t))
                    error("XP2067", stmt->span,
                          "a closure cannot be beamed: it has no printable value",
                          4, "call it and beam the result, e.g. `beam f(21)`");
                else if (!t.empty() && t != "auto" && t != "str" && t != "bool" &&
                         t != "char" && !is_numeric_type_name(t) &&
                         t[0] != '*')
                    // Aggregates (Vec/Map/Set/forge/enum/tuple) have
                    // no beam rendering on any backend; without this
                    // check the transpiler leaked a raw C++ compiler
                    // error and native reported unsupported.
                    error("XP2073", stmt->span,
                          "a value of type `" + t + "` cannot be beamed: "
                          "only numbers, bool, char and str print directly",
                          4, "beam a field or element, e.g. `beam v.len()` "
                             "or `beam p.x`, or build a str with an f-string");
            }
            break;
        }

        case NodeKind::YieldStmt: {
            for (auto& c : stmt->children) {
                std::string t = check_expr(c);
                if (capsule_depth_ > 0 && !lys_is_scalar(t) &&
                    t != "auto" && !t.empty())
                    capsule_escape_error(c->span,
                        "yielding an aggregate value out of a capsule");
            }
            break;
        }

        case NodeKind::BypassStmt: {
            for (auto& c : stmt->children) check_expr(c);
            break;
        }

        case NodeKind::AbsorbStmt: {
            if (capsule_depth_ > 0)
                capsule_escape_error(stmt->span,
                    "registering an `absorb` handler inside a capsule "
                    "(the handler outlives the capsule)");
            // An absorb handler is a separate function on every
            // backend: a capture boundary, like a pulse body. A
            // closure inside it may capture handler locals and
            // globals, never an enclosing pulse's locals.
            boundary_stack_.push_back(next_boundary_++);
            return_types_stack_.emplace_back();
            const std::string saved_name = current_fn_name_;
            const std::string saved_ret = current_fn_ret_;
            current_fn_name_ = "<absorb handler>";
            current_fn_ret_.clear();
            int saved_capsule_depth = capsule_depth_;
            capsule_depth_ = 0;
            MovedState absorb_entry = snapshot_moved();
            for (auto& c : stmt->children) {
                if (c && c->kind == NodeKind::Block) check_block(c);
                else if (c) check_expr(c);
            }
            restore_moved(absorb_entry);
            capsule_depth_ = saved_capsule_depth;
            current_fn_name_ = saved_name;
            current_fn_ret_ = saved_ret;
            return_types_stack_.pop_back();
            boundary_stack_.pop_back();
            break;
        }

        case NodeKind::EmitStmt: {
            for (auto& c : stmt->children) {
                if (c && c->kind == NodeKind::Block) check_block(c);
                else if (c) check_expr(c);
            }
            break;
        }

        case NodeKind::QuantumStmt: {
            if (capsule_depth_ > 0)
                capsule_escape_error(stmt->span,
                    "starting a `quantum` thread inside a capsule "
                    "(the thread outlives the capsule arena)");
            int saved_capsule_depth = capsule_depth_;
            capsule_depth_ = 0;
            for (auto& c : stmt->children) {
                if (c && c->kind == NodeKind::Block) check_block(c);
                else if (c) check_expr(c);
            }
            capsule_depth_ = saved_capsule_depth;
            break;
        }

        case NodeKind::VortexStmt: {
            // children[0] = try Block; then an optional catch Block
            // (value = error variable); then an optional
            // FinallyStmt wrapper. The finally block is checked in
            // the enclosing scope — names declared inside the try
            // or catch blocks are not visible in it, on any backend.
            if (!stmt->children.empty() && stmt->children[0] &&
                stmt->children[0]->kind == NodeKind::Block)
                check_block(stmt->children[0]);
            for (size_t i = 1; i < stmt->children.size(); i++) {
                auto& part = stmt->children[i];
                if (!part) continue;
                if (part->kind == NodeKind::FinallyStmt) {
                    if (!part->children.empty() && part->children[0])
                        check_block(part->children[0]);
                    // XP2079: a transfer escaping the finally block
                    // would silently override the exit already in
                    // flight (the return value, the break target),
                    // and the backends cannot even agree on that
                    // override — so it is rejected here, teaching
                    // the restructure instead.
                    if (const ASTNode* bad = part->children.empty()
                            ? nullptr
                            : finally_escaping_transfer(part->children[0], 0)) {
                        const char* what =
                            bad->kind == NodeKind::ReturnStmt ? "return" :
                            bad->kind == NodeKind::BreakStmt ? "break" :
                            bad->kind == NodeKind::ContinueStmt ? "continue" :
                            bad->kind == NodeKind::YieldStmt ? "yield" : "?";
                        error("XP2079", bad->span,
                              std::string("`") + what +
                                  "` cannot escape a `finally` block",
                              (uint32_t)std::string(what).size(),
                              "the finally block runs while another exit "
                              "(normal completion, return, break, continue) "
                              "is already in flight, so a transfer out of it "
                              "would silently replace that exit; record the "
                              "outcome in a variable inside the finally block "
                              "and act on it after the vortex statement");
                    }
                } else {
                    symtab_.push_scope();
                    if (!stmt->value.empty()) {
                        Symbol sym;
                        sym.name = stmt->value;
                        sym.kind = SymbolKind::Variable;
                        sym.type = "str";
                        sym.declared_at = stmt->span;
                        sym.is_used = true;
                        declare_sym(sym);
                    }
                    if (part->kind == NodeKind::Block) check_block(part);
                    else check_stmt(part);
                    symtab_.pop_scope();
                }
            }
            break;
        }

        case NodeKind::ScanStmt: {
            if (!stmt->value.empty()) {
                if (auto* sym = symtab_.lookup(stmt->value)) {
                    sym->is_used = true;
                    if (capsule_depth_ > 0 &&
                        sym->capsule_depth < capsule_depth_ &&
                        !lys_is_scalar(sym->type))
                        capsule_escape_error(stmt->span,
                            "scanning into `" + stmt->value +
                            "`, which is declared outside the capsule");
                    if (sym->kind == SymbolKind::Variable && !sym->is_mutable)
                        error("XP2030", stmt->span,
                              "cannot scan into `" + stmt->value +
                                  "`, as it is declared with `atom`",
                              (uint32_t)stmt->value.size(),
                              "consider using `shadow` instead of `atom` if this value needs to change");
                    if (sym->kind == SymbolKind::Variable && !sym->is_global_storage &&
                        sym->decl_boundary != current_boundary())
                        error("XP2062", stmt->span,
                              "`" + stmt->value + "` is not in scope inside this handler",
                              (uint32_t)stmt->value.size(),
                              "scan into a variable declared in the same pulse or handler");
                } else {
                    auto id = std::make_shared<ASTNode>(NodeKind::Identifier, stmt->value,
                                                        stmt->span.line);
                    id->span = stmt->span;
                    check_identifier(id);
                }
            }
            break;
        }

        case NodeKind::ExprStmt: {
            for (auto& c : stmt->children) check_expr(c);
            // A bare ExprStmt's "value" itself might directly be the
            // expression (depending on how the parser shaped it) —
            // check defensively.
            break;
        }

        case NodeKind::UnsafeBlock: {
            if (!stmt->children.empty() && stmt->children[0]) check_block(stmt->children[0]);
            break;
        }

        case NodeKind::CapsuleBlock: {
            // Lysogen Phase 2: lexical arena region. Bindings
            // declared inside carry this depth (declare_sym);
            // XP3009 rejects any aggregate flowing to shallower
            // storage while the depth is raised.
            capsule_depth_++;
            capsule_names_.push_back(stmt->value);
            if (!stmt->children.empty() && stmt->children[0])
                check_block(stmt->children[0]);
            capsule_names_.pop_back();
            capsule_depth_--;
            break;
        }

        case NodeKind::PulseDecl:
        case NodeKind::AsyncPulseDecl: {
            // Declarations live at the top level (or in a realm):
            // a pulse inside a pulse body used to reach the
            // backends, where it was a raw C++ error on the
            // transpiler/XIL and a silent miscompile risk elsewhere.
            // Teach the two supported shapes instead. The body is
            // still checked so one mistake stays one diagnostic.
            if (!current_fn_name_.empty()) {
                error("XP2070", stmt->span,
                      "pulse `" + stmt->value + "` cannot be declared inside "
                      "another pulse",
                      5, "move `" + stmt->value + "` to the top level, or bind a "
                         "closure instead: `atom " + stmt->value +
                         " = |x: int| ...`");
            }
            collect_one_declaration(stmt);
            check_pulse_body(stmt);
            break;
        }

        case NodeKind::ForgeDecl:
        case NodeKind::EnumDecl:
        case NodeKind::NexusDecl:
        case NodeKind::ImplDecl: {
            // Same rule for types: a forge inside a pulse compiled
            // on the transpiler but failed raw on XIL and hard on
            // LLVM; an enum inside a pulse failed with a misleading
            // "cannot find value" for its own name. One diagnostic,
            // every backend.
            if (!current_fn_name_.empty()) {
                const char* kw = stmt->kind == NodeKind::ForgeDecl ? "forge"
                               : stmt->kind == NodeKind::EnumDecl ? "enum"
                               : stmt->kind == NodeKind::NexusDecl ? "nexus" : "impl";
                error("XP2070", stmt->span,
                      std::string(kw) + " `" + stmt->value +
                          "` cannot be declared inside a pulse",
                      (uint32_t)std::string(kw).size(),
                      std::string("move the `") + kw +
                          "` declaration to the top level of the file (or the "
                          ".xh logic layer); declarations are shared by the "
                          "whole program, not scoped to one pulse");
            }
            break;
        }

        case NodeKind::ProbeStmt: {
            // probe subject { diverge Enum.Variant(a, b) -> body ... }
            //
            // children[0] is the subject expression; every other child
            // is a ProbeArm. A destructuring pattern
            // (`Enum.Variant(a, b)`) introduces the names a, b for the
            // duration of THAT ARM'S body only, so each arm gets its own
            // scope, exactly like a for-loop variable (see ForStmt). The
            // parser stores the names comma-joined in attrs["bindings"].
            //
            // Previously ProbeStmt fell through to the generic default
            // below, which walks expression children but never opens a
            // scope or declares anything: a payload binding was invisible
            // to the analyzer, so `diverge Option.Some(v) -> use(v)` was
            // rejected with "cannot find value `v`" (an f-string body
            // happened to mask this because it is not identifier-checked).
            // That made nested matching — Result<Option<T>, E>, the exact
            // shape a Result-based stdlib returns — impossible to write.
            std::string subject_type;
            if (!stmt->children.empty() && stmt->children[0]) {
                subject_type = check_expr(stmt->children[0]);
            }
            // Each arm starts from the entry moved state; join all
            // arm ends afterwards (plus entry when no wildcard arm
            // guarantees a match).
            MovedState probe_entry = snapshot_moved();
            std::vector<MovedState> probe_ends;
            bool has_wildcard = false;
            for (size_t i = 1; i < stmt->children.size(); i++) {
                auto& arm = stmt->children[i];
                if (!arm) continue;
                if (arm->value == "_") has_wildcard = true;
                restore_moved(probe_entry);
                symtab_.push_scope();
                auto bit = arm->attrs.find("bindings");
                if (bit != arm->attrs.end() && !bit->second.empty()) {
                    // Binding types from the variant's payload, with the
                    // subject's type arguments substituted — a binding
                    // whose payload is a closure is then callable.
                    std::vector<std::string> payload_types;
                    {
                        std::string base;
                        auto targs = split_type_args(
                            fntype::strip_qualifiers(subject_type), base);
                        auto eit = enum_decl_nodes_.find(bare_type_name(base));
                        size_t dot = arm->value.find('.');
                        std::string variant = dot == std::string::npos
                            ? "" : arm->value.substr(dot + 1);
                        if (eit != enum_decl_nodes_.end()) {
                            std::vector<std::string> tparams;
                            for (auto& c : eit->second->children)
                                if (c && c->kind == NodeKind::TypeParamDecl)
                                    tparams.push_back(c->value);
                            for (auto& v : eit->second->children) {
                                if (!v || v->kind != NodeKind::EnumVariant ||
                                    v->value != variant) continue;
                                for (auto& p : v->children)
                                    payload_types.push_back(p ? substitute_type_words(
                                        p->extra, tparams, targs) : "auto");
                            }
                        }
                    }
                    size_t start = 0, idx = 0;
                    const std::string& joined = bit->second;
                    while (start <= joined.size()) {
                        size_t comma = joined.find(',', start);
                        std::string name = joined.substr(
                            start, comma == std::string::npos ? std::string::npos : comma - start);
                        if (!name.empty()) {
                            Symbol sym;
                            sym.name = name;
                            sym.kind = SymbolKind::Variable;
                            sym.type = idx < payload_types.size() && !payload_types[idx].empty()
                                ? payload_types[idx] : "auto";
                            sym.declared_at = arm->span;
                            sym.is_used = true; // a pattern binding may legitimately go unused
                            // The payload binding borrows from the
                            // subject: moving it into `own` is
                            // XP3006, and moving the subject
                            // invalidates it (XP3008).
                            if (!stmt->children.empty() && stmt->children[0]) {
                                std::string root = root_name_of(stmt->children[0]);
                                if (!root.empty()) {
                                    sym.borrowed_origin = root;
                                    sym.origin_place =
                                        place_path_of(stmt->children[0]);
                                }
                            }
                            declare_sym(sym);
                        }
                        idx++;
                        if (comma == std::string::npos) break;
                        start = comma + 1;
                    }
                }
                bool arm_returns = false;
                cond_depth_++;
                for (auto& c : arm->children) {
                    if (c && c->kind == NodeKind::Block) check_block(c);
                    else if (c) check_expr(c);
                    if (stmt_always_returns(c)) arm_returns = true;
                }
                cond_depth_--;
                // A returning arm never reaches the join point.
                if (!arm_returns) probe_ends.push_back(snapshot_moved());
                symtab_.pop_scope();
            }
            if (!has_wildcard) probe_ends.push_back(probe_entry);
            join_moved(probe_entry, probe_ends);
            break;
        }

        default: {
            // Statement kinds not specifically handled above (quantum,
            // chronos, ether, vortex, matrix,
            // synapse, absorb, link, use, realm-nested decls, etc.)
            // still have their expression-typed children walked, so
            // a call/identifier deep inside one of these is still
            // checked — just without a kind-specific scoping rule.
            // This is a deliberate "check what we can identify,
            // don't block on what we don't have a specific rule for
            // yet" trade-off, consistent with the rest of the
            // compiler's incremental approach to language coverage.
            for (auto& c : stmt->children) {
                if (c) check_expr(c);
            }
            break;
        }
    }
}

std::string SemanticAnalyzer::check_expr(const ASTNodePtr& expr, const std::string& expected) {
    if (!expr) return "auto";

    switch (expr->kind) {
        case NodeKind::Identifier: {
            auto* sym = symtab_.lookup(expr->value);
            if (sym && sym->kind == SymbolKind::Function) {
                if (auto dit = declared_only_fns_.find(expr->value);
                    dit != declared_only_fns_.end()) {
                    error("XP2072", expr->span,
                          "`" + expr->value + "` is declared only: the `" +
                              dit->second + "` module has no implementation yet",
                          (uint32_t)expr->value.size(),
                          "remove the use, or implement the operation in your "
                          "own code / a package");
                    return "auto";
                }
                // A named pulse used as a VALUE: `atom f = double_it`.
                sym->is_used = true;
                if (!sym->fn_sig || expr->value == "panic") {
                    error("XP2069", expr->span,
                          "`" + expr->value + "` cannot be used as a closure value",
                          (uint32_t)expr->value.size(),
                          "wrap it in a closure: `|x: int| " + expr->value + "(x)`");
                    return "auto";
                }
                if (sym->fn_sig->is_extern) {
                    error("XP2069", expr->span,
                          "extern pulse `" + expr->value +
                              "` cannot be used as a closure value (it has a C ABI)",
                          (uint32_t)expr->value.size(),
                          "wrap it in a closure: `|x: int| " + expr->value + "(x)` "
                          "with the extern pulse's parameter types");
                    return "auto";
                }
                if (sym->fn_sig->is_async) {
                    error("XP2069", expr->span,
                          "async pulse `" + expr->value +
                              "` cannot be used as a closure value",
                          (uint32_t)expr->value.size(),
                          "wrap it in a closure that awaits it, or make it a plain pulse");
                    return "auto";
                }
                std::vector<std::string> params = sym->fn_sig->param_types;
                std::string ret = sym->fn_sig->return_type;
                if (!sym->fn_sig->type_params.empty()) {
                    error("XP2068", expr->span,
                          "generic pulse `" + expr->value +
                              "` cannot be used as a closure value yet",
                          (uint32_t)expr->value.size(),
                          "wrap it in a closure with concrete types, e.g. "
                          "`|x: int| " + expr->value + "(x)`");
                    return "auto";
                }
                std::string fn_type = fntype::make_fn_type(params, ret);
                expr->attrs["pulse_value"] = fn_type;
                expr->attrs["pulse_name"] = expr->value;
                return fn_type;
            }
            check_identifier(expr);
            if (sym) return sym->type;
            return "auto";
        }

        case NodeKind::PathExpr: {
            // Realm::Enum::Variant (fieldless construction outside
            // the realm): the head path names the enum.
            {
                size_t cc0 = expr->value.rfind("::");
                if (cc0 != std::string::npos) {
                    std::string enum_name = expr->value.substr(0, cc0);
                    std::string variant = expr->value.substr(cc0 + 2);
                    auto eit = enum_decl_nodes_.find(enum_name);
                    if (eit != enum_decl_nodes_.end()) {
                        bool found = false;
                        for (auto& v : eit->second->children)
                            if (v && v->kind == NodeKind::EnumVariant &&
                                v->value == variant)
                                found = true;
                        if (!found)
                            error("XP2019", expr->span,
                                  "enum `" + enum_name + "` has no variant `" +
                                      variant + "`",
                                  (uint32_t)variant.size());
                        return enum_name;
                    }
                }
            }
            // Realm::pulse or Type::assoc_fn used as a value.
            size_t cc = expr->value.rfind("::");
            std::string last = cc == std::string::npos ? expr->value
                                                       : expr->value.substr(cc + 2);
            std::string head = cc == std::string::npos ? ""
                : bare_type_name(expr->value.substr(0, cc));
            auto mit = method_sigs_.find(head + "::" + last);
            if (mit != method_sigs_.end() && mit->second.is_assoc &&
                !mit->second.type_params.empty()) {
                error("XP2068", expr->span,
                      "generic associated function `" + expr->value +
                          "` cannot be used as a closure value yet",
                      (uint32_t)expr->value.size(),
                      "wrap it in a closure with concrete types");
                return "auto";
            }
            if (mit != method_sigs_.end() && mit->second.is_assoc) {
                std::string fn_type = fntype::make_fn_type(
                    mit->second.sig.param_types, mit->second.sig.return_type);
                expr->attrs["pulse_value"] = fn_type;
                expr->attrs["pulse_name"] = expr->value;
                expr->attrs["pulse_kind"] = "assoc";
                return fn_type;
            }
            // Qualified name first: Geo::LIMIT and Physics::LIMIT
            // are different consts; the bare alias is first-declared
            // and must not answer for a qualified path.
            if (auto* sym = symtab_.lookup(expr->value)
                                ? symtab_.lookup(expr->value)
                                : symtab_.lookup(last)) {
                if (sym->kind == SymbolKind::Function && sym->fn_sig &&
                    !sym->fn_sig->is_extern && !sym->fn_sig->is_async &&
                    sym->fn_sig->type_params.empty()) {
                    sym->is_used = true;
                    std::string fn_type = fntype::make_fn_type(
                        sym->fn_sig->param_types, sym->fn_sig->return_type);
                    expr->attrs["pulse_value"] = fn_type;
                    expr->attrs["pulse_name"] = expr->value;
                    return fn_type;
                }
                sym->is_used = true;
                return sym->type;
            }
            return "auto";
        }

        case NodeKind::LambdaExpr:
            return check_lambda(expr, expected);

        case NodeKind::CallExpr:
            return check_call(expr, expected);

        case NodeKind::IntLit:
        case NodeKind::FloatLit: {
            auto sfx = expr->attrs.find("suffix");
            if (sfx != expr->attrs.end())
                return sfx->second == "i64" ? "int" : sfx->second == "f64" ? "float" : sfx->second;
            return expr->kind == NodeKind::IntLit ? "int" : "float";
        }
        case NodeKind::BoolLit:   return "bool";
        case NodeKind::CharLit:   return "char";
        case NodeKind::StringLit: return "str";
        case NodeKind::FStringLit: {
            check_fstring_propagate(expr);
            for (auto& c : expr->children) {
                std::string t = check_expr(c);
                if (fntype::is_fn_type(t))
                    error("XP2067", c->span,
                          "a closure cannot be interpolated into a string",
                          1, "call it and interpolate the result");
            }
            return "str";
        }
        case NodeKind::NullLit:   return "auto";

        case NodeKind::BinaryOp:
            return check_binary_op(expr);

        case NodeKind::AssignExpr:
            return check_assign(expr);

        case NodeKind::SpawnExpr: {
            // Field values get their declared field types as expected
            // types, so `spawn Handler { run: |x| x + 1 }` infers the
            // lambda's signature from the field.
            // The spawned type itself is validated too: an
            // unannotated `spawn Map<float, int> {}` must meet
            // XP2074 here, not a raw backend error.
            if (!expr->value.empty())
                validate_type_string(expr->value, expr->span, "spawn");
            std::string base;
            auto targs = split_type_args(expr->value, base);
            std::string bare = bare_type_name(base);
            auto fit = forge_fields_.find(base);
            if (fit == forge_fields_.end()) fit = forge_fields_.find(bare);
            std::vector<std::string> tparams;
            auto tpit = forge_tparams_.find(bare);
            if (tpit != forge_tparams_.end()) tparams = tpit->second;
            for (auto& c : expr->children) {
                if (!c) continue;
                std::string want;
                auto fa = c->attrs.find("field");
                if (fa != c->attrs.end() && fit != forge_fields_.end()) {
                    auto it = fit->second.find(fa->second);
                    if (it != fit->second.end())
                        want = substitute_type_words(it->second, tparams, targs);
                }
                std::string got = check_expr(c, want);
                if (!want.empty()) {
                    check_assignable(want, got, span_with_extent(c), "field initializer");
                    // An `own` field is an own sink: borrowed
                    // storage is XP3006, an owned source moves.
                    apply_own_sink(want, c, "field");
                }
            }
            return expr->value.empty() ? "auto" : expr->value;
        }

        case NodeKind::IndexExpr: {
            std::string rt;
            if (!expr->children.empty() && expr->children[0]) {
                // The root identifier is a place root, not a
                // whole-value use (partial-move rules); the place
                // itself is checked for a prior move.
                bool root_id = expr->children[0]->kind == NodeKind::Identifier;
                if (root_id) place_root_depth_++;
                rt = check_expr(expr->children[0]);
                if (root_id) {
                    place_root_depth_--;
                    note_place_use(expr);
                }
            }
            if (expr->children.size() >= 2 && expr->children[1]) {
                int saved_depth = place_root_depth_;
                place_root_depth_ = 0;
                check_expr(expr->children[1]);
                place_root_depth_ = saved_depth;
            }
            std::string base;
            auto args = split_type_args(fntype::strip_qualifiers(rt), base);
            if (base == "Vec" && args.size() == 1) return args[0];
            if (base == "f32x4") return "f32";
            if (base == "f64x2") return "float";
            if (base == "i32x4") return "i32";
            if (base == "i64x2") return "int";
            if (!rt.empty() && rt != "auto")
                error("XP2059", expr->span,
                      "[] indexing is only supported on Vec and SIMD lane "
                      "vectors (use .get(i) / .lane(i)); "
                      "for str use byte_at/char_at/slice — receiver has type '" + rt + "'");
            return "auto";
        }

        case NodeKind::MemberExpr: {
            if (expr->children.empty() || !expr->children[0]) return "auto";
            auto& obj = expr->children[0];
            // EnumName.Variant (fieldless construction), including a
            // realm-qualified enum: Geo::Shape.Flat.
            if (obj->kind == NodeKind::Identifier ||
                obj->kind == NodeKind::PathExpr) {
                auto eit = enum_decl_nodes_.find(obj->value);
                auto* osym = symtab_.lookup(obj->value);
                if (eit != enum_decl_nodes_.end() &&
                    (!osym || osym->kind == SymbolKind::Enum)) {
                    if (osym) osym->is_used = true;
                    bool found = false;
                    for (auto& v : eit->second->children)
                        if (v && v->kind == NodeKind::EnumVariant && v->value == expr->value)
                            found = true;
                    if (!found)
                        error("XP2019", expr->span,
                              "enum `" + obj->value + "` has no variant `" + expr->value + "`",
                              (uint32_t)expr->value.size());
                    std::string ebase;
                    split_type_args(fntype::strip_qualifiers(expected), ebase);
                    if (bare_type_name(ebase) == obj->value) return expected;
                    return obj->value;
                }
            }
            std::string obj_type;
            {
                bool root_id = obj->kind == NodeKind::Identifier;
                if (root_id) place_root_depth_++;
                obj_type = check_expr(obj);
                if (root_id) {
                    place_root_depth_--;
                    note_place_use(expr);
                }
            }
            if (fntype::is_fn_type(obj_type)) {
                error("XP2067", expr->span,
                      "a closure has no fields or methods",
                      (uint32_t)expr->value.size(),
                      "call the closure itself, e.g. `f(...)`");
                return "auto";
            }
            // Tuple positional access: point.0
            bool is_index = !expr->value.empty() &&
                std::all_of(expr->value.begin(), expr->value.end(),
                            [](unsigned char c) { return std::isdigit(c); });
            if (is_index) {
                auto elems = tuple_elem_types(obj_type);
                size_t idx = (size_t)std::stoul(expr->value);
                if (idx < elems.size()) return elems[idx];
                // XP2075: previously fell through as "auto" and
                // leaked a raw C++ tuple_element error (or a
                // backend exception) for `t.5` on a 2-tuple.
                if (!elems.empty())
                    error("XP2075", expr->span,
                          "tuple index ." + expr->value +
                              " is out of range: `" + obj_type +
                              "` has " + std::to_string(elems.size()) +
                              " element(s)",
                          (uint32_t)expr->value.size() + 1,
                          "valid indices are .0 to ." +
                              std::to_string(elems.size() - 1));
                else if (!obj_type.empty() && obj_type != "auto")
                    error("XP2075", expr->span,
                          "numeric member ." + expr->value +
                              " on a value of type `" + obj_type +
                              "`, which is not a tuple",
                          (uint32_t)expr->value.size() + 1,
                          "tuple elements are read as t.0, t.1, ...; "
                          "forge fields by name, Vec elements with .get(i)");
                return "auto";
            }
            std::string base;
            auto targs = split_type_args(fntype::strip_qualifiers(obj_type), base);
            std::string bare = bare_type_name(base);
            auto fit = forge_fields_.find(base);
            if (fit == forge_fields_.end()) fit = forge_fields_.find(bare);
            if (fit != forge_fields_.end()) {
                auto it = fit->second.find(expr->value);
                if (it != fit->second.end()) {
                    std::vector<std::string> tparams;
                    auto tpit = forge_tparams_.find(bare);
                    if (tpit != forge_tparams_.end()) tparams = tpit->second;
                    return substitute_type_words(it->second, tparams, targs);
                }
                // Known forge, unknown field: XP2019 here rather than
                // a raw C++ member error / LLVM exception downstream.
                std::string avail;
                for (auto& kv : fit->second) {
                    if (!avail.empty()) avail += ", ";
                    avail += kv.first;
                }
                error("XP2019", expr->span,
                      "no field `" + expr->value + "` on type `" + bare + "`",
                      (uint32_t)expr->value.size(),
                      avail.empty() ? std::string("`" + bare + "` declares no fields")
                                    : "available fields: " + avail);
            }
            return "auto";
        }

        case NodeKind::TupleExpr: {
            std::vector<std::string> elems;
            auto want_elems = tuple_elem_types(expected);
            bool all_known = true;
            for (size_t i = 0; i < expr->children.size(); i++) {
                std::string want = i < want_elems.size() ? want_elems[i] : "";
                std::string t = check_expr(expr->children[i], want);
                if (!want.empty())
                    apply_own_sink(want, expr->children[i], "tuple element");
                if (t.empty() || t == "auto") all_known = false;
                elems.push_back(t);
            }
            if (!all_known) return "auto";
            std::string out = "(";
            for (size_t i = 0; i < elems.size(); i++) {
                if (i) out += ", ";
                out += elems[i];
            }
            return out + ")";
        }

        case NodeKind::UnaryOp: {
            if (expr->children.empty()) return "auto";
            std::string t = check_expr(expr->children[0]);
            if (expr->value == "!" || expr->value == "not") return "bool";
            if (expr->value == "&") {
                // Address-of a plain local variable: the FFI
                // out-parameter shape (`sqlite3_open(name, &db)`).
                // Anything else (a temporary, a field, an index)
                // has no stable address in the value-semantics
                // model, so it is a hard error, not a guess.
                if (expr->children[0]->kind != NodeKind::Identifier)
                    error("XP2064", expr->span,
                          "address-of needs a plain variable",
                          1, "bind the value to a `shadow` variable first, "
                             "then take its address: &db");
                std::string base = fntype::strip_qualifiers(t);
                if (base.empty() || base == "auto") return "auto";
                return "*mut " + base;
            }
            if (expr->value == "*") {
                std::string base = fntype::strip_qualifiers(t);
                if (base.compare(0, 5, "*mut ") == 0) return base.substr(5);
                if (base.compare(0, 7, "*const ") == 0) return base.substr(7);
                if (base != "auto" && !base.empty())
                    error("XP2064", expr->span,
                          "cannot dereference a value of type `" + t + "`",
                          1, "only a raw pointer (*mut T / *const T) can be "
                             "dereferenced");
                return "auto";
            }
            return t;
        }

        case NodeKind::CastExpr: {
            if (!expr->extra.empty())
                validate_type_string(expr->extra, expr->span, "cast");
            std::string from = expr->children.empty() ? "auto" : check_expr(expr->children[0]);
            if (fntype::contains_fn_type(expr->extra) || fntype::contains_fn_type(from))
                error("XP2064", expr->span,
                      "a closure cannot be cast",
                      4, "closures convert only by being called; wrap it in another "
                         "closure with the signature you want");
            // Raw-pointer casts: pointer<->integer and
            // pointer<->pointer are the FFI reinterpretations and
            // are allowed explicitly. Pointer<->float/str/bool has
            // no meaning on any backend -- reject it here instead
            // of leaking a backend error or a miscompile.
            {
                auto is_ptr = [](const std::string& t) {
                    return t.compare(0, 5, "*mut ") == 0 || t.compare(0, 7, "*const ") == 0;
                };
                auto is_int = [](const std::string& t) {
                    return t == "int" || t == "i8" || t == "i16" || t == "i32" ||
                           t == "i64" || t == "isize" || t == "u8" || t == "u16" ||
                           t == "u32" || t == "u64" || t == "usize" || t == "byte";
                };
                std::string to = fntype::strip_qualifiers(expr->extra);
                std::string fr = fntype::strip_qualifiers(from);
                if ((is_ptr(to) && !is_ptr(fr) && !is_int(fr) && fr != "auto") ||
                    (is_ptr(fr) && !is_ptr(to) && !is_int(to)))
                    error("XP2064", expr->span,
                          "cannot cast between `" + from + "` and `" + expr->extra + "`",
                          4, "a raw pointer casts only to/from an integer or "
                             "another raw pointer");
            }
            return expr->extra.empty() ? "auto" : expr->extra;
        }

        case NodeKind::RangeExpr: {
            for (auto& c : expr->children) check_expr(c);
            return "auto";
        }

        case NodeKind::PipelineExpr: {
            if (expr->children.size() < 2) return "auto";
            std::string arg_type = check_expr(expr->children[0]);
            auto& target = expr->children[1];
            // `x |> f` where f is a closure value or a lambda.
            if (target->kind == NodeKind::LambdaExpr) {
                std::string want = fntype::make_fn_type({arg_type}, "auto");
                std::string lt = check_lambda(target, want);
                std::vector<std::string> ps;
                std::string r;
                if (fntype::split_fn_type(lt, ps, r)) return r;
                return "auto";
            }
            if (target->kind == NodeKind::Identifier) {
                if (auto* sym = symtab_.lookup(target->value)) {
                    sym->is_used = true;
                    if (sym->kind == SymbolKind::Variable && fntype::is_fn_type(sym->type)) {
                        std::vector<std::string> ps;
                        std::string r;
                        fntype::split_fn_type(sym->type, ps, r);
                        if (ps.size() != 1)
                            error("XP2004", expr->span,
                                  "pipeline target `" + target->value + "` takes " +
                                      std::to_string(ps.size()) +
                                      " arguments but a pipeline supplies 1",
                                  (uint32_t)target->value.size(),
                                  "a pipeline target is a one-argument closure or pulse");
                        else
                            check_assignable(ps[0], arg_type, span_with_extent(expr->children[0]),
                                             "pipeline argument");
                        return r;
                    }
                    if (sym->kind == SymbolKind::Function && sym->fn_sig) {
                        if (sym->fn_sig->param_types.size() != 1)
                            error("XP2004", expr->span,
                                  "pipeline target `" + target->value + "` takes " +
                                      std::to_string(sym->fn_sig->param_types.size()) +
                                      " arguments but a pipeline supplies 1",
                                  (uint32_t)target->value.size());
                        return sym->fn_sig->return_type;
                    }
                }
            }
            std::string tt = check_expr(target);
            if (fntype::is_fn_type(tt)) {
                std::vector<std::string> ps;
                std::string r;
                fntype::split_fn_type(tt, ps, r);
                if (ps.size() != 1)
                    error("XP2004", expr->span,
                          "pipeline target takes " + std::to_string(ps.size()) +
                              " arguments but a pipeline supplies 1",
                          1, "a pipeline target is a one-argument closure or pulse");
                return r;
            }
            return "auto";
        }

        case NodeKind::AwaitExpr: {
            if (expr->children.empty()) return "auto";
            return check_expr(expr->children[0]);
        }

        case NodeKind::PropagateExpr: {
            std::string operand_type = "auto";
            if (!expr->children.empty() && expr->children[0])
                operand_type = check_expr(expr->children[0]);
            check_propagate(expr);
            TryShape sh = try_shape_of(operand_type);
            if (sh.kind != TryShape::NotTry && !sh.ok_type.empty()) return sh.ok_type;
            return "auto";
        }

        default: {
            for (auto& c : expr->children) check_expr(c);
            return "auto";
        }
    }
}

void SemanticAnalyzer::check_identifier(const ASTNodePtr& n) {
    auto* sym = symtab_.lookup(n->value);
    if (sym) {
        sym->is_used = true;
        // A variable from another function-like boundary (an
        // enclosing pulse's local seen from a nested pulse or an
        // absorb handler, a top-level computed binding seen from a
        // pulse) has no storage here on any backend. Closures do
        // not cross this line either — they capture by snapshot
        // within one boundary. Globals/flux/const/literal atoms do.
        if (sym->kind == SymbolKind::Variable && !sym->is_global_storage &&
            sym->decl_boundary != current_boundary()) {
            error("XP2062", n->span,
                  "`" + n->value + "` is declared outside this " +
                      (current_fn_name_.empty() ? std::string("scope") : "pulse") +
                      " and cannot be used here",
                  (uint32_t)n->value.size(),
                  "pass it in as a parameter, return it from a pulse, or capture it "
                  "in a closure created in the same pulse");
        }
        note_value_use(sym, n->span);
        return;
    }
    if (!current_decl_name_.empty() && n->value == current_decl_name_) {
        error("XP2066", n->span,
              "closure `" + n->value + "` cannot capture itself",
              (uint32_t)n->value.size(),
              "captures snapshot values at creation, before `" + n->value +
                  "` exists; use a named pulse for recursion");
        return;
    }

    auto suggestion = symtab_.suggest_similar(n->value, SymbolKind::Variable);
    if (!suggestion.has_value()) {
        suggestion = symtab_.suggest_similar(n->value, SymbolKind::Function);
    }

    std::optional<std::string> help;
    if (suggestion.has_value()) {
        help = "did you mean `" + *suggestion + "`?";
    } else if (std::string mod = stdlib_module_for(n->value); !mod.empty()) {
        help = "`" + n->value + "` is provided by the standard library `" + mod +
               "` module; add ~link \"" + mod + "\" at the top of the file";
    }

    // A close-match name is a literal token replacement for
    // the misspelled identifier (rustc's suggested_replacement
    // on the primary span; applicability is the reader's call,
    // so it is offered, never auto-applied by the compiler).
    error("XP2001", n->span,
          "cannot find value `" + n->value + "` in this scope",
          (uint32_t)n->value.size(), help, std::nullopt, "",
          suggestion);
}

// `Type::f(...)` / `T::f(...)`: the head segment names either a type parameter
// (then one of its bounds' nexus must declare `f` as an associated function) or
// a forge/primitive (then it must have an impl providing `f`). A head that is a
// realm or anything else is an ordinary path and is left to the other checks.
void SemanticAnalyzer::check_assoc_path_call(const ASTNodePtr& call) {
    if (!call || call->children.empty() || !call->children[0] ||
        call->children[0]->kind != NodeKind::PathExpr) return;
    const ASTNode& callee = *call->children[0];
    std::vector<std::string> segs;
    for (size_t i = 0;;) {
        size_t j = callee.value.find("::", i);
        if (j == std::string::npos) { segs.push_back(callee.value.substr(i)); break; }
        segs.push_back(callee.value.substr(i, j - i));
        i = j + 2;
    }
    if (segs.size() < 2) return;
    const std::string& fn   = segs.back();
    const std::string& head = segs[segs.size() - 2];
    if (realm_names_.count(head)) return;                       // Realm::fn

    auto tp = fn_type_params_.find(head);
    if (tp != fn_type_params_.end()) {
        bool found = false;
        size_t start = 0;
        const std::string& b = tp->second;
        while (!b.empty() && start <= b.size()) {
            size_t plus = b.find('+', start);
            std::string one = b.substr(start, plus == std::string::npos ? std::string::npos : plus - start);
            auto nit = nexus_nodes_.find(one);
            if (nit != nexus_nodes_.end())
                for (auto& m : nit->second->children)
                    if (m && m->kind == NodeKind::PulseDecl && m->value == fn) found = true;
            if (plus == std::string::npos) break;
            start = plus + 1;
        }
        if (!found) {
            error("XP2019", callee.span,
                  "type parameter `" + head + "` has no associated function `" + fn + "` in its bounds",
                  (uint32_t)callee.value.size(),
                  tp->second.empty()
                      ? "`" + head + "` has no bound; add one whose nexus declares `pulse " + fn + "(...)`, "
                        "e.g. `<" + head + ": SomeNexus>`"
                      : "none of `" + tp->second + "` declares `pulse " + fn + "(...)`");
        }
        return;
    }
    bool primitive = head == "int" || head == "float" || head == "bool" || head == "str";
    if (forge_names_.count(head) || primitive) {
        auto it = assoc_fns_.find(head);
        if (it == assoc_fns_.end() || !it->second.count(fn)) {
            error("XP2019", callee.span,
                  "no associated function `" + fn + "` found for type `" + head + "`",
                  (uint32_t)callee.value.size(),
                  "declare it in an `impl " + head + " { pulse " + fn + "(...) -> ... }` block "
                  "(a member without `self`)");
        }
    }
}

std::string SemanticAnalyzer::check_closure_call(const ASTNodePtr& n,
                                                 const std::string& fn_type,
                                                 const std::string& callee_desc) {
    std::vector<std::string> params;
    std::string ret;
    if (!fntype::split_fn_type(fn_type, params, ret)) return "auto";
    size_t actual = n->children.size() - 1;
    if (params.size() != actual) {
        error("XP2004", n->span,
              callee_desc + " takes " + std::to_string(params.size()) +
                  (params.size() == 1 ? " argument" : " arguments") + " but " +
                  std::to_string(actual) + (actual == 1 ? " was" : " were") + " supplied",
              1, "the closure's type is `" + fntype::canonical(fn_type) + "`");
    }
    for (size_t i = 1; i < n->children.size(); i++) {
        std::string want = i - 1 < params.size() ? params[i - 1] : "";
        std::string got = check_expr(n->children[i], want);
        if (!want.empty())
            check_assignable(want, got, span_with_extent(n->children[i]), "argument");
    }
    apply_call_ownership(params, n);
    return ret;
}

namespace {


} // namespace

} // namespace xphage::sema
