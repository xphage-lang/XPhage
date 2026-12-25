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





using diag::Severity;

SemanticAnalyzer::SemanticAnalyzer(const std::string& source_text)
    : source_text_(source_text) {
    seed_builtins();
}

// ── Builtin seeding ──────────────────────────────────────────────
// Only core_ops.cpp's always-available helpers are seeded here now.
// Every stdlib module (string, math, io, os, and — since the typed
// collections rewrite — collections too) is written in XPhage, so
// its names are declared by the module's own source after the
// matching `~link`, and calls without the link fail analysis here
// instead of passing and dying at link time.
void SemanticAnalyzer::seed_builtins() {
    // (The math module is written in XPhage now too -- libm via
    // extern "C", the rest ordinary XPhage -- so its names are declared by
    // the module's own source after `~link "math"`, exactly like string's.
    // Seeding them here as well made a call with no `~link` pass analysis
    // and fail later at link time.)
    // (The string module is written in XPhage now, so its names are declared by
    // the module's own source after `~link "string"`; seeding them here as well
    // made a call with no `~link` pass analysis and fail later at link time.)
    // (The io module is written in XPhage now too -- library/io/io.xh
    // over extern "C" primitives in xprt, os likewise -- so their names
    // are declared by the modules' own source after ~link, exactly like
    // string/math. Seeding them here as well made a call with no ~link
    // pass analysis and fail later at link time.)
    // (The collections module is written in XPhage now too --
    // library/collections/collections.xh, generic helpers over the
    // builtin Vec/Map/Set types. The Phase-1-5 string-handle names
    // that used to be seeded here (vec_push, map_new, queue_push,
    // zip, enumerate, ...) are declared nowhere any more: calling one
    // is an ordinary undeclared-identifier analyzer error, with or
    // without ~link "collections".)
    static const char* core_names[] = {
        // Always available — core_ops.cpp / runtime.hpp, no ~link required
        "panic",
    };

    auto seed_all = [&](const char* const* names, size_t count) {
        for (size_t i = 0; i < count; i++) {
            Symbol sym;
            sym.name = names[i];
            sym.kind = SymbolKind::Function;
            sym.type = "auto";
            sym.is_used = true; // builtins are never flagged unused
            symtab_.declare(sym);
        }
    };
    seed_all(core_names, sizeof(core_names)/sizeof(core_names[0]));
}


// Declare a symbol in the current scope, stamping it with the
// function-like boundary it lives in (see Symbol::decl_boundary).
void SemanticAnalyzer::declare_sym(Symbol sym) {
    sym.decl_boundary = current_boundary();
    sym.decl_loop_depth = loop_depth_;
    sym.capsule_depth = capsule_depth_;
    note_alloc_binding(sym);
    symtab_.declare(std::move(sym));
}

namespace {







} // namespace

// ── Diagnostic helpers ────────────────────────────────────────────
void SemanticAnalyzer::error(const std::string& code, const Span& span,
                              const std::string& msg, uint32_t underline_len,
                              std::optional<std::string> help,
                              std::optional<Span> secondary,
                              const std::string& secondary_label,
                              std::optional<std::string>
                                  suggested_replacement) {
    // One fault, one diagnostic: the same check can legitimately
    // run at two sites for one construct (a binding annotation
    // and its spawn type both validate `Map<float, int>`). The
    // column is part of the identity: two faults with the same
    // message on one line at different columns are two faults.
    for (auto& prev : diags_)
        if (prev.code == code && prev.message == msg &&
            prev.span.file == span.file && prev.span.line == span.line &&
            prev.span.col == span.col)
            return;
    Diagnostic d;
    d.code = code;
    d.severity = Severity::Error;
    d.message = msg;
    d.span = span;
    d.underline_len = underline_len;
    d.help = help;
    d.suggested_replacement = suggested_replacement;
    if (secondary) {
        d.has_secondary = true;
        d.secondary_span = *secondary;
        d.secondary_label = secondary_label;
    }
    diags_.push_back(std::move(d));
}

void SemanticAnalyzer::warning(const std::string& code, const Span& span,
                                const std::string& msg, uint32_t underline_len,
                                std::optional<std::string> help) {
    Diagnostic d;
    d.code = code;
    d.severity = Severity::Warning;
    d.message = msg;
    d.span = span;
    d.underline_len = underline_len;
    d.help = help;
    diags_.push_back(std::move(d));
}

// ── Ownership checks: Lysogen Memory Model, Phase 1 ───────────────
// Proof Foundation: alias/provenance/escape analysis over the
// existing qualifier model. `own T` takes ownership: after
// `consume(xs)` the caller no longer owns `xs`, so using it again
// is XP3001 rather than silently copying. Two borrows of the same
// place in one call where at least one is mutable is XP3002,
// mutation through a read-only `ref` (including upgrading a `ref`
// to `mut_ref`) is XP3003, moving a loop-external value inside a
// loop is XP3004, and mutating/moving a container while iterating
// it — or using a borrow after its origin moved — is XP3008.
// These are provenance checks over the statement order the
// analyzer already walks, taught with spans and help text; they
// are deliberately not a Rust-style lifetime system, so the
// learning curve stays medium and no lifetime syntax exists.
namespace {




bool lys_contains_index(const ASTNodePtr& n) {
    if (!n) return false;
    if (n->kind == NodeKind::IndexExpr) return true;
    if (n->kind == NodeKind::MemberExpr && !n->children.empty())
        return lys_contains_index(n->children[0]);
    return false;
}


} // namespace

std::string SemanticAnalyzer::qualifier_of(const std::string& type) {
    std::string t = fntype::trim(type);
    if (t.compare(0, 4, "own ") == 0) return "own";
    if (t.compare(0, 8, "mut_ref ") == 0) return "mut_ref";
    if (t.compare(0, 4, "ref ") == 0) return "ref";
    return "";
}

std::string SemanticAnalyzer::place_path_of(const ASTNodePtr& n) {
    if (!n) return "";
    if (n->kind == NodeKind::Identifier) {
        // A borrow binding aliases its origin place:
        // `shadow r: ref Vec<int> = xs` then f(mut_ref xs, ref r)
        // is the same double borrow as f(mut_ref xs, ref xs), and
        // `r` rooted at a `ref` parameter aliases that parameter.
        if (auto* sym = symtab_.lookup(n->value);
            sym && sym->kind == SymbolKind::Variable &&
            (qualifier_of(sym->type) == "ref" ||
             qualifier_of(sym->type) == "mut_ref")) {
            if (!sym->origin_place.empty()) return sym->origin_place;
            if (!sym->borrowed_origin.empty()) return sym->borrowed_origin;
            if (!sym->ref_origin.empty() &&
                sym->ref_origin != "<temporary>")
                return sym->ref_origin;
        }
        return n->value;
    }
    if (n->kind == NodeKind::PathExpr) return n->value;
    if (n->kind == NodeKind::MemberExpr && !n->children.empty()) {
        std::string base = place_path_of(n->children[0]);
        return base.empty() ? "" : base + "." + n->value;
    }
    if (n->kind == NodeKind::IndexExpr && n->children.size() >= 2) {
        std::string base = place_path_of(n->children[0]);
        auto& idx = n->children[1];
        if (base.empty() || !idx) return "";
        // Literal and plain-name indices are provably the same
        // place when written identically (`v[0]`/`v[0]`,
        // `v[i]`/`v[i]`); a computed index proves nothing.
        if (idx->kind != NodeKind::IntLit &&
            idx->kind != NodeKind::Identifier) return "";
        return base + "[" + idx->value + "]";
    }
    return "";
}

std::string SemanticAnalyzer::root_name_of(const ASTNodePtr& expr) {
    return lys_place_root(place_path_of(expr));
}

std::string SemanticAnalyzer::infer_type_quiet(const ASTNodePtr& expr) {
    if (!expr) return "auto";
    switch (expr->kind) {
        case NodeKind::Identifier: {
            if (auto* sym = symtab_.lookup(expr->value)) {
                if (sym->kind == SymbolKind::Variable) return sym->type;
                if (sym->kind == SymbolKind::Enum) return expr->value;
            }
            return "auto";
        }
        case NodeKind::PathExpr: {
            size_t cc = expr->value.rfind("::");
            std::string last = cc == std::string::npos
                ? expr->value : expr->value.substr(cc + 2);
            if (auto* sym = symtab_.lookup(expr->value)
                                ? symtab_.lookup(expr->value)
                                : symtab_.lookup(last))
                if (sym->kind == SymbolKind::Variable) return sym->type;
            return "auto";
        }
        case NodeKind::MemberExpr: {
            if (expr->children.empty()) return "auto";
            auto& obj = expr->children[0];
            if ((obj->kind == NodeKind::Identifier ||
                 obj->kind == NodeKind::PathExpr) &&
                enum_decl_nodes_.count(obj->value))
                return obj->value;
            std::string obj_type = infer_type_quiet(obj);
            bool is_index = !expr->value.empty() &&
                std::all_of(expr->value.begin(), expr->value.end(),
                            [](unsigned char c) { return std::isdigit(c); });
            if (is_index) {
                auto elems = tuple_elem_types(obj_type);
                size_t idx = (size_t)std::stoul(expr->value);
                return idx < elems.size() ? elems[idx] : "auto";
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
            }
            return "auto";
        }
        case NodeKind::IndexExpr: {
            if (expr->children.empty()) return "auto";
            std::string rt = infer_type_quiet(expr->children[0]);
            std::string base;
            auto args = split_type_args(fntype::strip_qualifiers(rt), base);
            if (base == "Vec" && args.size() == 1) return args[0];
            return "auto";
        }
        case NodeKind::SpawnExpr:
            return expr->value.empty() ? "auto" : expr->value;
        case NodeKind::CallExpr: {
            CallInfo info = call_info_of(expr);
            return info.have_sig && !info.return_type.empty()
                ? info.return_type : "auto";
        }
        case NodeKind::IntLit: return "int";
        case NodeKind::FloatLit: return "float";
        case NodeKind::BoolLit: return "bool";
        case NodeKind::CharLit: return "char";
        case NodeKind::StringLit:
        case NodeKind::FStringLit: return "str";
        case NodeKind::CastExpr:
            return expr->extra.empty() ? "auto" : expr->extra;
        case NodeKind::UnaryOp:
            if (expr->value == "!" || expr->value == "not") return "bool";
            return expr->children.empty() ? "auto"
                                          : infer_type_quiet(expr->children[0]);
        case NodeKind::BinaryOp: {
            const std::string& op = expr->value;
            if (op == "==" || op == "!=" || op == "<" || op == "<=" ||
                op == ">" || op == ">=" || op == "&&" || op == "||" ||
                op == "and" || op == "or")
                return "bool";
            if (expr->children.size() < 2) return "auto";
            std::string lt = infer_type_quiet(expr->children[0]);
            std::string rt = infer_type_quiet(expr->children[1]);
            if (lt == "str" && rt == "str" && op == "+") return "str";
            return lt != "auto" ? lt : rt;
        }
        case NodeKind::PropagateExpr: {
            if (expr->children.empty()) return "auto";
            TryShape sh = try_shape_of(infer_type_quiet(expr->children[0]));
            return sh.kind != TryShape::NotTry && !sh.ok_type.empty()
                ? sh.ok_type : "auto";
        }
        case NodeKind::AwaitExpr:
            return expr->children.empty() ? "auto"
                                          : infer_type_quiet(expr->children[0]);
        case NodeKind::TupleExpr: {
            std::string out = "(";
            for (size_t i = 0; i < expr->children.size(); i++) {
                if (i) out += ", ";
                out += infer_type_quiet(expr->children[i]);
            }
            return out + ")";
        }
        default:
            return "auto";
    }
}

const SemanticAnalyzer::PulseSummary*
SemanticAnalyzer::summary_for_call(const ASTNodePtr& callee) {
    if (!callee) return nullptr;
    if (callee->kind == NodeKind::Identifier) {
        for (size_t depth = realm_stack_.size(); depth > 0; depth--) {
            std::string q;
            for (size_t i = 0; i < depth; i++) q += realm_stack_[i] + "::";
            auto it = pulse_summaries_.find(q + callee->value);
            if (it != pulse_summaries_.end()) return &it->second;
        }
        auto it = pulse_summaries_.find(callee->value);
        return it == pulse_summaries_.end() ? nullptr : &it->second;
    }
    if (callee->kind == NodeKind::PathExpr) {
        auto it = pulse_summaries_.find(callee->value);
        if (it != pulse_summaries_.end()) return &it->second;
        size_t cc = callee->value.rfind("::");
        if (cc != std::string::npos) {
            std::string head = bare_type_name(callee->value.substr(0, cc));
            std::string last = callee->value.substr(cc + 2);
            auto mit = method_sigs_.find(head + "::" + last);
            if (mit != method_sigs_.end()) return &mit->second.summary;
            auto pit = pulse_summaries_.find(head + "::" + last);
            if (pit != pulse_summaries_.end()) return &pit->second;
        }
        return nullptr;
    }
    if (callee->kind == NodeKind::MemberExpr && !callee->children.empty()) {
        // Resolve the receiver's type where it is known, instead
        // of guessing from every same-named method in the program.
        std::string recv_type = infer_type_quiet(callee->children[0]);
        std::string base;
        split_type_args(fntype::strip_qualifiers(recv_type), base);
        std::string bare = bare_type_name(base);
        auto mit = method_sigs_.find(base + "::" + callee->value);
        if (mit == method_sigs_.end())
            mit = method_sigs_.find(bare + "::" + callee->value);
        if (mit != method_sigs_.end() && !mit->second.is_assoc)
            return &mit->second.summary;
    }
    return nullptr;
}

SemanticAnalyzer::CallInfo SemanticAnalyzer::call_info_of(const ASTNodePtr& call) {
    CallInfo info;
    if (!call || call->children.empty() || !call->children[0]) return info;
    auto& callee = call->children[0];
    info.summary = summary_for_call(callee);
    if (info.summary) info.mutates_self = info.summary->mutates_self;
    if (callee->kind == NodeKind::Identifier) {
        Symbol* sym = nullptr;
        for (size_t depth = realm_stack_.size(); depth > 0 && !sym; depth--) {
            std::string q;
            for (size_t i = 0; i < depth; i++) q += realm_stack_[i] + "::";
            sym = symtab_.lookup(q + callee->value);
        }
        if (!sym) sym = symtab_.lookup(callee->value);
        if (sym && sym->fn_sig) {
            info.have_sig = true;
            info.param_types = sym->fn_sig->param_types;
            info.return_type = sym->fn_sig->return_type;
        } else if (sym && fntype::is_fn_type(sym->type)) {
            info.have_sig = fntype::split_fn_type(
                sym->type, info.param_types, info.return_type);
        }
        return info;
    }
    if (callee->kind == NodeKind::PathExpr) {
        size_t cc = callee->value.rfind("::");
        std::string last = cc == std::string::npos
            ? callee->value : callee->value.substr(cc + 2);
        std::string head = cc == std::string::npos
            ? "" : bare_type_name(callee->value.substr(0, cc));
        auto mit = method_sigs_.find(head + "::" + last);
        if (mit != method_sigs_.end() && mit->second.is_assoc) {
            info.have_sig = true;
            info.param_types = mit->second.sig.param_types;
            info.return_type = mit->second.sig.return_type;
            return info;
        }
        if (auto* sym = symtab_.lookup(callee->value)
                            ? symtab_.lookup(callee->value)
                            : symtab_.lookup(last)) {
            if (sym->fn_sig) {
                info.have_sig = true;
                info.param_types = sym->fn_sig->param_types;
                info.return_type = sym->fn_sig->return_type;
            }
        }
        // Realm::Enum::Variant construction.
        if (!info.have_sig && cc != std::string::npos) {
            std::string enum_name = callee->value.substr(0, cc);
            auto eit = enum_decl_nodes_.find(enum_name);
            if (eit != enum_decl_nodes_.end()) {
                info.have_sig = true;
                info.return_type = enum_name;
                for (auto& v : eit->second->children)
                    if (v && v->kind == NodeKind::EnumVariant && v->value == last)
                        for (auto& p : v->children)
                            info.param_types.push_back(p ? p->extra : "auto");
            }
        }
        return info;
    }
    if (callee->kind == NodeKind::MemberExpr && !callee->children.empty()) {
        info.is_method = true;
        auto& obj = callee->children[0];
        // Enum construction: Enum.Variant(...)
        if ((obj->kind == NodeKind::Identifier ||
             obj->kind == NodeKind::PathExpr)) {
            auto eit = enum_decl_nodes_.find(obj->value);
            auto* osym = symtab_.lookup(obj->value);
            if (eit != enum_decl_nodes_.end() &&
                (!osym || osym->kind == SymbolKind::Enum)) {
                info.have_sig = true;
                info.is_method = false;
                info.return_type = obj->value;
                for (auto& v : eit->second->children)
                    if (v && v->kind == NodeKind::EnumVariant &&
                        v->value == callee->value)
                        for (auto& p : v->children)
                            info.param_types.push_back(p ? p->extra : "auto");
                return info;
            }
        }
        std::string recv_type = infer_type_quiet(obj);
        std::string base;
        auto targs = split_type_args(fntype::strip_qualifiers(recv_type), base);
        std::string bare = bare_type_name(base);
        auto mit = method_sigs_.find(base + "::" + callee->value);
        if (mit == method_sigs_.end())
            mit = method_sigs_.find(bare + "::" + callee->value);
        if (mit != method_sigs_.end() && !mit->second.is_assoc) {
            info.have_sig = true;
            info.param_types = mit->second.sig.param_types;
            for (auto& pt : info.param_types)
                pt = substitute_type_words(pt, mit->second.type_params, targs);
            info.return_type = substitute_type_words(
                mit->second.sig.return_type, mit->second.type_params, targs);
            info.summary = &mit->second.summary;
            info.mutates_self = mit->second.summary.mutates_self;
            return info;
        }
        // Builtin collection / str methods.
        const std::string& m = callee->value;
        if (bare == "Vec" && targs.size() == 1) {
            info.have_sig = true;
            if (m == "get" || m == "at" || m == "pop" || m == "remove_at" ||
                m == "first" || m == "last" || m == "set")
                info.return_type = targs[0];
            else if (m == "len" || m == "size") info.return_type = "int";
            else if (m == "is_empty") info.return_type = "bool";
            else if (m == "push" || m == "clear" || m == "reserve") info.return_type = "void";
            else info.have_sig = false;
            if (m == "push") info.param_types = {targs[0]};
            if (m == "reserve") info.param_types = {"int"};
            if (m == "set") info.param_types = {"int", targs[0]};
            return info;
        }
        if (bare == "Map" && targs.size() == 2) {
            info.have_sig = true;
            if (m == "get" || m == "get_or" || m == "set")
                info.return_type = targs[1];
            else if (m == "has" || m == "is_empty") info.return_type = "bool";
            else if (m == "len" || m == "size" || m == "remove")
                info.return_type = "int";
            else if (m == "keys") info.return_type = "Vec<" + targs[0] + ">";
            else if (m == "values") info.return_type = "Vec<" + targs[1] + ">";
            else if (m == "clear") info.return_type = "void";
            else info.have_sig = false;
            if (m == "set") info.param_types = {targs[0], targs[1]};
            return info;
        }
        if (bare == "Set" && targs.size() == 1) {
            info.have_sig = true;
            if (m == "add" || m == "has" || m == "is_empty")
                info.return_type = "bool";
            else if (m == "len" || m == "size" || m == "remove")
                info.return_type = "int";
            else if (m == "to_vec") info.return_type = "Vec<" + targs[0] + ">";
            else if (m == "clear") info.return_type = "void";
            else info.have_sig = false;
            if (m == "add") info.param_types = {targs[0]};
            return info;
        }
        if (fntype::strip_qualifiers(recv_type) == "str") {
            info.have_sig = true;
            if (m == "len" || m == "char_len_at") info.return_type = "int";
            else if (m == "byte_at") info.return_type = "u8";
            else if (m == "char_at") info.return_type = "char";
            else if (m == "slice") info.return_type = "str";
            else info.have_sig = false;
            return info;
        }
        // Receiver type unknown: accept a signature only when
        // every impl method of this name agrees it returns a
        // borrow (the pre-summary conservative fallback).
        bool any = false, all_ref = true;
        std::string suffix = "::" + callee->value;
        for (auto& [key, minfo] : method_sigs_) {
            if (key.size() < suffix.size() ||
                key.compare(key.size() - suffix.size(), suffix.size(), suffix) != 0)
                continue;
            if (minfo.is_assoc) continue;
            any = true;
            std::string q = qualifier_of(minfo.sig.return_type);
            if (q != "ref" && q != "mut_ref") all_ref = false;
            else {
                info.param_types = minfo.sig.param_types;
                info.return_type = minfo.sig.return_type;
            }
        }
        info.have_sig = any && all_ref;
        return info;
    }
    // Computed callee (closure value, immediate lambda, ...).
    std::string callee_type = infer_type_quiet(callee);
    if (fntype::is_fn_type(callee_type))
        info.have_sig = fntype::split_fn_type(
            callee_type, info.param_types, info.return_type);
    return info;
}

std::string SemanticAnalyzer::expr_qualifier(const ASTNodePtr& expr) {
    if (!expr) return "";
    switch (expr->kind) {
        case NodeKind::Identifier: {
            if (expr->value == "self") return "mut_ref";
            auto* sym = symtab_.lookup(expr->value);
            if (!sym || sym->kind != SymbolKind::Variable) return "";
            std::string q = qualifier_of(sym->type);
            // A plain owned local/global/by-value parameter may
            // downgrade to ref/mut_ref, or move into own.
            return q.empty() ? "own" : q;
        }
        case NodeKind::PathExpr: {
            if (auto* sym = symtab_.lookup(expr->value)) {
                std::string q = qualifier_of(sym->type);
                return q.empty() ? "own" : q;
            }
            return "own";
        }
        case NodeKind::MemberExpr:
        case NodeKind::IndexExpr: {
            if (expr->children.empty()) return "";
            std::string base_q = expr_qualifier(expr->children[0]);
            if (base_q == "ref" || base_q == "mut_ref") return base_q;
            std::string field_q = qualifier_of(infer_type_quiet(expr));
            return field_q.empty() ? "own" : field_q;
        }
        case NodeKind::CallExpr: {
            CallInfo info = call_info_of(expr);
            if (!info.have_sig) return "";
            std::string q = qualifier_of(info.return_type);
            return q.empty() ? "own" : q;
        }
        case NodeKind::CastExpr: {
            std::string q = qualifier_of(expr->extra);
            return q.empty() ? "own" : q;
        }
        case NodeKind::PropagateExpr:
        case NodeKind::AwaitExpr:
            return "own"; // payload copy
        default:
            return "own"; // spawn/literal/tuple/binary: a fresh value
    }
}

bool SemanticAnalyzer::check_qualifier_flow(const std::string& want_type,
                                            const ASTNodePtr& expr,
                                            const char* context) {
    std::string want = qualifier_of(want_type);
    if (want.empty() || want == "ref" || !expr) return false;
    std::string inner = fntype::strip_qualifiers(want_type);
    if (want == "own" && lys_is_scalar(inner)) return false; // scalars copy
    std::string place = place_path_of(expr);
    std::string name = place.empty() ? root_name_of(expr) : place;
    if (name.empty()) name = "this value";
    if (want == "mut_ref") {
        // An index element is a copy on some backends and a
        // reference on others; a `mut_ref` to it has no agreed
        // meaning, so name it here (XP3003: mutation through a
        // place that cannot be mutated through) instead of
        // leaking a raw backend error or a silent lost write.
        if ((expr->kind == NodeKind::MemberExpr ||
             expr->kind == NodeKind::IndexExpr) &&
            lys_contains_index(expr)) {
            error("XP3003", expr->span,
                  "cannot pass index element `" + name +
                      "` as `mut_ref " + inner +
                      "`: an element read is a copy, so writes "
                      "through the `mut_ref` would be lost",
                  (uint32_t)name.size(),
                  "bind the element first (`shadow item = " + name +
                      "`), mutate it, and store it back with `.set(...)`, "
                      "or pass the whole container as `mut_ref`");
            return true;
        }
        if (expr_qualifier(expr) == "ref") {
            error("XP3003", expr->span,
                  "cannot use read-only `ref` value `" + name +
                      "` as `mut_ref " + inner + "` in this " + context +
                      ": a `ref` borrow cannot be upgraded to a "
                      "mutable borrow",
                  (uint32_t)name.size(),
                  "declare the source `mut_ref " + inner +
                      "` if mutation is intended, or bind a copy "
                      "(`shadow copy = " + name + "`) and mutate that");
            return true;
        }
        return false;
    }
    // want == "own"
    std::string got = expr_qualifier(expr);
    // An element/tuple-element read is a value copy owned here,
    // even when the container is borrowed: it may move into own.
    if (expr->kind == NodeKind::IndexExpr) got = "own";
    if (expr->kind == NodeKind::MemberExpr && !expr->value.empty() &&
        std::all_of(expr->value.begin(), expr->value.end(),
                    [](unsigned char c) { return std::isdigit(c); }))
        got = "own";
    if (got == "ref" || got == "mut_ref") {
        error("XP3006", expr->span,
              "cannot move borrowed value `" + name + "` into an `own` " +
                  context + ": this pulse only borrows it, so it "
                  "cannot give ownership away",
              (uint32_t)name.size(),
              "pass `ref " + inner + "` if the callee only reads it, "
              "or bind a copy first (`shadow copy = " + name +
              "`) and move the copy");
        return true;
    }
    return false;
}

void SemanticAnalyzer::check_iteration_invalidation(
        const std::string& place, const Span& span, const char* what) {
    if (place.empty() || iter_stack_.empty()) return;
    for (auto& frame : iter_stack_) {
        if (!lys_paths_alias(frame.place, place)) continue;
        error("XP3008", span,
              std::string("cannot ") + what + " `" + place +
                  "` while iterating `" + frame.place +
                  "`: changing a container during iteration "
                  "invalidates the iteration",
              (uint32_t)place.size(),
              "collect the changes and apply them after the loop, "
              "iterate a snapshot copy (`shadow snapshot = " +
                  frame.place + "`), or build a new container");
        return;
    }
}

void SemanticAnalyzer::mark_moved_place(Symbol* root,
                                        const std::string& place,
                                        const Span& span) {
    if (!root || place.empty()) return;
    if (place == root->name) {
        root->moved = true;
        root->moved_at = span;
    } else if (!root->moved_places.count(place)) {
        root->moved_places[place] = span;
    }
    // Any live borrow of the moved place (or a sub-place of it,
    // or an ancestor containing it) is invalidated.
    symtab_.for_each_visible([&](Symbol* sym) {
        if (sym == root || sym->kind != SymbolKind::Variable) return;
        if (sym->origin_place.empty() || sym->borrow_invalidated) return;
        if (lys_paths_alias(sym->origin_place, place)) {
            sym->borrow_invalidated = true;
            sym->invalidated_at = span;
        }
    });
}

void SemanticAnalyzer::apply_own_sink(const std::string& sink_type,
                                      const ASTNodePtr& expr,
                                      const char* context) {
    if (qualifier_of(sink_type) != "own" || !expr) return;
    std::string inner = fntype::strip_qualifiers(sink_type);
    if (lys_is_scalar(inner)) return; // scalars copy and never move
    for (auto& tp : current_fn_tparams_)
        if (inner == tp) return; // abstract T might be a scalar
    // XP3006: moving borrowed storage into `own`. The callee /
    // binding owns and frees it; the caller still owns it too.
    if (std::string origin = borrowed_origin_of(expr); !origin.empty()) {
        error("XP3006", expr->span,
              "cannot move borrowed value `" + origin +
                  "` into an `own` " + context +
                  ": this pulse only borrows it, so it cannot "
                  "give ownership away",
              (uint32_t)origin.size(),
              "pass `ref " + inner + "` if the callee only reads "
              "it, or bind a copy first (`shadow copy = " + origin +
                  "`) and move the copy");
        return;
    }
    if (check_qualifier_flow(sink_type, expr, context)) return;
    std::string place = place_path_of(expr);
    if (place.empty()) return; // temporary / fresh value: nothing to move
    std::string root = lys_place_root(place);
    auto* sym = symtab_.lookup(root);
    if (!sym || sym->kind != SymbolKind::Variable) return;
    if (sym->is_global_storage) return;
    if (sym->decl_boundary != current_boundary()) return;
    // Moving the container being iterated invalidates the loop
    // (XP3008, which subsumes the loop-move XP3004 here).
    bool iterating = false;
    for (auto& frame : iter_stack_)
        if (lys_paths_alias(frame.place, place)) iterating = true;
    if (iterating) {
        check_iteration_invalidation(place, expr->span, "move");
    } else if (loop_depth_ > sym->decl_loop_depth && !sym->moved &&
               !sym->moved_places.count(place)) {
        // XP3004: moving a loop-external value inside a loop —
        // the first iteration moves it, later iterations would
        // use a moved value. A fresh binding inside the loop, or
        // a reassignment before the sink each iteration, is fine.
        error("XP3004", expr->span,
              "move of `" + place + "` inside a loop: it is declared "
              "outside the loop, so the next iteration would use a "
              "moved value",
              (uint32_t)place.size(),
              "pass `ref " + inner + "` if the callee only reads it, "
              "bind a copy inside the loop body, or assign a fresh "
              "value to `" + root + "` before the move");
    }
    mark_moved_place(sym, place, expr->span);
}

void SemanticAnalyzer::note_value_use(Symbol* sym, const Span& span) {
    if (!sym || sym->kind != SymbolKind::Variable) return;
    if (place_root_depth_ > 0) return; // place root, not a whole use
    if (sym->borrow_invalidated) {
        error("XP3008", span,
              "use of borrow `" + sym->name +
                  "` after its origin was moved",
              (uint32_t)sym->name.size(),
              "`" + sym->name + "` borrows `" +
                  (sym->origin_place.empty() ? std::string("a value")
                                             : sym->origin_place) +
                  "`, which was moved, so the borrow no longer "
                  "points at live storage; bind a copy before the "
                  "move, or re-borrow after it",
              sym->invalidated_at, "origin moved here");
        return;
    }
    if (sym->moved) {
        error("XP3001", span,
              "use of moved value `" + sym->name + "`",
              (uint32_t)sym->name.size(),
              "`" + sym->name + "` was moved into an `own` sink earlier "
              "(line " + std::to_string(sym->moved_at.line) + "), so this pulse no "
              "longer owns it; pass `ref " + fntype::strip_qualifiers(sym->type) +
              "` if the callee only reads it, bind a copy before the move, or "
              "assign a fresh value to `" + sym->name + "` first",
              sym->moved_at, "`" + sym->name + "` moved here");
        return;
    }
    if (!sym->moved_places.empty()) {
        auto& [place, at] = *sym->moved_places.begin();
        error("XP3001", span,
              "use of partially moved value `" + sym->name + "`",
              (uint32_t)sym->name.size(),
              "`" + place + "` was moved out of `" + sym->name +
                  "` earlier (line " + std::to_string(at.line) +
                  "), so the whole value is incomplete; use the "
                  "remaining fields directly, or assign a fresh "
                  "value to `" + place + "` first",
              at, "`" + place + "` moved here");
    }
}

void SemanticAnalyzer::note_place_use(const ASTNodePtr& expr) {
    if (!expr || place_root_depth_ > 0) return;
    std::string place = place_path_of(expr);
    if (place.empty()) return;
    std::string root = lys_place_root(place);
    auto* sym = symtab_.lookup(root);
    if (!sym || sym->kind != SymbolKind::Variable) return;
    if (sym->moved) {
        error("XP3001", expr->span,
              "use of moved value `" + root + "`",
              (uint32_t)place.size(),
              "`" + root + "` was moved into an `own` sink earlier "
              "(line " + std::to_string(sym->moved_at.line) +
              "), so this pulse no longer owns it; bind a copy "
              "before the move, or assign a fresh value to `" +
              root + "` first",
              sym->moved_at, "`" + root + "` moved here");
        return;
    }
    for (auto& [moved_place, at] : sym->moved_places) {
        if (!lys_paths_alias(moved_place, place)) continue;
        error("XP3001", expr->span,
              "use of moved value `" + place + "`",
              (uint32_t)place.size(),
              "`" + moved_place + "` was moved into an `own` sink "
              "earlier (line " + std::to_string(at.line) +
              "), so this pulse no longer owns it; bind a copy "
              "before the move, or assign a fresh value to `" +
              moved_place + "` first",
              at, "`" + moved_place + "` moved here");
        return;
    }
}

SemanticAnalyzer::MovedState SemanticAnalyzer::snapshot_moved() {
    MovedState state;
    symtab_.for_each_visible([&](Symbol* sym) {
        if (sym->kind == SymbolKind::Variable)
            state.push_back({sym, sym->moved, sym->moved_at,
                             sym->moved_places, sym->borrow_invalidated,
                             sym->invalidated_at});
    });
    return state;
}

void SemanticAnalyzer::restore_moved(const MovedState& state) {
    for (auto& e : state) {
        e.sym->moved = e.moved;
        e.sym->moved_at = e.moved_at;
        e.sym->moved_places = e.moved_places;
        e.sym->borrow_invalidated = e.borrow_invalidated;
        e.sym->invalidated_at = e.invalidated_at;
    }
}

// Join branch end-states into the live symbols: moved if moved on
// any reachable path. moved_at keeps the first path that moved
// it, so the XP3001 message still names a real move site.
// Terminator-aware: callers exclude branches that always return
// (their end state never reaches the join point).
void SemanticAnalyzer::join_moved(const MovedState& entry,
                                  const std::vector<MovedState>& ends) {
    restore_moved(entry);
    for (auto& end : ends)
        for (auto& e : end) {
            if (e.moved && !e.sym->moved) {
                e.sym->moved = true;
                e.sym->moved_at = e.moved_at;
            }
            for (auto& [place, at] : e.moved_places)
                if (!e.sym->moved_places.count(place))
                    e.sym->moved_places[place] = at;
            if (e.borrow_invalidated && !e.sym->borrow_invalidated) {
                e.sym->borrow_invalidated = true;
                e.sym->invalidated_at = e.invalidated_at;
            }
        }
}

bool SemanticAnalyzer::stmt_always_returns(const ASTNodePtr& stmt) {
    if (!stmt) return false;
    switch (stmt->kind) {
        case NodeKind::ReturnStmt:
            return true;
        case NodeKind::Block:
            return !stmt->children.empty() &&
                   stmt_always_returns(stmt->children.back());
        case NodeKind::ExprStmt:
            return !stmt->children.empty() &&
                   stmt_always_returns(stmt->children.back());
        case NodeKind::CallExpr:
            return !stmt->children.empty() && stmt->children[0] &&
                   stmt->children[0]->kind == NodeKind::Identifier &&
                   stmt->children[0]->value == "panic";
        case NodeKind::IfStmt:
        case NodeKind::ElifStmt: {
            bool has_else = false;
            for (size_t i = 1; i < stmt->children.size(); i++) {
                auto& c = stmt->children[i];
                if (!c) continue;
                if (c->kind == NodeKind::ElseStmt) has_else = true;
                if (!stmt_always_returns(c)) return false;
            }
            return has_else;
        }
        case NodeKind::ElseStmt:
            return !stmt->children.empty() &&
                   stmt_always_returns(stmt->children.back());
        case NodeKind::ProbeStmt: {
            bool has_wildcard = false;
            for (size_t i = 1; i < stmt->children.size(); i++) {
                auto& arm = stmt->children[i];
                if (!arm) continue;
                if (arm->value == "_") has_wildcard = true;
                bool arm_returns = false;
                for (auto& c : arm->children)
                    if (stmt_always_returns(c)) arm_returns = true;
                if (!arm_returns) return false;
            }
            return has_wildcard;
        }
        default:
            return false;
    }
}

void SemanticAnalyzer::apply_call_ownership(
        const std::vector<std::string>& param_types, const ASTNodePtr& call) {
    if (!call) return;
    // XP3002: the same place borrowed twice in one call, with at
    // least one mutable/owning borrow — the two borrows alias, so a
    // write through one is visible through the other mid-call.
    // A "place" is a variable or a field/index path rooted at one
    // (`h.c`, `v[0]`), resolved through borrow bindings to their
    // origin place; overlapping paths (`h` and `h.c`) alias too.
    for (size_t i = 0; i < param_types.size() && i + 1 < call->children.size(); i++) {
        auto& a = call->children[i + 1];
        std::string pa = place_path_of(a);
        if (pa.empty()) continue;
        std::string qa = qualifier_of(param_types[i]);
        if (qa.empty()) continue;
        for (size_t j = i + 1; j < param_types.size() && j + 1 < call->children.size(); j++) {
            auto& b = call->children[j + 1];
            std::string pb = place_path_of(b);
            if (pb.empty() || !lys_paths_alias(pa, pb)) continue;
            std::string qb = qualifier_of(param_types[j]);
            if (qb.empty()) continue;
            if (qa == "ref" && qb == "ref") continue; // shared reads are fine
            error("XP3002", b->span,
                  "cannot borrow `" + pb + "` as `" + qb +
                      "` because `" + pa + "` is already borrowed as `" + qa +
                      "` in this call",
                  (uint32_t)pb.size(),
                  "`" + pa + "` and `" + pb + "` are the same place, so the "
                  "two borrows alias: a write through the `" +
                      std::string(qa == "ref" ? qb : qa) +
                      "` borrow is visible through the other mid-call; "
                  "split the call into two steps, or bind a copy for one side "
                  "(`shadow copy = " + pa + "`) and pass that instead");
        }
    }
    // Qualifier lattice at the call boundary: a `ref` argument
    // cannot upgrade to a `mut_ref` parameter (XP3003), and an
    // index element cannot be a `mut_ref` at all (XP3003).
    for (size_t i = 0; i < param_types.size() && i + 1 < call->children.size(); i++) {
        if (qualifier_of(param_types[i]) == "mut_ref")
            check_qualifier_flow(param_types[i], call->children[i + 1],
                                 "parameter");
    }
    // XP3008: a `mut_ref` argument naming the container being
    // iterated mutates it mid-iteration.
    for (size_t i = 0; i < param_types.size() && i + 1 < call->children.size(); i++) {
        if (qualifier_of(param_types[i]) != "mut_ref") continue;
        check_iteration_invalidation(place_path_of(call->children[i + 1]),
                                     call->children[i + 1]->span,
                                     "mutate");
    }
    // `own` parameters move their argument (XP3006/XP3004 inside).
    for (size_t i = 0; i < param_types.size() && i + 1 < call->children.size(); i++)
        apply_own_sink(param_types[i], call->children[i + 1], "parameter");
}


// ── XP3005 provenance ─────────────────────────────────────────────
// Which dying storage does this expression borrow, if any? Only
// provable shapes are tracked — anything unprovable returns ""
// (no error) rather than guessing, so valid programs never break:
//   local / by-value-or-own parameter / field-or-element of one
//   spawn temporary
//   binding whose initializer had a provable origin (ref_origin)
//   call returning ref/mut_ref whose Lysogen summary says the
//     return borrows a parameter/self/global/local — only the
//     named sources are followed, so `pick(local, param)` where
//     pick returns its second parameter is fine, and a pulse
//     returning a global is fine whatever it was passed. Without
//     a summary (builtin/closure/unknown receiver) the old
//     conservative rule applies: any ref argument rooted at a
//     local taints the result.
// A ref/mut_ref parameter, `self`, and globals borrow storage
// that outlives the call: origin "". Container round-trips are
// tracked with a bounded Andersen-lite store set
// (Symbol::elem_ref_origins): a value borrowed from a local and
// stored into a container keeps that origin, and reading an
// element back out yields a copy temporary, so returning it as
// a ref is XP3005. This is a provenance check, not a lifetime
// system: provenance forwarded through a value-typed binding
// whose type carries no qualifier is still a stated limit.
std::string SemanticAnalyzer::ref_origin_of(const ASTNodePtr& expr) {
    if (!expr) return "";
    switch (expr->kind) {
        case NodeKind::Identifier: {
            auto* sym = symtab_.lookup(expr->value);
            if (!sym || sym->kind != SymbolKind::Variable) return "";
            if (!sym->ref_origin.empty()) return sym->ref_origin;
            if (sym->is_global_storage) return "";
            if (sym->decl_boundary != current_boundary()) return "";
            if (sym->is_parameter) {
                // Only a ref/mut_ref parameter (or self, which
                // aliases the caller's aggregate) outlives the
                // call. A by-value/own parameter is this pulse's
                // own copy and dies with it.
                std::string q = qualifier_of(sym->type);
                if (expr->value == "self" || q == "ref" || q == "mut_ref")
                    return "";
                return expr->value;
            }
            return expr->value;
        }
        case NodeKind::MemberExpr: {
            if (expr->children.empty()) return "";
            // Tuple element access (`t.0`) reads a copy, exactly
            // like an index read below.
            bool numeric = !expr->value.empty() &&
                std::all_of(expr->value.begin(), expr->value.end(),
                            [](unsigned char c) { return std::isdigit(c); });
            if (!numeric) return ref_origin_of(expr->children[0]);
            std::string base = ref_origin_of(expr->children[0]);
            return base.empty() ? "<temporary>" : base;
        }
        case NodeKind::IndexExpr: {
            if (expr->children.empty()) return "";
            std::string base = ref_origin_of(expr->children[0]);
            if (!base.empty()) return base;
            // Container round-trip: an element read is a value
            // copy (value semantics), so a ref to it borrows a
            // temporary even when the container itself is a
            // ref/mut_ref parameter or a global — returning it
            // dangled (transpiler/XIL segfault) while Lysogen
            // happened to keep the copy alive. When a stored
            // value's borrow origin is provable (elem_ref_origins,
            // the Andersen-lite store set), name that local.
            std::string root = root_name_of(expr->children[0]);
            if (auto* sym = symtab_.lookup(root))
                for (auto& o : sym->elem_ref_origins)
                    if (o != "<temporary>") return o;
            return "<temporary>";
        }
        case NodeKind::SpawnExpr:
            return "<temporary>";
        case NodeKind::CallExpr: {
            CallInfo info = call_info_of(expr);
            if (!info.have_sig) return "";
            std::string q = qualifier_of(info.return_type);
            if (q != "ref" && q != "mut_ref") return "";
            auto& callee = expr->children[0];
            if (info.summary && info.summary->known &&
                !info.summary->return_unknown) {
                const PulseSummary& sum = *info.summary;
                if (sum.return_local) return "<temporary>";
                if (sum.return_self && info.is_method &&
                    callee->kind == NodeKind::MemberExpr &&
                    !callee->children.empty()) {
                    std::string o = ref_origin_of(callee->children[0]);
                    if (!o.empty()) return o;
                }
                for (int idx : sum.return_param_sources) {
                    if (idx < 0 || (size_t)idx + 1 >= expr->children.size())
                        continue;
                    std::string o = ref_origin_of(expr->children[idx + 1]);
                    if (!o.empty()) return o;
                }
                return ""; // borrows a parameter/self/global: outlives us
            }
            if (info.is_method && callee->kind == NodeKind::MemberExpr &&
                !callee->children.empty()) {
                std::string o = ref_origin_of(callee->children[0]);
                if (!o.empty()) return o;
            }
            for (size_t i = 0; i < info.param_types.size() &&
                               i + 1 < expr->children.size(); i++) {
                std::string pq = qualifier_of(info.param_types[i]);
                if (pq != "ref" && pq != "mut_ref") continue;
                std::string o = ref_origin_of(expr->children[i + 1]);
                if (!o.empty()) return o;
            }
            return "";
        }
        default:
            return "";
    }
}


// ── XP3006 provenance ─────────────────────────────────────────────
// The mirror image of XP3005: which BORROWED storage does this
// expression alias, if any? An `own` parameter takes ownership
// and frees the value; feeding it a ref/mut_ref parameter (or a
// field/element/ref-binding/call result rooted at one) moves
// the caller's value out from under them — on the LLVM backend
// that was a double free / segfault, not a diagnostic. Only
// provable shapes are tracked; unprovable returns "" (no error).
// A value copy (`shadow copy = v`) is owned here and fine: only
// ref-typed bindings carry borrowed provenance. Call results
// follow the callee's Lysogen summary return sources, so a
// pulse returning a global (or its second parameter) does not
// taint the result with its first argument's borrow.
std::string SemanticAnalyzer::borrowed_origin_of(const ASTNodePtr& expr) {
    if (!expr) return "";
    switch (expr->kind) {
        case NodeKind::Identifier: {
            auto* sym = symtab_.lookup(expr->value);
            if (!sym || sym->kind != SymbolKind::Variable) return "";
            if (!sym->borrowed_origin.empty()) return sym->borrowed_origin;
            std::string q = qualifier_of(sym->type);
            if (expr->value == "self" || q == "ref" || q == "mut_ref") {
                // A ref/mut_ref-typed binding is borrowed storage
                // wherever it points -- a local, a field, a global,
                // a temporary, or a forwarded ref. Its origin may
                // be owned by this pulse (so borrowed_origin is
                // empty), but the binding itself still cannot give
                // ownership away: `shadow r: ref Vec<int> = xs`
                // followed by `take(r)` into `own` is XP3006, not
                // a silent backend-dependent copy/free. Name the
                // proven root when there is one.
                if (!sym->ref_origin.empty() &&
                    sym->ref_origin != "<temporary>")
                    return sym->ref_origin;
                if (!sym->origin_place.empty())
                    return lys_place_root(sym->origin_place);
                return expr->value;
            }
            return "";
        }
        case NodeKind::MemberExpr: {
            if (expr->children.empty()) return "";
            bool numeric = !expr->value.empty() &&
                std::all_of(expr->value.begin(), expr->value.end(),
                            [](unsigned char c) { return std::isdigit(c); });
            // Tuple element read is a copy: owned here.
            if (numeric) return "";
            return borrowed_origin_of(expr->children[0]);
        }
        case NodeKind::IndexExpr:
            // Element read is a value copy, owned by this pulse
            // even when the container is borrowed: moving it into
            // an `own` sink moves the copy, not the caller's
            // element.
            return "";
        case NodeKind::CallExpr: {
            CallInfo info = call_info_of(expr);
            if (!info.have_sig) return "";
            std::string q = qualifier_of(info.return_type);
            if (q != "ref" && q != "mut_ref") return "";
            auto& callee = expr->children[0];
            if (info.summary && info.summary->known &&
                !info.summary->return_unknown) {
                const PulseSummary& sum = *info.summary;
                if (sum.return_self && info.is_method &&
                    callee->kind == NodeKind::MemberExpr &&
                    !callee->children.empty()) {
                    std::string o = borrowed_origin_of(callee->children[0]);
                    if (!o.empty()) return o;
                }
                for (int idx : sum.return_param_sources) {
                    if (idx < 0 || (size_t)idx + 1 >= expr->children.size())
                        continue;
                    std::string o = borrowed_origin_of(expr->children[idx + 1]);
                    if (!o.empty()) return o;
                }
                return ""; // global/local source: not borrowed from caller
            }
            if (info.is_method && callee->kind == NodeKind::MemberExpr &&
                !callee->children.empty()) {
                std::string o = borrowed_origin_of(callee->children[0]);
                if (!o.empty()) return o;
            }
            for (size_t i = 0; i < info.param_types.size() &&
                               i + 1 < expr->children.size(); i++) {
                std::string pq = qualifier_of(info.param_types[i]);
                if (pq != "ref" && pq != "mut_ref") continue;
                std::string o = borrowed_origin_of(expr->children[i + 1]);
                if (!o.empty()) return o;
            }
            return "";
        }
        default:
            return "";
    }
}

} // namespace xphage::sema
