// xphage_sema — declarations (split from semantic_analyzer.cpp, structural refactor 2026-12-22)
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

// The declaration's span extended to the last token of its
// subtree: AST nodes carry only a start point, so the extent
// of a construct that truly spans lines (a pulse body, a
// forge/enum written over several lines) is recovered from
// the furthest descendant.  `end_col` is exclusive (just past
// that token's text).  A single-line declaration keeps
// end == its own line, which renders exactly as before.
// Honest limit: a closing brace has no node, so the end is
// the last inner token, not the brace line.
Span span_with_extent(const ASTNodePtr& n) {
    Span span = n->span;
    uint32_t end_line = span.line;
    uint32_t end_col = span.col +
        (uint32_t)std::max<size_t>(n->value.size(), 1);
    std::vector<const ASTNode*> stack{n.get()};
    while (!stack.empty()) {
        const ASTNode* cur = stack.back();
        stack.pop_back();
        for (const auto& c : cur->children)
            if (c) stack.push_back(c.get());
        if (cur->span.line == 0) continue;
        // Some node kinds record a line-only span (col 0: a
        // forge field, an enum variant).  Their line still
        // extends the extent, but no column can be derived,
        // so end_col stays 0 ("unknown") and the renderer
        // underlines the last line's text instead.
        uint32_t cand = cur->span.col == 0 ? 0
            : cur->span.col +
                  (uint32_t)std::max<size_t>(cur->value.size(), 1);
        if (cur->span.line > end_line) {
            end_line = cur->span.line;
            end_col = cand;
        } else if (cur->span.line == end_line && cand > end_col) {
            end_col = cand;
        }
    }
    span.end_line = end_line;
    span.end_col = end_col;
    return span;
}

} // namespace

void SemanticAnalyzer::merge_signature_decls(std::vector<ASTNodePtr>& decls) {
    // Realm-nested declarations merge within their own scope.
    for (auto& n : decls)
        if (n && n->kind == NodeKind::RealmDecl)
            merge_signature_decls(n->children);
    std::vector<ASTNodePtr> kept;
    kept.reserve(decls.size());
    for (auto& n : decls) {
        if (is_pulse_decl(n) && !pulse_has_body(*n)) {
            // Find a same-name definition with a body in this scope.
            ASTNodePtr body;
            for (auto& m : decls)
                if (m != n && is_pulse_decl(m) && m->value == n->value &&
                    pulse_has_body(*m)) { body = m; break; }
            if (body) {
                std::string mismatch = signature_mismatch(*n, *body);
                if (!mismatch.empty()) {
                    Diagnostic d;
                    d.code = "XP2021";
                    d.severity = Severity::Error;
                    d.message = "the signature of `" + n->value +
                                "` does not match its definition: " + mismatch;
                    d.span = n->span;
                    d.underline_len = (uint32_t)n->value.size();
                    d.has_secondary = true;
                    d.secondary_span = body->span;
                    d.secondary_label = "definition of `" + n->value + "` here";
                    d.help = "make the .xh signature and the .xp0 definition "
                             "agree exactly, or keep only the definition";
                    diags_.push_back(std::move(d));
                }
                continue; // merged: the definition is the one declaration
            }
        }
        kept.push_back(n);
    }
    decls = std::move(kept);
}

// ── Top-level entry point ─────────────────────────────────────────
AnalysisResult SemanticAnalyzer::analyze(Program& prog) {
    diags_.clear();
    enum_decl_nodes_.clear();
    current_fn_name_.clear();
    current_fn_ret_.clear();
    current_fn_tparams_.clear();
    boundary_stack_.clear();
    iter_stack_.clear();
    place_root_depth_ = 0;
    next_boundary_ = 1;
    realm_depth_ = 0;
    in_field_default_ = false;
    current_decl_name_.clear();
    return_types_stack_.clear();
    inferring_lambda_ret_ = 0;
    deferred_propagate_.clear();
    capsule_depth_ = 0;
    capsule_names_.clear();
    alloc_entries_.clear();
    // An explicit `pulse main` means top-level statements do NOT run
    // (every backend drops them), so a top-level closure binding
    // would have no storage — check_stmt rejects it by name.
    has_explicit_main_ = false;
    for (auto& n : prog)
        if (n && (n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl) &&
            n->value == "main")
            has_explicit_main_ = true;

    merge_signature_decls(prog);
    for (auto& n : prog) collect_impls(n);
    collect_declarations(prog);
    compute_summaries(prog);
    check_echo_ffi_safety(prog);
    check_program(prog);
    // After body checking so qualifier errors (XP3003) on the
    // loan declaration itself are reported before XP3020.
    check_loan_liveness(prog);

    AnalysisResult result;
    result.diagnostics = diags_;
    result.allocation_report = build_allocation_report();
    {
        auto export_one = [&](const std::string& key,
                              const PulseSummary& sum) {
            AnalysisResult::RegionSummary rs;
            rs.known = sum.known;
            rs.calls_unknown = sum.calls_unknown;
            rs.allocates = sum.allocates_aggregate;
            rs.mutates_self = sum.mutates_self;
            rs.stores_self = sum.stores_self;
            rs.thread_share = sum.thread_share;
            rs.stores_params = sum.stores_params;
            rs.stores_params_into = sum.stores_params_into;
            rs.stores_params_via_closure =
                sum.stores_params_via_closure;
            rs.mutates_params = sum.mutates_params;
            rs.param_types = sum.param_types;
            rs.return_type = sum.return_type;
            int kinds = (sum.return_region_caller ? 1 : 0) +
                        (!sum.return_region_params.empty() ? 1 : 0) +
                        (sum.return_region_self ? 1 : 0) +
                        (sum.return_region_global ? 1 : 0) +
                        (sum.return_region_unknown ? 1 : 0);
            rs.return_region = kinds == 0 ? "none"
                : kinds > 1 ? "mixed"
                : sum.return_region_caller ? "caller"
                : !sum.return_region_params.empty() ? "param"
                : sum.return_region_self ? "self"
                : sum.return_region_global ? "global" : "unknown";
            result.region_summaries[key] = std::move(rs);
        };
        for (auto& kv : pulse_summaries_) export_one(kv.first, kv.second);
        for (auto& kv : method_sigs_)
            if (!result.region_summaries.count(kv.first) ||
                kv.second.summary.known)
                export_one(kv.first, kv.second.summary);
    }
    for (auto& d : diags_) {
        if (d.severity == Severity::Error) { result.ok = false; break; }
    }
    return result;
}

// Pre-pass (before declaration collection, so bound-checking has
// this data available from the very first call site it needs to
// validate): record every `impl Nexus for Type { ... }` into
// impl_registry_. Walks into realms too, since an impl can be
// declared inside one. Deliberately does NOT try to disambiguate
// `impl Type { ... }` (no nexus — an inherent impl, which the parser
// represents identically except with an empty `.extra`, see
// parse_impl_decl's own comment on this ambiguity) — an empty
// extra means nothing to register, not an error.
void SemanticAnalyzer::collect_impls(const ASTNodePtr& n) {
    if (!n) return;
    if (n->kind == NodeKind::ImplDecl && !n->value.empty() && !n->extra.empty()) {
        impl_registry_[n->value].insert(n->extra);
    }
    if (n->kind == NodeKind::ForgeDecl && !n->value.empty()) {
        // Register under the realm-qualified name as well as the
        // bare name: two realms may each declare a forge with the
        // same member name (`Geo::Vec2` and `Physics::Vec2`), and
        // keying fields by the bare name alone merged the second
        // declaration's fields into the first. The bare entry is
        // kept for unqualified references, first declaration wins.
        std::string qname = n->value;
        if (!realm_stack_.empty()) {
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            qname = q + n->value;
        }
        forge_names_.insert(n->value);
        forge_names_.insert(qname);
        const bool bare_free = qname != n->value &&
            forge_fields_.find(n->value) == forge_fields_.end();
        for (auto& f : n->children) {
            if (!f) continue;
            if (f->kind == NodeKind::TypeParamDecl) {
                forge_tparams_[qname].push_back(f->value);
                if (bare_free) forge_tparams_[n->value].push_back(f->value);
            } else if (f->kind == NodeKind::FieldDecl && !f->value.empty()) {
                forge_fields_[qname][f->value] = f->extra.empty() ? "auto" : f->extra;
                if (bare_free)
                    forge_fields_[n->value][f->value] = f->extra.empty() ? "auto" : f->extra;
            }
        }
        if (forge_fields_.find(qname) == forge_fields_.end())
            forge_fields_[qname] = {};
        if (bare_free && forge_fields_.find(n->value) == forge_fields_.end())
            forge_fields_[n->value] = {};
    }
    if (n->kind == NodeKind::RealmDecl && !n->value.empty()) realm_names_.insert(n->value);
    if (n->kind == NodeKind::ImplDecl && !n->extra.empty()) {
        // bare receiver name: `Zoo::Lion` -> `Lion`, `Box<T>` -> `Box`.
        // The qualified receiver (`Geo::Vec2`, from the impl's own
        // spelling or the enclosing realm) is registered too, so
        // same-named forges in different realms keep separate
        // method tables; the bare entry is first-declaration-wins.
        std::string recv_full = n->extra.substr(0, n->extra.find('<'));
        if (recv_full.find("::") == std::string::npos && !realm_stack_.empty()) {
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            recv_full = q + recv_full;
        }
        std::string recv = recv_full;
        size_t cc = recv.rfind("::");
        if (cc != std::string::npos) recv = recv.substr(cc + 2);
        std::vector<std::string> impl_tparams;
        for (auto& c : n->children)
            if (c && c->kind == NodeKind::TypeParamDecl) impl_tparams.push_back(c->value);
        for (auto& m : n->children) {
            if (!m || (m->kind != NodeKind::PulseDecl && m->kind != NodeKind::MethodDecl) ||
                m->value.empty()) continue;
            bool has_self = false;
            for (auto& c : m->children)
                if (c && c->kind == NodeKind::FieldDecl && c->value == "self") has_self = true;
            if (m->kind == NodeKind::PulseDecl && !has_self) {
                assoc_fns_[recv_full].insert(m->value);
                assoc_fns_[recv].insert(m->value);
            }
            MethodInfo info;
            info.type_params = impl_tparams;
            info.is_assoc = (m->kind == NodeKind::PulseDecl && !has_self);
            info.sig.return_type = m->extra2.empty() ? "void" : m->extra2;
            for (auto& c : m->children)
                if (c && c->kind == NodeKind::FieldDecl && c->value != "self")
                    info.sig.param_types.push_back(c->extra.empty() ? "auto" : c->extra);
            method_sigs_[recv_full + "::" + m->value] = info;
            if (method_sigs_.find(recv + "::" + m->value) == method_sigs_.end())
                method_sigs_[recv + "::" + m->value] = std::move(info);
        }
    }
    if (n->kind == NodeKind::NexusDecl && !n->value.empty()) {
        nexus_nodes_[n->value] = n.get();
        auto& origins = is_stdlib_module_path(n->span.file)
                            ? stdlib_nexus_names_
                            : local_nexus_names_;
        origins.insert(n->value);
        std::string origin = package_origin(n->span.file);
        nexus_origins_[n->value] = origin;
        if (!realm_stack_.empty()) {
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            nexus_nodes_[q + n->value] = n.get();
            origins.insert(q + n->value);
            nexus_origins_[q + n->value] = origin;
        }
    }
    if ((n->kind == NodeKind::ForgeDecl ||
         n->kind == NodeKind::EnumDecl) && !n->value.empty()) {
        auto& origins = is_stdlib_module_path(n->span.file)
                            ? stdlib_type_names_
                            : local_type_names_;
        origins.insert(n->value);
        std::string origin = package_origin(n->span.file);
        type_origins_[n->value] = origin;
        if (!realm_stack_.empty()) {
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            origins.insert(q + n->value);
            type_origins_[q + n->value] = origin;
        }
    }
    const bool is_realm = n->kind == NodeKind::RealmDecl;
    if (is_realm) realm_stack_.push_back(n->value);
    for (auto& c : n->children) collect_impls(c);
    if (is_realm) realm_stack_.pop_back();
}

std::string SemanticAnalyzer::first_unsatisfied_bound(const std::string& type_name,
                                                       const std::string& bound) const {
    size_t start = 0;
    while (start <= bound.size()) {
        size_t plus = bound.find('+', start);
        std::string one = bound.substr(start, plus == std::string::npos ? std::string::npos
                                                                         : plus - start);
        if (!one.empty() && !satisfies_one_bound(type_name, one)) return one;
        if (plus == std::string::npos) break;
        start = plus + 1;
    }
    return "";
}

bool SemanticAnalyzer::satisfies_bound(const std::string& type_name,
                                        const std::string& bound) const {
    return first_unsatisfied_bound(type_name, bound).empty();
}

bool SemanticAnalyzer::satisfies_one_bound(const std::string& type_name,
                                            const std::string& bound_nexus) const {
    if (bound_nexus.empty()) return true;   // no bound to check
    if (type_name.empty() || type_name == "auto") return true; // couldn't infer — don't false-positive
    // XPhage's built-in scalar types are treated as satisfying any
    // bound named exactly "Numeric" — there's no `impl Numeric for
    // int` anywhere to find via impl_registry_ (int/float aren't
    // forge types), but a generic numeric function is the single
    // most common reason to write a bound at all, and a strict
    // registry-only check would make `pulse add<T: Numeric>(a: T, b:
    // T) -> T` unusable with XPhage's own primitive numeric types —
    // clearly not the intended meaning of the bound.
    if (bound_nexus == "Numeric" &&
        (type_name == "int" || type_name == "float" || type_name == "i8" || type_name == "i16" ||
         type_name == "i32" || type_name == "isize" || type_name == "u8" || type_name == "u16" ||
         type_name == "u32" || type_name == "u64" || type_name == "usize" || type_name == "f32")) {
        return true;
    }
    auto it = impl_registry_.find(bound_nexus);
    if (it == impl_registry_.end()) return false; // bound names a nexus nothing implements
    return it->second.count(type_name) > 0;
}

// ── Pass 1: declaration collection ────────────────────────────────
void SemanticAnalyzer::collect_declarations(const Program& prog) {
    for (auto& n : prog) collect_one_declaration(n);
}

void SemanticAnalyzer::collect_one_declaration(const ASTNodePtr& n) {
    if (!n) return;

    // Realm-qualified declaration name (`Geo::make`, `Geo::Vec2`):
    // duplicate detection and registration key on the qualified
    // name, so two realms may each declare a member with the same
    // name — that collision avoidance is the realm's whole point.
    // A bare alias is also registered (first declaration wins) so
    // unqualified and `use`-brought references keep resolving.
    std::string qprefix;
    for (auto& r : realm_stack_) qprefix += r + "::";
    const std::string qname = qprefix + n->value;
    auto declare_with_alias = [&](const Symbol& sym, const std::string& bare) {
        symtab_.declare(sym);
        // No bare alias for `main`: a realm main
        // (AeonCoreX::Capsid::main) must not collide with the
        // top-level entry point of the same bare name.
        if (!qprefix.empty() && bare != "main" &&
            !symtab_.lookup_local(bare)) {
            Symbol alias = sym;
            alias.name = bare;
            symtab_.declare(alias);
        }
    };

    switch (n->kind) {
        case NodeKind::PulseDecl:
        case NodeKind::AsyncPulseDecl: {
            if (n->value.empty()) break; // anonymous pulse — nothing to register
            if (auto* existing = symtab_.lookup_local(qname)) {
                // A builtin placeholder (seeded by seed_builtins(),
                // identifiable by its line-0 declared_at — no real
                // source location ever has line 0) is not a genuine
                // prior declaration; a real `pulse sqrt(...)` in
                // math.xh providing the actual implementation should
                // silently take over the symbol table entry, not be
                // flagged as redefining something.
                bool existing_is_builtin = (existing->declared_at.line == 0 &&
                                             existing->declared_at.file.empty());
                if (existing->kind == SymbolKind::Function && !existing_is_builtin) {
                    Diagnostic d;
                    d.code = "XP2010";
                    d.severity = Severity::Error;
                    d.message = "the function `" + n->value + "` is defined multiple times";
                    d.span = span_with_extent(n);
                    d.underline_len = (uint32_t)n->value.size();
                    d.has_secondary = true;
                    d.secondary_span = existing->declared_at;
                    d.secondary_label = "previous definition of `" + n->value + "` here";
                    diags_.push_back(std::move(d));
                    break;
                }
            }
            Symbol sym;
            sym.name = qname;
            sym.kind = SymbolKind::Function;
            sym.type = n->extra2.empty() ? "void" : n->extra2;
            // Extent recorded so a later duplicate-definition
            // diagnostic can render this declaration's full
            // multi-line span as its secondary snippet.
            sym.declared_at = span_with_extent(n);
            FunctionSig sig;
            sig.return_type = sym.type;
            sig.is_async = (n->kind == NodeKind::AsyncPulseDecl);
            for (auto& c : n->children) {
                if (c && c->kind == NodeKind::TypeParamDecl) {
                    sig.type_params.push_back({c->value, c->extra});
                } else if (c && c->kind == NodeKind::FieldDecl) {
                    sig.param_types.push_back(c->extra.empty() ? "auto" : c->extra);
                }
            }
            sym.fn_sig = std::move(sig);
            declare_with_alias(sym, n->value);
            // A signature-only pulse whose declaration lives in the
            // ai/solver stdlib module is declared-only: record it so
            // a call site gets XP2072 (see check_call). A user pulse
            // with a body, or from any other file, is never recorded.
            {
                bool has_body = false;
                for (auto& c : n->children)
                    if (c && c->kind == NodeKind::Block) has_body = true;
                const std::string& f = n->span.file;
                auto in_mod = [&](const char* mod) {
                    std::string pat = std::string("library/") + mod + "/";
                    std::string patw = std::string("library\\") + mod + "\\";
                    return f.find(pat) != std::string::npos ||
                           f.find(patw) != std::string::npos;
                };
                if (!has_body && in_mod("ai")) declared_only_fns_[n->value] = "ai";
                else if (!has_body && in_mod("solver")) declared_only_fns_[n->value] = "solver";
            }
            break;
        }

        case NodeKind::ForgeDecl:
        case NodeKind::NexusDecl: {
            if (n->value.empty()) break;
            if (auto* existing = symtab_.lookup_local(qname)) {
                Diagnostic d;
                d.code = "XP2011";
                d.severity = Severity::Error;
                d.message = "the type `" + n->value + "` is defined multiple times";
                d.span = span_with_extent(n);
                d.underline_len = (uint32_t)n->value.size();
                d.has_secondary = true;
                d.secondary_span = existing->declared_at;
                d.secondary_label = "previous definition of `" + n->value + "` here";
                diags_.push_back(std::move(d));
                break;
            }
            Symbol sym;
            sym.name = qname;
            sym.kind = SymbolKind::Type;
            // Extent recorded so a later duplicate-definition
            // diagnostic can render this declaration's full
            // multi-line span as its secondary snippet.
            sym.declared_at = span_with_extent(n);
            for (auto& c : n->children) {
                if (c && c->kind == NodeKind::TypeParamDecl) {
                    sym.type_params.push_back({c->value, c->extra});
                }
            }
            declare_with_alias(sym, n->value);
            break;
        }

        case NodeKind::EnumDecl: {
            if (n->value.empty()) break;
            if (auto* existing = symtab_.lookup_local(qname)) {
                Diagnostic d;
                d.code = "XP2011";
                d.severity = Severity::Error;
                d.message = "the type `" + n->value + "` is defined multiple times";
                d.span = span_with_extent(n);
                d.underline_len = (uint32_t)n->value.size();
                d.has_secondary = true;
                d.secondary_span = existing->declared_at;
                d.secondary_label = "previous definition of `" + n->value + "` here";
                diags_.push_back(std::move(d));
                break;
            }
            Symbol sym;
            sym.name = qname;
            sym.kind = SymbolKind::Enum;
            // Extent recorded so a later duplicate-definition
            // diagnostic can render this declaration's full
            // multi-line span as its secondary snippet.
            sym.declared_at = span_with_extent(n);
            for (auto& c : n->children) {
                if (c && c->kind == NodeKind::TypeParamDecl) {
                    sym.type_params.push_back({c->value, c->extra});
                }
            }
            declare_with_alias(sym, n->value);
            enum_decl_nodes_[qname] = n.get();
            if (enum_decl_nodes_.find(n->value) == enum_decl_nodes_.end())
                enum_decl_nodes_[n->value] = n.get();
            // Each variant's arity/payload-type validation happens at
            // the actual construction site (check_call /
            // check_member, see below) rather than here — collection
            // only needs to make the enum's own name resolvable so
            // `Status.Ok` / `Status.Error(...)` don't fail with
            // "cannot find value `Status`" before ever reaching a
            // variant-specific check.
            break;
        }

        case NodeKind::GlobalDecl:
        case NodeKind::ConstDecl:
        case NodeKind::FluxDecl: {
            if (n->value.empty()) break;
            Symbol sym;
            sym.name = qname;
            sym.kind = SymbolKind::Variable;
            sym.type = n->extra.empty() ? "auto" : n->extra;
            sym.declared_at = n->span;
            sym.is_mutable = (n->kind != NodeKind::ConstDecl); // flux is reactive
                                                                  // but still assignable,
                                                                  // same as a global
            sym.is_global_storage = true; // real file-scope storage on every backend
            declare_with_alias(sym, n->value);
            break;
        }

        case NodeKind::AtomDecl:
        case NodeKind::ShadowDecl: {
            // Top-level atom/shadow (e.g. the stdlib's `atom PI: float
            // = ...`, or a top-level program's `shadow t1 = ...`).
            // Function-body-local atom/shadow are handled later, in
            // check_block, with proper scoping — this collection pass
            // only walks top-level nodes.
            if (n->value.empty()) break;
            Symbol sym;
            sym.name = qname;
            sym.kind = SymbolKind::Variable;
            // An explicit annotation (`atom u: User = ...`) always
            // wins; absent one, fall back to inferring from the
            // initializer expression itself (`atom u = spawn User
            // {...}` — SpawnExpr's own value already carries the
            // concrete type name) rather than defaulting straight to
            // "auto". Without this, every un-annotated spawn'd atom
            // read back as type "auto" everywhere downstream that
            // needs a real type — including generic bound-checking at
            // a call site, which silently skips "auto" arguments
            // rather than false-positive on something it has no type
            // information for.
            if (!n->extra.empty()) {
                sym.type = n->extra;
            } else if (!n->children.empty() && n->children[0] &&
                       n->children[0]->kind == NodeKind::SpawnExpr) {
                sym.type = n->children[0]->value;
            } else if (!n->children.empty() && n->children[0] &&
                       !literal_type_of(*n->children[0]).empty()) {
                sym.type = literal_type_of(*n->children[0]);
            } else {
                sym.type = "auto";
            }
            sym.declared_at = n->span;
            sym.is_mutable = (n->kind == NodeKind::ShadowDecl);
            // A top-level `atom` with a pure-literal initializer is a
            // file-scope constant everywhere; any other top-level
            // atom/shadow is an implicit-main local (dropped when an
            // explicit main exists), so it is NOT global storage.
            // A top-level atom/shadow with a pure-literal initializer
            // and a scalar/str type is a file-scope global on every
            // backend (mutable for shadow); computed/closure/container
            // top-level bindings are implicit-main locals.
            {
                std::string bt = fntype::strip_qualifiers(sym.type);
                bool scalar = bt == "int" || bt == "float" || bt == "bool" ||
                    bt == "str" || bt == "char" || is_numeric_type_name(bt);
                sym.is_global_storage = scalar &&
                    (n->children.empty() || is_pure_literal_expr(n->children[0]));
            }
            declare_with_alias(sym, n->value);
            break;
        }

        case NodeKind::TupleDestructure: {
            // Top-level `atom (lo, hi) = min_max(numbers)` — same
            // registration as check_stmt's TupleDestructure case
            // (see that comment), just at Pass 1 / top-level scope
            // rather than inside a function body. The initializer
            // expression itself isn't checked here (Pass 1 only
            // registers symbols; check_program's statement-level pass
            // checks expressions), only the bound names are declared.
            if (n->children.empty()) break;
            size_t init_idx = n->children.size() - 1;
            for (size_t i = 0; i < init_idx; i++) {
                if (!n->children[i] || n->children[i]->value.empty()) continue;
                Symbol sym;
                sym.name = n->children[i]->value;
                sym.kind = SymbolKind::Variable;
                sym.type = "auto";
                sym.declared_at = n->span;
                sym.is_mutable = (n->value == "shadow");
                symtab_.declare(sym);
            }
            break;
        }

        case NodeKind::ExternDecl: {
            if (n->value.empty()) break;
            Symbol sym;
            sym.name = qname;
            sym.kind = SymbolKind::Function;
            sym.type = n->extra2.empty() ? "void" : n->extra2;
            sym.declared_at = n->span;
            sym.is_used = true; // FFI declarations are rarely "unused" in
                                 // a meaningful sense — they exist to be
                                 // available, not necessarily called from
                                 // every translation unit
            FunctionSig sig;
            sig.return_type = sym.type;
            sig.is_extern = true;
            for (auto& c : n->children) {
                if (c && c->kind == NodeKind::FieldDecl) {
                    sig.param_types.push_back(c->extra.empty() ? "auto" : c->extra);
                }
            }
            sym.fn_sig = std::move(sig);
            symtab_.declare(sym);
            break;
        }

        case NodeKind::Block: {
            // extern "C" { pulse a... pulse b... } block form —
            // unwrap and register each ExternDecl child the same way.
            for (auto& c : n->children) {
                if (c && c->kind == NodeKind::ExternDecl) collect_one_declaration(c);
            }
            break;
        }

        case NodeKind::RealmDecl: {
            // Symbols declared inside a realm are scoped under that
            // realm's namespace at the C++ level (Realm::member), but
            // for this pass's purposes — catching undefined names at
            // the call site — registering them as flat top-level
            // names is a reasonable approximation: XPhage's `use`
            // declarations bring a realm member into unqualified
            // scope, and fully qualified name resolution (Geometry::
            // length_sq) is left to the C++ compiler's own namespace
            // lookup as a deliberate scope limitation of this pass.
            realm_stack_.push_back(n->value);
            for (auto& c : n->children) collect_one_declaration(c);
            realm_stack_.pop_back();
            break;
        }

        default:
            break;
    }
}

// XP2076: the only closure shape with a C ABI is a
// `pulse() -> int` parameter (a refcounted task box). Any other
// closure type in an extern signature — a parameter of another
// shape, a closure nested in a container, or a closure return —
// was a raw backend exception, with a different message per
// backend. Name it at the declaration, once.
void SemanticAnalyzer::check_extern_decl(const ASTNodePtr& n) {
    // XP2077: struct-by-value FFI is supported for a forge whose
    // fields are recursively C-representable (sized integers,
    // int/float/f32, bool, char, raw pointers, nested forges).
    // Anything else in an extern signature -- a str/Vec/Map/Set/
    // enum/closure field, a container or tuple parameter/return --
    // has no C layout the backends could agree on; it used to
    // pass a std::string-bearing C++ struct on the transpiler and
    // segfault on LLVM/native. Name it at the declaration.
    std::function<bool(const std::string&, bool, int)> ffi_ok =
        [&](const std::string& t_in, bool top, int depth) -> bool {
        if (depth > 16) return false;
        std::string t = fntype::strip_qualifiers(t_in);
        static const char* scalars[] = {
            "int", "float", "bool", "char", "void",
            "i8", "i16", "i32", "i64", "isize",
            "u8", "u16", "u32", "u64", "usize", "byte",
            "f32", "f64",
        };
        for (auto* sc : scalars) if (t == sc) return true;
        if (top && t == "str") return true;
        if (!t.empty() && t[0] == '*') return true;
        // Forge (possibly generic): every field must be FFI-safe,
        // with type parameters substituted by the arguments.
        std::string base = t.substr(0, t.find('<'));
        auto fit = forge_fields_.find(base);
        if (fit == forge_fields_.end()) {
            size_t cc = base.rfind("::");
            if (cc != std::string::npos)
                fit = forge_fields_.find(base.substr(cc + 2));
        }
        if (fit == forge_fields_.end() || fit->second.empty()) return false;
        std::vector<std::string> args;
        size_t lt = t.find('<');
        if (lt != std::string::npos && t.back() == '>')
            args = fntype::split_top_level(t.substr(lt + 1, t.size() - lt - 2));
        std::vector<std::string> tparams;
        auto tpit = forge_tparams_.find(base);
        if (tpit != forge_tparams_.end()) tparams = tpit->second;
        for (auto& [fname, ftype] : fit->second) {
            std::string ft = ftype;
            for (size_t i = 0; i < tparams.size() && i < args.size(); i++)
                if (ft == tparams[i]) ft = args[i];
            if (!ffi_ok(ft, false, depth + 1)) return false;
        }
        return true;
    };
    auto check_ffi_type = [&](const std::string& t, const ASTNodePtr& at,
                              const char* what) {
        std::string bare = fntype::strip_qualifiers(t);
        if (fntype::contains_fn_type(bare)) return; // XP2076 below
        if (!ffi_ok(t, true, 0))
            error("XP2077", at->span,
                  "extern pulse `" + n->value + "` has a " + what +
                      " of type `" + t +
                      "`, which has no C ABI layout",
                  (uint32_t)n->value.size(),
                  "struct-by-value FFI needs a forge whose fields are "
                  "recursively sized integers, int/float/f32, bool, "
                  "char, raw pointers or nested forges; pass str/Vec/"
                  "Map/Set/enum values as handles, indices or encoded "
                  "str instead");
    };
    for (auto& c : n->children) {
        if (c && c->kind == NodeKind::FieldDecl && !c->extra.empty())
            check_ffi_type(c->extra, c, "parameter");
    }
    if (!n->extra2.empty()) check_ffi_type(n->extra2, n, "return type");
    for (auto& c : n->children) {
        if (!c || c->kind != NodeKind::FieldDecl || c->extra.empty()) continue;
        validate_type_string(c->extra, c->span, "parameter", true);
        std::string t = fntype::strip_qualifiers(c->extra);
        if (fntype::contains_fn_type(t) && !fntype::is_c_callback_type(t))
            error("XP2076", c->span,
                  "extern pulse `" + n->value +
                      "` takes a closure parameter of type `" + c->extra +
                      "`: only `pulse() -> int` crosses an extern boundary",
                  (uint32_t)c->value.size(),
                  "wrap the work in a `pulse() -> int` closure that "
                  "captures what it needs (the task module's shape), "
                  "or pass plain data across and call back in XPhage");
    }
    if (!n->extra2.empty()) {
        validate_type_string(n->extra2, n->span, "return type", true);
        if (fntype::contains_fn_type(fntype::strip_qualifiers(n->extra2)))
            error("XP2076", n->span,
                  "extern pulse `" + n->value +
                      "` returns a closure: closures have no C ABI return",
                  (uint32_t)n->value.size(),
                  "return plain data, or have the C side call a "
                  "`pulse() -> int` callback parameter instead");
    }
}

// ── Pass 2: body checking ─────────────────────────────────────────
void SemanticAnalyzer::check_program(const Program& prog) {
    for (auto& n : prog) {
        if (!n) continue;
        if (n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl) {
            check_pulse_body(n);
        } else if (n->kind == NodeKind::RealmDecl) {
            realm_depth_++;
            realm_stack_.push_back(n->value);
            check_program(n->children);
            realm_stack_.pop_back();
            realm_depth_--;
        } else if (n->kind == NodeKind::ImplDecl) {
            // Previously fell to the final `else` branch below and
            // was passed to check_stmt as if it were a bare top-level
            // statement — meaningless for a declaration node, and
            // meant every impl method body was completely unchecked
            // (no parameter registration, self included — see
            // check_pulse_body's handling below for what a proper
            // method body check now does — no identifier/call
            // validation, nothing). Each method is checked the same
            // way a standalone pulse's body is, since methods and
            // pulses share the same body-checking needs (parameter
            // scoping, self included since parse_field_decl now
            // parses it as a real FieldDecl parameter).
            check_impl_conformance(n);
            auto saved_tparams = fn_type_params_;
            for (auto& c : n->children)
                if (c && c->kind == NodeKind::TypeParamDecl) fn_type_params_[c->value] = c->extra;
            struct RestoreTP { std::unordered_map<std::string, std::string>& m, saved;
                               ~RestoreTP() { m = saved; } } restore_tp{fn_type_params_, saved_tparams};
            // The receiver's self type is realm-qualified when the
            // impl sits inside a realm and spells the receiver bare:
            // `impl Vec2` inside `realm Physics` is Physics::Vec2,
            // whose fields differ from Geo::Vec2's. Passing the bare
            // name made field checks resolve against the first
            // same-named forge collected (XP2019 on Physics' `z`).
            std::string self_type = n->extra;
            if (!realm_stack_.empty() &&
                self_type.find("::") == std::string::npos &&
                !self_type.empty()) {
                std::string q;
                for (auto& r : realm_stack_) q += r + "::";
                // Generic receiver `Box<T>`: qualify the head only.
                size_t lt = self_type.find('<');
                self_type = q + self_type.substr(0, lt) +
                    (lt == std::string::npos ? "" : self_type.substr(lt));
            }
            for (auto& method : n->children) {
                if (method && method->kind != NodeKind::TypeParamDecl)
                    check_pulse_body(method, self_type);
            }
        } else if (n->kind == NodeKind::EnumDecl) {
            // Payload types are validated (a closure payload is fine;
            // a closure as Map key inside one is not), but variants
            // themselves aren't executable.
            for (auto& v : n->children)
                if (v && v->kind == NodeKind::EnumVariant)
                    for (auto& p : v->children)
                        if (p) validate_type_string(p->extra, p->span, "enum payload");
            continue;
        } else if (n->kind == NodeKind::Block) {
            // extern block — no body to check, but the declared
            // signatures are validated (XP2076).
            for (auto& c : n->children)
                if (c && c->kind == NodeKind::ExternDecl) check_extern_decl(c);
            continue;
        } else if (n->kind == NodeKind::ForgeDecl) {
            for (auto& f : n->children) {
                if (!f || f->kind != NodeKind::FieldDecl) continue;
                validate_type_string(f->extra, f->span, "field");
                // Field defaults ARE checked (they used to be skipped,
                // so a lambda default reached the backends with no
                // signature/capture annotation at all). A default is
                // evaluated at spawn time, not at a lexical site, so
                // its closure may capture globals only.
                if (!f->children.empty() && f->children[0]) {
                    bool saved = in_field_default_;
                    in_field_default_ = true;
                    std::string got = check_expr(f->children[0], f->extra);
                    in_field_default_ = saved;
                    check_assignable(f->extra, got, f->children[0]->span, "field default");
                }
            }
            continue;
        } else if (n->kind == NodeKind::GlobalDecl || n->kind == NodeKind::ConstDecl ||
                   n->kind == NodeKind::FluxDecl) {
            validate_type_string(n->extra, n->span, "global variable");
            // A closure-valued global/const/flux has no consistent
            // storage story across backends yet (the transpiler's
            // global is a std::string, flux is reactive state, const
            // is constexpr). Name it instead of miscompiling it.
            bool closure_valued = fntype::contains_fn_type(n->extra) ||
                (!n->children.empty() && n->children[0] &&
                 n->children[0]->kind == NodeKind::LambdaExpr);
            if (closure_valued) {
                const char* kw = n->kind == NodeKind::GlobalDecl ? "global"
                               : n->kind == NodeKind::ConstDecl  ? "const" : "flux";
                error("XP2063", n->span,
                      std::string("a closure cannot be stored in a `") + kw + "` yet",
                      (uint32_t)n->value.size(),
                      "bind it with `atom`/`shadow` inside a pulse, store it in a forge "
                      "field or a Vec, or use a named pulse");
            }
            continue;
        } else if (n->kind == NodeKind::ExternDecl) {
            check_extern_decl(n);
            continue;
        } else if (n->kind == NodeKind::NexusDecl) {
            // Method signatures are boundaries (top-level borrows
            // are fine), but a stored borrow nested inside one is
            // XP3007 even if no impl ever provides the method.
            // Default-method bodies are checked through impls.
            for (auto& m : n->children) {
                if (!m || (m->kind != NodeKind::MethodDecl &&
                           m->kind != NodeKind::PulseDecl)) continue;
                validate_type_string(m->extra2, m->span, "return type", true);
                for (auto& c : m->children)
                    if (c && c->kind == NodeKind::FieldDecl && c->value != "self")
                        validate_type_string(c->extra, c->span, "parameter", true);
            }
            continue;
        } else if (n->kind == NodeKind::UseDecl ||
                   n->kind == NodeKind::LinkStmt) {
            continue; // declarations already handled in pass 1; nothing
                      // further to check at top level for these kinds
        } else {
            // A bare top-level statement (atom/shadow with an
            // initializer expression, beam, an assignment, etc.) —
            // these run inside the implicit main(), so check them in
            // the top-level scope directly, same as a statement
            // inside any function body.
            check_stmt(n);
        }
    }
}

// ── `?` validation ───────────────────────────────────────────────
namespace {

std::string strip_spaces(const std::string& s) {
    std::string o;
    for (char c : s) if (c != ' ') o += c;
    return o;
}

// "own T" / "ref T" / "mut_ref T" -> "T": qualifiers change how a value
// is passed, not what it is.
std::string strip_qualifiers(std::string t) {
    for (;;) {
        if (t.compare(0, 4, "own ") == 0)          t = t.substr(4);
        else if (t.compare(0, 4, "ref ") == 0)     t = t.substr(4);
        else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
        else break;
    }
    return t;
}





bool is_builtin_scalar(const std::string& t) {
    return t == "int" || t == "float" || t == "str" || t == "bool";
}

} // namespace

SemanticAnalyzer::TryShape SemanticAnalyzer::try_shape_of(const std::string& type_str) const {
    TryShape sh;
    std::string base;
    auto args = split_type_args(strip_spaces(strip_qualifiers(type_str)), base);
    auto it = enum_decl_nodes_.find(base);
    if (it == enum_decl_nodes_.end()) return sh;
    const ASTNode* en = it->second;

    std::vector<std::string> params;
    for (auto& c : en->children)
        if (c && c->kind == NodeKind::TypeParamDecl) params.push_back(c->value);

    const ASTNode *ok = nullptr, *err = nullptr, *some = nullptr, *none = nullptr;
    for (auto& v : en->children) {
        if (!v || v->kind != NodeKind::EnumVariant) continue;
        if (v->value == "Ok")   ok   = v.get();
        if (v->value == "Err")  err  = v.get();
        if (v->value == "Some") some = v.get();
        if (v->value == "None") none = v.get();
    }
    auto payload = [&](const ASTNode* v) {
        std::string ft = strip_spaces(v->children[0] ? v->children[0]->extra : std::string());
        return substitute_type_words(ft, params, args);
    };
    if (ok && err && ok->children.size() == 1 && err->children.size() == 1) {
        sh.kind = TryShape::ResultLike;
        sh.enum_name = base;
        sh.ok_type = payload(ok);
        sh.fail_type = payload(err);
    } else if (some && none && some->children.size() == 1 && none->children.empty()) {
        sh.kind = TryShape::OptionLike;
        sh.enum_name = base;
        sh.ok_type = payload(some);
    }
    return sh;
}

void SemanticAnalyzer::check_propagate(const ASTNodePtr& expr) {
    const uint32_t ulen = 1; // the `?` token itself

    // 1. Must be inside a pulse: `?` returns from the enclosing function.
    if (current_fn_name_.empty()) {
        error("XP2040", expr->span,
              "the `?` operator can only be used inside a pulse",
              ulen,
              std::string("`?` returns early from the enclosing function, so it needs one; "
                          "top-level statements have nothing to return to"));
        return;
    }

    // Inside a lambda whose return type is still being inferred,
    // whether `?` is legal depends on that return type — defer the
    // verdict until check_lambda knows it.
    if (inferring_lambda_ret_ > 0 && current_fn_ret_ == "auto") {
        deferred_propagate_.push_back(expr);
        return;
    }

    // XP3009: `?` returns early from the enclosing pulse; from
    // inside a capsule that return carries an aggregate enum
    // allocated in the arena.
    if (capsule_depth_ > 0 && !current_fn_ret_.empty() &&
        !lys_is_scalar(current_fn_ret_) &&
        qualifier_of(current_fn_ret_) != "ref" &&
        qualifier_of(current_fn_ret_) != "mut_ref")
        capsule_escape_error(expr->span,
            "propagating with `?` from inside a capsule");

    // 2. That pulse must itself return a Result-like / Option-like enum.
    TryShape fn_shape = try_shape_of(current_fn_ret_);
    if (fn_shape.kind == TryShape::NotTry) {
        std::string what = current_fn_ret_.empty()
            ? "returns nothing"
            : "returns `" + current_fn_ret_ + "`";
        error("XP2041", expr->span,
              "the `?` operator can only be used in a pulse that returns Result or Option, "
              "but `" + current_fn_name_ + "` " + what,
              ulen,
              std::string("change the return type to `Result<T, E>` (or `Option<T>`), or handle the "
                          "value with `probe` instead of `?`"));
        return;
    }

    // 3. Work out the operand's static type where this pass can. It only
    //    knows a call's type when the callee is a declared pulse, and an
    //    identifier's when its declaration was annotated; everywhere else
    //    it stays silent (the backends re-check against real types).
    if (expr->children.empty() || !expr->children[0]) return;
    const ASTNodePtr& operand = expr->children[0];
    std::string operand_ty;
    std::vector<std::string> callee_tparams;
    if (operand->kind == NodeKind::CallExpr && !operand->children.empty() && operand->children[0] &&
        operand->children[0]->kind == NodeKind::Identifier) {
        if (auto* sym = symtab_.lookup(operand->children[0]->value)) {
            if (sym->fn_sig) {
                operand_ty = sym->fn_sig->return_type;
                for (auto& tp : sym->fn_sig->type_params) callee_tparams.push_back(tp.name);
            }
        }
    } else if (operand->kind == NodeKind::Identifier) {
        if (auto* sym = symtab_.lookup(operand->value)) operand_ty = sym->type;
    }
    if (operand_ty.empty() || operand_ty == "auto") return;

    TryShape op_shape = try_shape_of(operand_ty);
    if (op_shape.kind == TryShape::NotTry) {
        // Only complain about types we are SURE are not Result/Option: the
        // builtin scalars, and a declared enum that lacks the shape. An
        // unknown/abstract type is left to the backends.
        std::string ob, sink;
        split_type_args(strip_spaces(strip_qualifiers(operand_ty)), ob);
        if (is_builtin_scalar(ob) || (enum_decl_nodes_.count(ob) && !mentions_any(operand_ty, callee_tparams))) {
            error("XP2042", expr->span,
                  "the `?` operator can only be applied to a Result or Option, but this value has type `" +
                  operand_ty + "`",
                  ulen,
                  std::string("`?` unwraps the success value and returns the failure early; "
                              "a plain `" + operand_ty + "` has no failure case"));
        }
        return;
    }

    // 4. Result and Option do not convert into each other.
    if (op_shape.kind != fn_shape.kind) {
        std::string op_word = op_shape.kind == TryShape::ResultLike ? "Result" : "Option";
        std::string fn_word = fn_shape.kind == TryShape::ResultLike ? "Result" : "Option";
        error("XP2043", expr->span,
              "cannot use `?` on `" + operand_ty + "` in a pulse that returns `" + current_fn_ret_ + "`",
              ulen,
              "`?` does not convert between " + op_word + " and " + fn_word +
              "; `probe` on the value and build the " + fn_word + " you want");
        return;
    }

    // 5. Result -> Result: the error type is carried through unchanged
    //    (there is no implicit conversion), so it must match exactly.
    if (op_shape.kind == TryShape::ResultLike) {
        std::vector<std::string> abstract_names = current_fn_tparams_;
        abstract_names.insert(abstract_names.end(), callee_tparams.begin(), callee_tparams.end());
        const std::string a = strip_spaces(op_shape.fail_type), b = strip_spaces(fn_shape.fail_type);
        if (!a.empty() && !b.empty() && a != b &&
            !mentions_any(a, abstract_names) && !mentions_any(b, abstract_names)) {
            error("XP2044", expr->span,
                  "`?` would return error type `" + a + "`, but `" + current_fn_name_ +
                  "` returns error type `" + b + "`",
                  ulen,
                  std::string("there is no automatic error conversion; change one of the error types "
                              "so they match, or `probe` and convert the error yourself"));
        }
    }
}

// `?` inside an f-string interpolation. The parser keeps an f-string as raw
// text (no child nodes), so the analyzer never sees a PropagateExpr there;
// scan the `{...}` segments for a `?` outside string literals instead. This is
// rejected uniformly because backends can only realise it differently: an
// f-string is built inside a helper lambda in the C++ output, where the early
// return `?` performs would leave the lambda rather than the pulse. The
// language's meaning must not depend on the backend, so the fix is to bind
// the value first.
void SemanticAnalyzer::check_fstring_propagate(const ASTNodePtr& expr) {
    const std::string& v = expr->value;
    size_t i = 0;
    while (i < v.size()) {
        if (v[i] != '{') { i++; continue; }
        if (i + 1 < v.size() && v[i + 1] == '{') { i += 2; continue; }   // literal "{{"
        int depth = 1;
        bool in_str = false, has_q = false;
        size_t j = i + 1;
        for (; j < v.size(); j++) {
            char c = v[j];
            if (in_str) {
                if (c == '\\') j++;
                else if (c == '"') in_str = false;
                continue;
            }
            if (c == '"') { in_str = true; continue; }
            if (c == '{') depth++;
            else if (c == '}') { if (--depth == 0) break; }
            else if (c == '?') has_q = true;
        }
        if (has_q) {
            error("XP2045", expr->span,
                  "the `?` operator cannot be used inside an f-string interpolation",
                  1,
                  std::string("bind the value first, then interpolate it: `atom v = expr?` and `{v}`"));
            return;
        }
        i = j + 1;
    }
}

void SemanticAnalyzer::check_pulse_body(const ASTNodePtr& pulse_decl, const std::string& self_type) {
    // Remember which pulse we are inside, for `?` (see check_propagate).
    // Saved/restored because a pulse can be declared inside another
    // pulse's body: `?` in the inner body returns from the INNER pulse.
    const std::string              saved_fn_name    = current_fn_name_;
    const std::string              saved_fn_ret     = current_fn_ret_;
    const std::vector<std::string> saved_fn_tparams = current_fn_tparams_;
    current_fn_name_ = pulse_decl->value.empty() ? std::string("<anonymous>") : pulse_decl->value;
    current_fn_ret_  = pulse_decl->extra2;
    current_fn_tparams_.clear();
    for (auto& c : pulse_decl->children)
        if (c && c->kind == NodeKind::TypeParamDecl) current_fn_tparams_.push_back(c->value);

    // A pulse body is a capture boundary: its locals live here and
    // nowhere else (see Symbol::decl_boundary).
    boundary_stack_.push_back(next_boundary_++);
    return_types_stack_.emplace_back();
    symtab_.push_scope();

    struct RestoreFnTP { std::unordered_map<std::string, std::string>& m, saved;
                         ~RestoreFnTP() { m = saved; } } restore_fn_tp{fn_type_params_, fn_type_params_};
    for (auto& c : pulse_decl->children)
        if (c && c->kind == NodeKind::TypeParamDecl) fn_type_params_[c->value] = c->extra;
    validate_type_string(pulse_decl->extra2, pulse_decl->span, "return type", true);
    for (auto& c : pulse_decl->children)
        if (c && c->kind == NodeKind::TypeParamDecl) check_bound_names(c);

    // Impl methods: `self` is always in scope. Methods written the way
    // the language book writes them (`name() -> str { ... self.x ... }`,
    // no `pulse`, no explicit `self`) carry no `self` parameter node, so
    // declare it here; an explicit `self` parameter is declared below
    // like any other, but typed as the receiver instead of "auto".
    bool has_explicit_self = false;
    for (auto& c : pulse_decl->children)
        if (c && c->kind == NodeKind::FieldDecl && c->value == "self") has_explicit_self = true;
    if (!self_type.empty() && !has_explicit_self && pulse_decl->kind == NodeKind::MethodDecl) {
        Symbol self_sym;
        self_sym.name = "self";
        self_sym.kind = SymbolKind::Variable;
        self_sym.type = self_type;
        self_sym.declared_at = pulse_decl->span;
        self_sym.is_used = true;
        self_sym.is_parameter = true;
        declare_sym(self_sym);
    }

    for (auto& c : pulse_decl->children) {
        if (c && c->kind == NodeKind::FieldDecl && !c->value.empty()) {
            if (c->value != "self") validate_type_string(c->extra, c->span, "parameter", true);
            Symbol sym;
            sym.name = c->value;
            sym.kind = SymbolKind::Variable;
            sym.type = c->extra.empty()
                           ? ((c->value == "self" && !self_type.empty()) ? self_type : std::string("auto"))
                           : c->extra;
            sym.declared_at = c->span;
            sym.is_parameter = true;
            sym.is_used = true; // parameters aren't flagged unused — a
                                 // function signature often needs a
                                 // parameter present even if a
                                 // particular implementation doesn't
                                 // use it (interface consistency)
            declare_sym(sym);
        }
    }

    MovedState pulse_entry = snapshot_moved();
    for (auto& c : pulse_decl->children) {
        if (c && c->kind == NodeKind::Block) check_block(c);
    }
    restore_moved(pulse_entry);

    symtab_.pop_scope();
    boundary_stack_.pop_back();
    return_types_stack_.pop_back();
    current_fn_name_    = saved_fn_name;
    current_fn_ret_     = saved_fn_ret;
    current_fn_tparams_ = saved_fn_tparams;
}

// ── nexus: usable as a bound, not as a type ───────────────────────
void SemanticAnalyzer::check_not_nexus_type(const std::string& type_str, const Span& span,
                                             const char* what) {
    if (type_str.empty() || nexus_nodes_.empty()) return;
    // Scan every word: a nexus can hide inside a composite type
    // (`Vec<Animal>`, `pulse(Animal) -> int`), not just at the head.
    size_t i = 0;
    while (i < type_str.size()) {
        if (!(std::isalnum((unsigned char)type_str[i]) || type_str[i] == '_')) { i++; continue; }
        size_t j = i;
        while (j < type_str.size() &&
               (std::isalnum((unsigned char)type_str[j]) || type_str[j] == '_')) j++;
        std::string word = type_str.substr(i, j - i);
        // A realm-qualified name's last segment is the type; earlier
        // segments are realms, which may share a nexus's name.
        bool realm_segment = j + 1 < type_str.size() && type_str[j] == ':' && type_str[j + 1] == ':';
        if (!realm_segment && nexus_nodes_.count(word)) {
            error("XP2014", span,
                  std::string(what) + " type `" + word + "` is a nexus, not a type",
                  (uint32_t)word.size(),
                  "a nexus is a compile-time contract: write a generic bound instead, "
                  "e.g. `pulse f<T: " + word + ">(x: T)`. Dynamic dispatch through a "
                  "nexus-typed value is not supported");
            return;
        }
        i = j;
    }
}

void SemanticAnalyzer::validate_type_string(const std::string& type_str, const Span& span,
                                            const char* what, bool borrow_boundary) {
    if (type_str.empty()) return;
    check_not_nexus_type(type_str, span, what);
    std::string trimmed = fntype::trim(type_str);
    // XP3007: a borrow cannot be stored. `ref`/`mut_ref` are
    // boundary qualifiers -- they describe how a value crosses a
    // pulse boundary or how a local binding aliases storage -- not
    // a storable type. Stored borrows (forge field, enum payload,
    // global/flux/const, Vec/Map/Set element, tuple element) had
    // no agreed meaning: the C++ backends leaked raw reference /
    // variant errors while LLVM silently stored a pointer, so the
    // same program compiled on one backend and failed on another.
    // Reject the shape once, here, for every backend. `own T` is
    // owned storage and stays legal in stored positions.
    const bool is_borrow = trimmed.compare(0, 4, "ref ") == 0 ||
                           trimmed.compare(0, 8, "mut_ref ") == 0;
    if (is_borrow && !borrow_boundary) {
        error("XP3007", span,
              std::string(what) + " type `" + trimmed +
                  "` stores a borrow: `ref`/`mut_ref` cannot be stored",
              (uint32_t)trimmed.size(),
              "store the owned value instead (`" +
                  fntype::strip_qualifiers(trimmed) +
                  "`, which copies under XPhage value semantics), or "
                  "keep the borrow at a pulse boundary: a `ref` "
                  "parameter, a `ref` return, or a local `ref` binding");
    }
    std::string t = fntype::strip_qualifiers(type_str);
    // A closure has no equality or ordering, so it cannot be a Map
    // key or a Set element — on any backend, ever. Say so here
    // rather than letting each backend improvise.
    std::string base;
    auto args = split_type_args(t, base);
    if (base == "Map" && args.size() == 2 && fntype::contains_fn_type(args[0])) {
        error("XP2064", span,
              "a closure cannot be a Map key: closures have no equality or ordering",
              3, "key the map by an int/str and store the closure as the value: "
                 "`Map<str, pulse(int) -> int>`");
    }
    if (base == "Set" && args.size() == 1 && fntype::contains_fn_type(args[0])) {
        error("XP2064", span,
              "a closure cannot be a Set element: closures have no equality or ordering",
              3, "store closures in a Vec instead: `Vec<pulse(int) -> int>`");
    }
    // XP2074: Map key / Set element types with no sound hash or
    // ordering on every backend. Float keys were a raw backend
    // exception; container keys (Vec/Map/Set) silently hashed by
    // pointer word on the LLVM/native hash tables while the C++
    // backends compared by content — same program, different
    // answer. Name it here, once, for every backend. (Forge/enum/
    // tuple keys of scalar fields are supported; a generic K is
    // the monomorphizer's business.)
    if ((base == "Map" && args.size() == 2) ||
        (base == "Set" && args.size() == 1)) {
        std::string k = fntype::strip_qualifiers(args[0]);
        // Recursive: a forge/enum/tuple key is only as hashable as
        // its fields. A float/container/closure anywhere inside
        // (forge field, enum payload, tuple element, generic
        // argument substituted into one of those) has no sound
        // hash/ordering on every backend — the descriptor tables
        // would hash a container handle by identity while the C++
        // backends compare by content. An unresolved generic
        // parameter is not flagged here; the monomorphizer checks
        // the instantiated type.
        std::function<bool(const std::string&, std::unordered_set<std::string>&)>
        key_bad = [&](const std::string& raw,
                      std::unordered_set<std::string>& visiting) -> bool {
            std::string t = fntype::strip_qualifiers(fntype::trim(raw));
            if (t == "float" || t == "double" || t == "f32" || t == "f64" ||
                t == "void" || fntype::contains_fn_type(t) ||
                t.rfind("*mut", 0) == 0 || t.rfind("*const", 0) == 0)
                return true;
            for (auto& e : tuple_elem_types(t))
                if (key_bad(e, visiting)) return true;
            std::string b;
            auto targs = split_type_args(t, b);
            b = bare_type_name(b);
            if (b == "Vec" || b == "Map" || b == "Set") return true;
            if (!visiting.insert(t).second) return false; // by-value cycle: other checks own it
            bool bad = false;
            if (auto fit = forge_fields_.find(b); fit != forge_fields_.end()) {
                std::vector<std::string> params;
                auto pit = forge_tparams_.find(b);
                if (pit != forge_tparams_.end()) params = pit->second;
                for (auto& f : fit->second)
                    if (key_bad(substitute_type_words(f.second, params, targs),
                                visiting)) { bad = true; break; }
            } else if (auto eit = enum_decl_nodes_.find(b);
                       eit != enum_decl_nodes_.end()) {
                std::vector<std::string> params;
                for (auto& c : eit->second->children)
                    if (c && c->kind == NodeKind::TypeParamDecl)
                        params.push_back(c->value);
                for (auto& v : eit->second->children) {
                    if (!v || v->kind != NodeKind::EnumVariant) continue;
                    for (auto& pay : v->children)
                        if (pay && key_bad(substitute_type_words(
                                               pay->extra, params, targs),
                                           visiting)) { bad = true; break; }
                    if (bad) break;
                }
            }
            visiting.erase(t);
            return bad;
        };
        std::unordered_set<std::string> visiting;
        bool bad = key_bad(k, visiting);
        if (bad && !fntype::contains_fn_type(k)) {
            error("XP2074", span,
                  std::string(base == "Map" ? "Map key type `" : "Set element type `") +
                      k + "` is not supported",
                  (uint32_t)base.size(),
                  "keys/elements are int-family, bool, char, str, or a "
                  "forge/enum/tuple of those (no float, container, or "
                  "closure anywhere inside); key by an int or str "
                  "derived from the value instead");
        }
    }
    // Nested positions are stored positions, except a function
    // type's own parameters/return, which are boundaries again.
    for (auto& a : args) validate_type_string(a, span, "generic argument");
    std::vector<std::string> params;
    std::string ret;
    if (fntype::split_fn_type(t, params, ret)) {
        for (auto& p : params) validate_type_string(p, span, "parameter", true);
        validate_type_string(ret, span, "return type", true);
    }
    for (auto& e : tuple_elem_types(t)) validate_type_string(e, span, "tuple element");
}

} // namespace xphage::sema
