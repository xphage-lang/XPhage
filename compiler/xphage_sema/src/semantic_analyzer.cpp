#include <cctype>
#include "../include/trait_expand.hpp"
#include "../include/semantic_analyzer.hpp"
#include "xphage/fn_type.hpp"
#include <sstream>
#include <unordered_set>
#include <algorithm>
#include <functional>

namespace xphage::sema {

using diag::Diagnostic;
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

// The concrete type of a literal initializer, or "" for anything else.
// A literal's type is not a guess, so an un-annotated declaration
// (`atom s = "abc"`) can be given the real type instead of "auto" —
// downstream checks that key off a known type (e.g. the IndexExpr
// receiver check, XP2059) otherwise never see it.
static std::string literal_type_of(const ASTNode& e) {
    switch (e.kind) {
        case NodeKind::StringLit:
        case NodeKind::FStringLit: return "str";
        case NodeKind::IntLit:     return "int";
        case NodeKind::FloatLit:   return "float";
        case NodeKind::BoolLit:    return "bool";
        case NodeKind::CharLit:    return "char";
        default:                   return "";
    }
}

// Declare a symbol in the current scope, stamping it with the
// function-like boundary it lives in (see Symbol::decl_boundary).
void SemanticAnalyzer::declare_sym(Symbol sym) {
    sym.decl_boundary = current_boundary();
    sym.decl_loop_depth = loop_depth_;
    symtab_.declare(std::move(sym));
}

namespace {

// `Zoo::Lion` -> `Lion`, `Box<int>` -> `Box`, `pulse(int) -> int` -> itself-ish.
std::string bare_type_name(std::string t) {
    t = fntype::strip_qualifiers(t);
    if (fntype::is_fn_type(t)) return t;
    size_t lt = t.find('<');
    if (lt != std::string::npos) t = t.substr(0, lt);
    size_t cc = t.rfind("::");
    if (cc != std::string::npos) t = t.substr(cc + 2);
    return fntype::trim(t);
}

// A top-level atom with a pure-literal initializer is a file-scope
// constant on every backend (the stdlib's `atom PI: float = ...`).
bool is_pure_literal_expr(const ASTNodePtr& e) {
    if (!e) return true;
    switch (e->kind) {
        case NodeKind::IntLit: case NodeKind::FloatLit:
        case NodeKind::BoolLit: case NodeKind::StringLit:
        case NodeKind::CharLit: case NodeKind::NullLit:
            return true;
        case NodeKind::UnaryOp:
            return !e->children.empty() && is_pure_literal_expr(e->children[0]);
        case NodeKind::BinaryOp:
            return e->children.size() == 2 && is_pure_literal_expr(e->children[0]) &&
                   is_pure_literal_expr(e->children[1]);
        default:
            return false;
    }
}

// "(int, str)" -> {"int", "str"}; anything else -> {}.
std::vector<std::string> tuple_elem_types(const std::string& t) {
    std::string s = fntype::strip_qualifiers(t);
    if (s.size() < 2 || s.front() != '(' || s.back() != ')') return {};
    return fntype::split_top_level(s.substr(1, s.size() - 2));
}

bool is_numeric_type_name(const std::string& t) {
    return t == "int" || t == "float" || t == "i8" || t == "i16" || t == "i32" ||
           t == "isize" || t == "u8" || t == "u16" || t == "u32" || t == "u64" ||
           t == "usize" || t == "f32";
}

// Which stdlib module provides a name, by the module's own naming
// convention (json_*, io_*, ... and its public types). Used only to
// make an undefined-name diagnostic actionable: "add ~link \"json\""
// instead of a generic hint. Returns "" when unknown.
std::string stdlib_module_for(const std::string& name) {
    static const std::pair<const char*, const char*> types[] = {
        {"Json", "json"}, {"JsonError", "json"},
        {"Option", "core"}, {"Result", "core"}, {"Ordering", "core"},
        {"IoError", "io"}, {"Rng", "math"}, {"Tensor", "ai"},
        {"TcpStream", "net"}, {"TcpListener", "net"},
        {"UdpSocket", "net"}, {"UdpPacket", "net"},
        {"HttpResponse", "net"}, {"HttpRequest", "net"},
        {"SolveResult", "solver"},
    };
    for (auto& t : types) if (name == t.first) return t.second;
    static const std::pair<const char*, const char*> prefixes[] = {
        {"json_", "json"}, {"jsonx_", "json"},
        {"io_", "io"}, {"iox_", "io"},
        {"os_", "os"}, {"osx_", "os"},
        {"tcp_", "net"}, {"udp_", "net"}, {"netx_", "net"},
        {"dns_", "net"}, {"http_", "net"},
        {"option_", "core"}, {"result_", "core"}, {"cmp_", "core"},
        {"ordering_", "core"}, {"checked_", "core"}, {"fmt_", "core"},
        {"vec_", "collections"}, {"map_", "collections"},
        {"set_", "collections"},
        {"str_", "string"}, {"strx_", "string"}, {"char_", "string"},
        {"rng_", "math"}, {"stat_", "math"}, {"mathx_", "math"},
        {"hash_", "crypt"}, {"aes_", "crypt"}, {"rsa_", "crypt"},
        {"ed25519_", "crypt"}, {"x25519_", "crypt"},
        {"base64_", "crypt"}, {"base32_", "crypt"}, {"hex_", "crypt"},
        {"crypt_", "crypt"}, {"task_", "task"}, {"gfx_", "gfx"},
        {"tensor_", "ai"}, {"nn_", "ai"}, {"loss_", "ai"},
        {"model_", "ai"}, {"llm_", "ai"}, {"vecdb_", "ai"},
        {"robot_", "ai"},
    };
    for (auto& p : prefixes)
        if (name.rfind(p.first, 0) == 0) return p.second;
    return "";
}

} // namespace

// ── Diagnostic helpers ────────────────────────────────────────────
void SemanticAnalyzer::error(const std::string& code, const Span& span,
                              const std::string& msg, uint32_t underline_len,
                              std::optional<std::string> help) {
    // One fault, one diagnostic: the same check can legitimately
    // run at two sites for one construct (a binding annotation
    // and its spawn type both validate `Map<float, int>`).
    for (auto& prev : diags_)
        if (prev.code == code && prev.message == msg &&
            prev.span.file == span.file && prev.span.line == span.line)
            return;
    Diagnostic d;
    d.code = code;
    d.severity = Severity::Error;
    d.message = msg;
    d.span = span;
    d.underline_len = underline_len;
    d.help = help;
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

// ── Ownership teaching checks (Stage 5) ───────────────────────────
// `own T` takes ownership: after `consume(xs)` the caller no longer
// owns `xs`, so using it again is a mistake worth naming (XP3001)
// rather than silently copying. Two borrows of the same variable in
// one call where at least one is mutable (XP3002) and mutation
// through a read-only `ref` parameter (XP3003, checked in
// check_assign/check_call) are the other classic shapes. These are
// linear checks over the statement order the analyzer already
// walks — deliberately not a Rust-style borrow checker, so the
// learning curve stays medium: the diagnostic explains and
// suggests, it does not demand lifetime annotations.
void SemanticAnalyzer::note_value_use(Symbol* sym, const Span& span) {
    if (!sym || sym->kind != SymbolKind::Variable || !sym->moved) return;
    error("XP3001", span,
          "use of moved value `" + sym->name + "`",
          (uint32_t)sym->name.size(),
          "`" + sym->name + "` was moved into an `own` parameter earlier "
          "(line " + std::to_string(sym->moved_at.line) + "), so this pulse no "
          "longer owns it; pass `ref " + fntype::strip_qualifiers(sym->type) +
          "` if the callee only reads it, bind a copy before the call, or "
          "assign a fresh value to `" + sym->name + "` first");
}

SemanticAnalyzer::MovedState SemanticAnalyzer::snapshot_moved() {
    MovedState state;
    symtab_.for_each_visible([&](Symbol* sym) {
        if (sym->kind == SymbolKind::Variable)
            state.push_back({sym, sym->moved, sym->moved_at});
    });
    return state;
}

void SemanticAnalyzer::restore_moved(const MovedState& state) {
    for (auto& e : state) {
        e.sym->moved = e.moved;
        e.sym->moved_at = e.moved_at;
    }
}

// Join branch end-states into the live symbols: moved if moved on
// any path. moved_at keeps the first path that moved it, so the
// XP3001 message still names a real move site.
void SemanticAnalyzer::join_moved(const MovedState& entry,
                                  const std::vector<MovedState>& ends) {
    restore_moved(entry);
    for (auto& end : ends)
        for (auto& e : end)
            if (e.moved && !e.sym->moved) {
                e.sym->moved = true;
                e.sym->moved_at = e.moved_at;
            }
}

void SemanticAnalyzer::apply_call_ownership(
        const std::vector<std::string>& param_types, const ASTNodePtr& call) {
    if (!call) return;
    auto qualifier_of = [](const std::string& t) -> std::string {
        if (t.compare(0, 4, "own ") == 0) return "own";
        if (t.compare(0, 8, "mut_ref ") == 0) return "mut_ref";
        if (t.compare(0, 4, "ref ") == 0) return "ref";
        return "";
    };
    auto is_scalar = [](const std::string& t) {
        std::string b = fntype::strip_qualifiers(t);
        return b == "bool" || b == "char" || b == "void" ||
               is_numeric_type_name(b) || b == "i64" || b == "f64" ||
               b == "double" || b == "byte";
    };
    // XP3002: the same place borrowed twice in one call, with at
    // least one mutable/owning borrow — the two borrows alias, so a
    // write through one is visible through the other mid-call.
    // A "place" is a variable or a field/index path rooted at one
    // (`h.c`, `v[0]`); overlapping paths (`h` and `h.c`) alias too.
    auto place_path = [this](const ASTNodePtr& n, auto&& self) -> std::string {
        if (!n) return "";
        if (n->kind == NodeKind::Identifier) {
            // A binding holding a forwarded ref aliases its origin:
            // `shadow r = ident(xs)` then f(mut_ref xs, ref r) is
            // the same double borrow as f(mut_ref xs, ref xs).
            if (auto* sym = symtab_.lookup(n->value);
                sym && !sym->ref_origin.empty() &&
                sym->ref_origin != "<temporary>")
                return sym->ref_origin;
            return n->value;
        }
        if (n->kind == NodeKind::MemberExpr && !n->children.empty()) {
            std::string base = self(n->children[0], self);
            return base.empty() ? "" : base + "." + n->value;
        }
        if (n->kind == NodeKind::IndexExpr && n->children.size() >= 2) {
            std::string base = self(n->children[0], self);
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
    };
    auto paths_alias = [](const std::string& a, const std::string& b) {
        if (a == b) return true;
        auto is_prefix = [](const std::string& pre, const std::string& full) {
            return full.size() > pre.size() &&
                   full.compare(0, pre.size(), pre) == 0 &&
                   (full[pre.size()] == '.' || full[pre.size()] == '[');
        };
        return is_prefix(a, b) || is_prefix(b, a);
    };
    for (size_t i = 0; i < param_types.size() && i + 1 < call->children.size(); i++) {
        auto& a = call->children[i + 1];
        std::string pa = place_path(a, place_path);
        if (pa.empty()) continue;
        std::string qa = qualifier_of(param_types[i]);
        if (qa.empty()) continue;
        for (size_t j = i + 1; j < param_types.size() && j + 1 < call->children.size(); j++) {
            auto& b = call->children[j + 1];
            std::string pb = place_path(b, place_path);
            if (pb.empty() || !paths_alias(pa, pb)) continue;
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
    // XP3001 setup: passing a local to an `own` parameter moves it.
    // Scalars copy (moving an int is meaningless), globals keep
    // their storage, and a generic `own T` is left alone — T might
    // be a scalar at the call site that matters.
    for (size_t i = 0; i < param_types.size() && i + 1 < call->children.size(); i++) {
        if (qualifier_of(param_types[i]) != "own") continue;
        if (is_scalar(param_types[i])) continue;
        std::string inner = fntype::strip_qualifiers(param_types[i]);
        bool abstract = false;
        for (auto& tp : current_fn_tparams_) if (inner == tp) abstract = true;
        if (abstract) continue;
        auto& a = call->children[i + 1];
        if (!a) continue;
        // XP3006: moving borrowed storage into `own`. The callee
        // owns and frees it; the caller still owns it too.
        if (std::string origin = borrowed_origin_of(a); !origin.empty()) {
            error("XP3006", a->span,
                  "cannot move borrowed value `" + origin +
                      "` into an `own` parameter: this pulse only "
                      "borrows it, so it cannot give ownership away",
                  (uint32_t)origin.size(),
                  "pass `ref " + inner + "` if the callee only reads "
                  "it, or bind a copy first (`shadow copy = " + origin +
                      "`) and move the copy");
            continue;
        }
        if (a->kind != NodeKind::Identifier) continue;
        auto* sym = symtab_.lookup(a->value);
        if (!sym || sym->kind != SymbolKind::Variable) continue;
        if (sym->is_global_storage) continue;
        if (sym->decl_boundary != current_boundary()) continue;
        // XP3004: moving a loop-external value inside a loop —
        // the first iteration moves it, later iterations would
        // use a moved value. A fresh binding inside the loop, or
        // a reassignment before the call each iteration, is fine
        // (reassignment clears `moved`, and the check below only
        // fires while the value is still the outer one).
        if (loop_depth_ > sym->decl_loop_depth && !sym->moved) {
            error("XP3004", a->span,
                  "move of `" + a->value + "` inside a loop: it is declared "
                  "outside the loop, so the next iteration would use a "
                  "moved value",
                  (uint32_t)a->value.size(),
                  "pass `ref " + inner + "` if the callee only reads it, "
                  "bind a copy inside the loop body, or assign a fresh "
                  "value to `" + a->value + "` before the call");
        }
        sym->moved = true;
        sym->moved_at = a->span;
    }
}


// ── XP3005 provenance ─────────────────────────────────────────────
// Which dying storage does this expression borrow, if any? Only
// provable shapes are tracked — anything unprovable returns ""
// (no error) rather than guessing, so valid programs never break:
//   local / by-value-or-own parameter / field-or-element of one
//   spawn temporary
//   binding whose initializer had a provable origin (ref_origin)
//   call returning ref/mut_ref whose ref/mut_ref argument (or, for
//     a method, whose receiver) has a provable origin — the
//     forwarded-ref shape: `return ident(xs)` dangles exactly
//     like `return xs`, and previously aborted at runtime.
// A ref/mut_ref parameter, `self`, and globals borrow storage
// that outlives the call: origin "". This is a provenance check,
// not a lifetime system: refs stored into containers/fields and
// read back, or forwarded through a value-typed binding, lose
// their provenance and are a stated limit (see CHANGELOG).
std::string SemanticAnalyzer::ref_origin_of(const ASTNodePtr& expr) {
    if (!expr) return "";
    auto is_ref_type = [](const std::string& t) {
        return t.compare(0, 4, "ref ") == 0 ||
               t.compare(0, 8, "mut_ref ") == 0;
    };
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
                if (expr->value == "self" || is_ref_type(sym->type))
                    return "";
                return expr->value;
            }
            return expr->value;
        }
        case NodeKind::MemberExpr:
        case NodeKind::IndexExpr:
            return expr->children.empty() ? ""
                                          : ref_origin_of(expr->children[0]);
        case NodeKind::SpawnExpr:
            return "<temporary>";
        case NodeKind::CallExpr: {
            if (expr->children.empty() || !expr->children[0]) return "";
            auto& callee = expr->children[0];
            std::vector<std::string> params;
            std::string ret;
            bool have_sig = false;
            bool method = false;
            if (callee->kind == NodeKind::Identifier) {
                if (auto* sym = symtab_.lookup(callee->value)) {
                    if (sym->fn_sig) {
                        params = sym->fn_sig->param_types;
                        ret = sym->fn_sig->return_type;
                        have_sig = true;
                    } else if (fntype::is_fn_type(sym->type)) {
                        have_sig = fntype::split_fn_type(sym->type, params, ret);
                    }
                }
            } else if (callee->kind == NodeKind::MemberExpr) {
                // Method call: the receiver type is not recorded
                // on the node, so accept a signature only when
                // every impl method of this name agrees it
                // returns a ref; otherwise provenance is
                // unprovable and we stay silent.
                method = true;
                bool any = false, all_ref = true;
                std::string suffix = "::" + callee->value;
                for (auto& [key, info] : method_sigs_) {
                    if (key.size() < suffix.size() ||
                        key.compare(key.size() - suffix.size(),
                                    suffix.size(), suffix) != 0)
                        continue;
                    any = true;
                    if (!is_ref_type(info.sig.return_type)) all_ref = false;
                    else { params = info.sig.param_types; ret = info.sig.return_type; }
                }
                have_sig = any && all_ref;
            }
            if (!have_sig || !is_ref_type(ret)) return "";
            if (method && !callee->children.empty()) {
                std::string o = ref_origin_of(callee->children[0]);
                if (!o.empty()) return o;
            }
            for (size_t i = 0; i < params.size() &&
                               i + 1 < expr->children.size(); i++) {
                if (!is_ref_type(params[i])) continue;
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
// ref-typed bindings carry borrowed provenance.
std::string SemanticAnalyzer::borrowed_origin_of(const ASTNodePtr& expr) {
    if (!expr) return "";
    auto is_ref_type = [](const std::string& t) {
        return t.compare(0, 4, "ref ") == 0 ||
               t.compare(0, 8, "mut_ref ") == 0;
    };
    switch (expr->kind) {
        case NodeKind::Identifier: {
            auto* sym = symtab_.lookup(expr->value);
            if (!sym || sym->kind != SymbolKind::Variable) return "";
            if (!sym->borrowed_origin.empty()) return sym->borrowed_origin;
            if (expr->value == "self" || is_ref_type(sym->type)) {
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
                return expr->value;
            }
            return "";
        }
        case NodeKind::MemberExpr:
        case NodeKind::IndexExpr:
            return expr->children.empty() ? ""
                                          : borrowed_origin_of(expr->children[0]);
        case NodeKind::CallExpr: {
            // A call returning ref/mut_ref borrows whichever
            // ref argument (or method receiver) it forwards.
            if (expr->children.empty() || !expr->children[0]) return "";
            auto& callee = expr->children[0];
            std::vector<std::string> params;
            std::string ret;
            bool have_sig = false;
            bool method = false;
            if (callee->kind == NodeKind::Identifier) {
                if (auto* sym = symtab_.lookup(callee->value)) {
                    if (sym->fn_sig) {
                        params = sym->fn_sig->param_types;
                        ret = sym->fn_sig->return_type;
                        have_sig = true;
                    } else if (fntype::is_fn_type(sym->type)) {
                        have_sig = fntype::split_fn_type(sym->type, params, ret);
                    }
                }
            } else if (callee->kind == NodeKind::MemberExpr) {
                method = true;
                bool any = false, all_ref = true;
                std::string suffix = "::" + callee->value;
                for (auto& [key, info] : method_sigs_) {
                    if (key.size() < suffix.size() ||
                        key.compare(key.size() - suffix.size(),
                                    suffix.size(), suffix) != 0)
                        continue;
                    any = true;
                    if (!is_ref_type(info.sig.return_type)) all_ref = false;
                    else { params = info.sig.param_types; ret = info.sig.return_type; }
                }
                have_sig = any && all_ref;
            }
            if (!have_sig || !is_ref_type(ret)) return "";
            if (method && !callee->children.empty()) {
                std::string o = borrowed_origin_of(callee->children[0]);
                if (!o.empty()) return o;
            }
            for (size_t i = 0; i < params.size() &&
                               i + 1 < expr->children.size(); i++) {
                if (!is_ref_type(params[i])) continue;
                std::string o = borrowed_origin_of(expr->children[i + 1]);
                if (!o.empty()) return o;
            }
            return "";
        }
        default:
            return "";
    }
}

namespace {
// Normal form for signature comparison: whitespace and canonical
// aliases (int/i64, float/f64, byte/u8, string/str) do not differ.
std::string sig_norm_type(const std::string& t) {
    std::string out;
    size_t i = 0;
    while (i < t.size()) {
        size_t j = i;
        while (j < t.size() && (std::isalnum((unsigned char)t[j]) || t[j] == '_')) j++;
        if (j == i) {
            if (t[i] != ' ' && t[i] != '\t') out += t[i];
            i++;
            continue;
        }
        std::string w = t.substr(i, j - i);
        if (w == "i64") w = "int";
        else if (w == "f64") w = "float";
        else if (w == "byte") w = "u8";
        else if (w == "string") w = "str";
        out += w;
        i = j;
    }
    return out;
}
bool pulse_has_body(const ASTNode& n) {
    for (auto& c : n.children)
        if (c && c->kind == NodeKind::Block) return true;
    return false;
}
bool is_pulse_decl(const ASTNodePtr& n) {
    return n && (n->kind == NodeKind::PulseDecl ||
                 n->kind == NodeKind::AsyncPulseDecl) && !n->value.empty();
}
// "" when signature and body agree, else a human-readable mismatch.
std::string signature_mismatch(const ASTNode& sig, const ASTNode& body) {
    if ((sig.kind == NodeKind::AsyncPulseDecl) !=
        (body.kind == NodeKind::AsyncPulseDecl))
        return "one is `async` and the other is not";
    std::string sr = sig.extra2.empty() ? "void" : sig.extra2;
    std::string br = body.extra2.empty() ? "void" : body.extra2;
    if (sig_norm_type(sr) != sig_norm_type(br))
        return "return type `" + sr + "` in the signature, `" + br +
               "` in the definition";
    std::vector<std::pair<std::string, std::string>> stp, btp;
    std::vector<std::string> sp, bp;
    for (auto& c : sig.children) {
        if (!c) continue;
        if (c->kind == NodeKind::TypeParamDecl) stp.push_back({c->value, c->extra});
        else if (c->kind == NodeKind::FieldDecl) sp.push_back(c->extra);
    }
    for (auto& c : body.children) {
        if (!c) continue;
        if (c->kind == NodeKind::TypeParamDecl) btp.push_back({c->value, c->extra});
        else if (c->kind == NodeKind::FieldDecl) bp.push_back(c->extra);
    }
    if (stp.size() != btp.size())
        return "type parameter count differs (" + std::to_string(stp.size()) +
               " in the signature, " + std::to_string(btp.size()) +
               " in the definition)";
    for (size_t i = 0; i < stp.size(); i++)
        if (stp[i].first != btp[i].first ||
            sig_norm_type(stp[i].second) != sig_norm_type(btp[i].second))
            return "type parameter `" + stp[i].first + "` in the signature, `" +
                   btp[i].first + "` in the definition";
    if (sp.size() != bp.size())
        return "parameter count differs (" + std::to_string(sp.size()) +
               " in the signature, " + std::to_string(bp.size()) +
               " in the definition)";
    for (size_t i = 0; i < sp.size(); i++)
        if (sig_norm_type(sp[i]) != sig_norm_type(bp[i]))
            return "parameter " + std::to_string(i + 1) + " is `" + sp[i] +
                   "` in the signature, `" + bp[i] + "` in the definition";
    return "";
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
    next_boundary_ = 1;
    realm_depth_ = 0;
    in_field_default_ = false;
    current_decl_name_.clear();
    return_types_stack_.clear();
    inferring_lambda_ret_ = 0;
    deferred_propagate_.clear();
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
    check_program(prog);

    AnalysisResult result;
    result.diagnostics = diags_;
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
        if (!realm_stack_.empty()) {
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            nexus_nodes_[q + n->value] = n.get();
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
                    d.span = n->span;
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
            sym.declared_at = n->span;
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
                d.span = n->span;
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
            sym.declared_at = n->span;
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
                d.span = n->span;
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
            sym.declared_at = n->span;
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

// Splits "Result<Vec<int>, str>" into base "Result" and top-level
// arguments {"Vec<int>", "str"}, honouring nested angle brackets. A type
// with no <...> yields an empty argument list and base == the whole type.
// The split itself is fntype::split_top_level so a function-type
// argument ("Map<pulse(int) -> int, str>") does not mis-split on the
// `>` of its arrow.
std::vector<std::string> split_type_args(const std::string& s, std::string& base) {
    size_t lt = s.find('<');
    if (lt == std::string::npos || s.empty() || s.back() != '>') { base = s; return {}; }
    base = s.substr(0, lt);
    return fntype::split_top_level(s.substr(lt + 1, s.size() - lt - 2));
}

bool mentions_word(const std::string& hay, const std::string& word) {
    if (word.empty()) return false;
    size_t pos = hay.find(word);
    while (pos != std::string::npos) {
        bool l = pos == 0 || !(std::isalnum((unsigned char)hay[pos - 1]) || hay[pos - 1] == '_');
        size_t e = pos + word.size();
        bool r = e >= hay.size() || !(std::isalnum((unsigned char)hay[e]) || hay[e] == '_');
        if (l && r) return true;
        pos = hay.find(word, pos + 1);
    }
    return false;
}

bool mentions_any(const std::string& hay, const std::vector<std::string>& words) {
    for (auto& w : words) if (mentions_word(hay, w)) return true;
    return false;
}

// Replaces each whole-word occurrence of a type parameter with its argument.
std::string substitute_type_words(std::string t, const std::vector<std::string>& params,
                                  const std::vector<std::string>& args) {
    for (size_t k = 0; k < params.size() && k < args.size(); k++) {
        std::string out;
        size_t i = 0;
        const std::string& p = params[k];
        while (i < t.size()) {
            if (t.compare(i, p.size(), p) == 0 && mentions_word(t.substr(i, p.size()), p) &&
                (i == 0 || !(std::isalnum((unsigned char)t[i - 1]) || t[i - 1] == '_')) &&
                (i + p.size() >= t.size() || !(std::isalnum((unsigned char)t[i + p.size()]) || t[i + p.size()] == '_'))) {
                out += args[k];
                i += p.size();
            } else {
                out += t[i++];
            }
        }
        t = out;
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

    for (auto& c : pulse_decl->children) {
        if (c && c->kind == NodeKind::Block) check_block(c);
    }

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

namespace {
// Comparison normal form: qualifiers and realm prefixes are not
// part of a type's identity here, and spacing never is.
std::string normalize_type(const std::string& t) {
    std::string s = fntype::strip_qualifiers(t);
    std::string out;
    size_t i = 0;
    while (i < s.size()) {
        size_t j = i;
        while (j < s.size() && (std::isalnum((unsigned char)s[j]) || s[j] == '_')) j++;
        if (j > i && j + 1 < s.size() && s[j] == ':' && s[j + 1] == ':') { i = j + 2; continue; }
        if (j == i) { if (s[i] != ' ' && s[i] != '\t') out += s[i]; i++; continue; }
        // Canonical aliases, so Vec<int> and Vec<i64> compare equal.
        std::string word = s.substr(i, j - i);
        if (word == "int") word = "i64";
        else if (word == "float" || word == "double") word = "f64";
        else if (word == "byte") word = "u8";
        else if (word == "string") word = "str";
        out += word;
        i = j;
    }
    return out;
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
                t == "double" || t == "byte")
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
                    check_assignable(stmt->extra, init_type, stmt->children[0]->span,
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
                    // XP3005 provenance: a binding initialised from
                    // a ref to a local (directly or forwarded
                    // through a call) borrows that local.
                    if (!stmt->children.empty() && stmt->children[0] &&
                        (sym.type.compare(0, 4, "ref ") == 0 ||
                         sym.type.compare(0, 8, "mut_ref ") == 0 ||
                         stmt->children[0]->kind == NodeKind::CallExpr)) {
                        sym.ref_origin = ref_origin_of(stmt->children[0]);
                        sym.borrowed_origin =
                            borrowed_origin_of(stmt->children[0]);
                    }
                    // `shadow x: own T = <borrowed>` is the same
                    // move as passing it to an own parameter.
                    if (sym.type.compare(0, 4, "own ") == 0 &&
                        !stmt->children.empty() && stmt->children[0]) {
                        if (std::string origin =
                                borrowed_origin_of(stmt->children[0]);
                            !origin.empty())
                            error("XP3006", stmt->children[0]->span,
                                  "cannot move borrowed value `" + origin +
                                      "` into an `own` binding: this pulse "
                                      "only borrows it, so it cannot take "
                                      "ownership of it",
                                  (uint32_t)origin.size(),
                                  "bind a copy instead (`shadow copy = " +
                                      origin + "`), which this pulse owns");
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
            // (entry state) joins too.
            MovedState entry = snapshot_moved();
            std::vector<MovedState> ends;
            bool has_else = false;
            for (size_t i = 1; i < stmt->children.size(); i++) {
                if (!stmt->children[i]) continue;
                if (stmt->children[i]->kind == NodeKind::ElseStmt)
                    has_else = true;
                restore_moved(entry);
                if (stmt->children[i]->kind == NodeKind::Block)
                    check_block(stmt->children[i]);
                else
                    check_stmt(stmt->children[i]);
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
            if (!stmt->children.empty()) check_expr(stmt->children[0]);
            // The body may run zero or more times: join the entry
            // state with the body-end state (XP3004 separately
            // guards moving a loop-external value inside).
            MovedState entry = snapshot_moved();
            loop_depth_++;
            for (size_t i = 1; i < stmt->children.size(); i++) check_stmt(stmt->children[i]);
            loop_depth_--;
            join_moved(entry, {entry, snapshot_moved()});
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
            {
                std::string base;
                auto args = split_type_args(fntype::strip_qualifiers(iter_type), base);
                if (base == "Vec" && args.size() == 1) var_type = args[0];
                else if (!stmt->children.empty() && stmt->children[0] &&
                         stmt->children[0]->kind == NodeKind::RangeExpr) var_type = "int";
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
                declare_sym(sym);
            }
            loop_depth_++;
            for (size_t i = 1; i < stmt->children.size(); i++) {
                auto& c = stmt->children[i];
                if (c && c->kind == NodeKind::Block) check_block(c);
                else if (c) check_stmt(c);
            }
            loop_depth_--;
            MovedState end = snapshot_moved();
            symtab_.pop_scope();
            join_moved(entry, {entry, end});
            break;
        }

        case NodeKind::ReturnStmt: {
            std::string ret_type = "void";
            if (!stmt->children.empty() && stmt->children[0]) {
                ret_type = check_expr(stmt->children[0], current_fn_ret_);
                if (!current_fn_ret_.empty())
                    check_assignable(current_fn_ret_, ret_type, stmt->children[0]->span,
                                     "return value");
                // XP3005: returning a `ref`/`mut_ref` to storage
                // that dies with this pulse — a local, a by-value
                // parameter copy, a spawn temporary, or any of
                // those forwarded through a call returning a ref
                // (`return ident(xs)`) or through a binding
                // (`shadow r = ident(xs); return r`). A ref rooted
                // at a ref/mut_ref parameter, `self`, or a global
                // is fine — that storage is caller-/process-owned.
                if (current_fn_ret_.compare(0, 4, "own ") == 0) {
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
                }
                bool ref_ret = current_fn_ret_.compare(0, 4, "ref ") == 0 ||
                               current_fn_ret_.compare(0, 8, "mut_ref ") == 0;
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
                std::string t = check_expr(stmt->children[0]);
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

        case NodeKind::YieldStmt:
        case NodeKind::BypassStmt: {
            for (auto& c : stmt->children) check_expr(c);
            break;
        }

        case NodeKind::AbsorbStmt: {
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
            for (auto& c : stmt->children) {
                if (c && c->kind == NodeKind::Block) check_block(c);
                else if (c) check_expr(c);
            }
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
            for (auto& c : stmt->children) {
                if (c && c->kind == NodeKind::Block) check_block(c);
                else if (c) check_expr(c);
            }
            break;
        }

        case NodeKind::VortexStmt: {
            if (!stmt->children.empty() && stmt->children[0] &&
                stmt->children[0]->kind == NodeKind::Block)
                check_block(stmt->children[0]);
            if (stmt->children.size() > 1 && stmt->children[1]) {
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
                if (stmt->children[1]->kind == NodeKind::Block) check_block(stmt->children[1]);
                else check_stmt(stmt->children[1]);
                symtab_.pop_scope();
            }
            break;
        }

        case NodeKind::ScanStmt: {
            if (!stmt->value.empty()) {
                if (auto* sym = symtab_.lookup(stmt->value)) {
                    sym->is_used = true;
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
                            declare_sym(sym);
                        }
                        idx++;
                        if (comma == std::string::npos) break;
                        start = comma + 1;
                    }
                }
                for (auto& c : arm->children) {
                    if (c && c->kind == NodeKind::Block) check_block(c);
                    else if (c) check_expr(c);
                }
                probe_ends.push_back(snapshot_moved());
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
                if (!want.empty())
                    check_assignable(want, got, c->span, "field initializer");
            }
            return expr->value.empty() ? "auto" : expr->value;
        }

        case NodeKind::IndexExpr: {
            std::string rt;
            if (!expr->children.empty() && expr->children[0]) rt = check_expr(expr->children[0]);
            if (expr->children.size() >= 2 && expr->children[1]) check_expr(expr->children[1]);
            std::string base;
            auto args = split_type_args(fntype::strip_qualifiers(rt), base);
            if (base == "Vec" && args.size() == 1) return args[0];
            if (!rt.empty() && rt != "auto")
                error("XP2059", expr->span,
                      "[] indexing is only supported on Vec (use .get(i)); "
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
            std::string obj_type = check_expr(obj);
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
                            check_assignable(ps[0], arg_type, expr->children[0]->span,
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

    error("XP2001", n->span,
          "cannot find value `" + n->value + "` in this scope",
          (uint32_t)n->value.size(), help);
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
            check_assignable(want, got, n->children[i]->span, "argument");
    }
    apply_call_ownership(params, n);
    return ret;
}

namespace {

// Unify a generic parameter pattern against a concrete argument
// type, binding type parameters: T vs int, Vec<T> vs Vec<int>,
// pulse(T) -> T vs pulse(int) -> int, (T, str) vs (int, str).
bool unify_pattern(const std::string& pattern_in, const std::string& concrete_in,
                   const std::vector<std::string>& tparams,
                   std::unordered_map<std::string, std::string>& subst) {
    std::string pattern = fntype::strip_qualifiers(pattern_in);
    std::string concrete = fntype::strip_qualifiers(concrete_in);
    for (auto& tp : tparams) {
        if (pattern == tp) {
            auto it = subst.find(tp);
            if (it == subst.end()) { subst[tp] = concrete; return true; }
            return it->second == concrete;
        }
    }
    std::vector<std::string> pp, cp;
    std::string pr, cr;
    if (fntype::split_fn_type(pattern, pp, pr)) {
        if (!fntype::split_fn_type(concrete, cp, cr)) return false;
        if (pp.size() != cp.size()) return false;
        for (size_t i = 0; i < pp.size(); i++)
            if (!unify_pattern(pp[i], cp[i], tparams, subst)) return false;
        return unify_pattern(pr, cr, tparams, subst);
    }
    auto pe = tuple_elem_types(pattern);
    if (!pe.empty() || pattern == "()") {
        auto ce = tuple_elem_types(concrete);
        if (pe.size() != ce.size()) return false;
        for (size_t i = 0; i < pe.size(); i++)
            if (!unify_pattern(pe[i], ce[i], tparams, subst)) return false;
        return true;
    }
    std::string pbase, cbase;
    auto pargs = split_type_args(pattern, pbase);
    if (pargs.empty()) return normalize_type(pattern) == normalize_type(concrete);
    auto cargs = split_type_args(concrete, cbase);
    if (cargs.empty() || bare_type_name(pbase) != bare_type_name(cbase)) return false;
    if (pargs.size() != cargs.size()) return false;
    for (size_t i = 0; i < pargs.size(); i++)
        if (!unify_pattern(pargs[i], cargs[i], tparams, subst)) return false;
    return true;
}

} // namespace

std::string SemanticAnalyzer::check_call(const ASTNodePtr& n, const std::string& expected) {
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
                    if (!want.empty())
                        check_assignable(want, got, n->children[i]->span, "argument");
                }
                if (bare_type_name(ebase) == obj->value && !expected.empty()) return expected;
                return obj->value;
            }
        }

        std::string obj_type = check_expr(obj);
        std::string base;
        auto targs = split_type_args(fntype::strip_qualifiers(obj_type), base);
        std::string bare = bare_type_name(base);

        // XP3003: a mutating builtin method on a read-only `ref`
        // receiver (`v.push(x)` where v: ref Vec<int>), including
        // through a field/index chain rooted at a `ref` parameter
        // (`p.v.push(x)` where p: ref P) -- that shape used to fall
        // through to a raw C++ const error on the C++ backends.
        {
            const ASTNode* root = obj.get();
            while (root && (root->kind == NodeKind::MemberExpr ||
                            root->kind == NodeKind::IndexExpr) &&
                   !root->children.empty() && root->children[0])
                root = root->children[0].get();
            bool ref_rooted = obj_type.compare(0, 4, "ref ") == 0;
            std::string root_name = obj->value;
            std::string root_type = obj_type;
            if (!ref_rooted && root && root->kind == NodeKind::Identifier) {
                if (auto* rsym = symtab_.lookup(root->value);
                    rsym && rsym->type.compare(0, 4, "ref ") == 0) {
                    ref_rooted = true;
                    root_name = root->value;
                    root_type = rsym->type;
                }
            }
            if (ref_rooted) {
            static const std::unordered_set<std::string> mutating = {
                "push", "pop", "set", "clear", "remove", "remove_at",
                "add", "insert", "sort", "reverse",
            };
            if (mutating.count(callee->value)) {
                error("XP3003", callee->span,
                      "cannot call mutating method `" + callee->value +
                          "` through `" + root_name +
                          "`, as it is a read-only `ref` parameter",
                      (uint32_t)callee->value.size(),
                      "declare the parameter `mut_ref " +
                          fntype::strip_qualifiers(root_type) +
                          "` if this pulse should change the caller's value");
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
                if (!want.empty())
                    check_assignable(want, got, n->children[i]->span, "argument");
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
                    {"first",0},{"last",0}};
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
                if (m == "push" || m == "clear") return "void";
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
            for (size_t i = 1; i < n->children.size(); i++) {
                std::string want = i - 1 < sig.param_types.size()
                    ? substitute_type_words(sig.param_types[i - 1],
                                            mit->second.type_params, targs)
                    : "";
                std::string got = check_expr(n->children[i], want);
                if (!want.empty())
                    check_assignable(want, got, n->children[i]->span, "argument");
            }
            apply_call_ownership(sig.param_types, n);
            return substitute_type_words(sig.return_type, mit->second.type_params, targs);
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
                        if (!want.empty())
                            check_assignable(want, got, n->children[i]->span,
                                             "argument");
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
            for (size_t i = 1; i < n->children.size(); i++) {
                std::string want = i - 1 < sig->param_types.size() ? sig->param_types[i - 1] : "";
                std::string got = check_expr(n->children[i], want);
                if (!want.empty())
                    check_assignable(want, got, n->children[i]->span, "argument");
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
              (uint32_t)callee->value.size(), help);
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
                check_assignable(want, got, n->children[i + 1]->span, "argument");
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
        std::string got = check_expr(n->children[i + 1], want);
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
    apply_call_ownership(sig.param_types, n);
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
    // XP3003: mutation through a read-only `ref` parameter — a field
    // or index assignment whose root is a `ref` binding. This used
    // to be a raw C++ const error on the transpiler and silently
    // mutate (or mutate a copy) on LLVM.
    {
        const ASTNode* root = target.get();
        while (root && (root->kind == NodeKind::MemberExpr ||
                        root->kind == NodeKind::IndexExpr) &&
               !root->children.empty() && root->children[0])
            root = root->children[0].get();
        if (root && root->kind == NodeKind::Identifier && root != target.get()) {
            if (auto* rsym = symtab_.lookup(root->value);
                rsym && rsym->type.compare(0, 4, "ref ") == 0) {
                error("XP3003", target->span,
                      "cannot assign through `" + root->value +
                          "`, as it is a read-only `ref` parameter",
                      (uint32_t)root->value.size(),
                      "declare the parameter `mut_ref " +
                          fntype::strip_qualifiers(rsym->type) +
                          "` if this pulse should change the caller's value");
            }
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
        if (sym->type.compare(0, 4, "ref ") == 0) {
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
        target_type = check_expr(target);
        target_known = target_type != "auto";
    }
    if (compound && fntype::is_fn_type(target_type))
        error("XP2064", n->span,
              "operator `" + n->value + "` is not defined for a closure",
              1, "assign a new closure with `=` instead");
    std::string got = check_expr(n->children[1], compound ? "" : target_type);
    if (!compound && target_known)
        check_assignable(target_type, got, n->children[1]->span, "assignment");
    // A plain reassignment gives a moved `shadow` a fresh value,
    // and re-roots its ref provenance at the new value.
    if (!compound && target && target->kind == NodeKind::Identifier) {
        if (auto* sym = symtab_.lookup(target->value)) {
            sym->moved = false;
            sym->ref_origin = ref_origin_of(n->children[1]);
            sym->borrowed_origin =
                (sym->type.compare(0, 4, "ref ") == 0 ||
                 sym->type.compare(0, 8, "mut_ref ") == 0 ||
                 n->children[1]->kind == NodeKind::CallExpr)
                    ? borrowed_origin_of(n->children[1]) : std::string();
            if (sym->type.compare(0, 4, "own ") == 0) {
                if (std::string origin = borrowed_origin_of(n->children[1]);
                    !origin.empty())
                    error("XP3006", n->children[1]->span,
                          "cannot move borrowed value `" + origin +
                              "` into an `own` binding: this pulse only "
                              "borrows it, so it cannot take ownership "
                              "of it",
                          (uint32_t)origin.size(),
                          "assign a copy instead, which this pulse owns");
            }
            // Storing a ref to a local into a global escapes the
            // pulse exactly like returning it (XP3005).
            if (sym->is_global_storage && !sym->ref_origin.empty() &&
                (sym->type.compare(0, 4, "ref ") == 0 ||
                 sym->type.compare(0, 8, "mut_ref ") == 0))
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
    std::string rt = check_expr(n->children[1]);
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
            if (n->children.size() > 1) {
                scopes.emplace_back();
                if (!n->value.empty()) scopes.back().insert(n->value);
                collect_free_vars(n->children[1], scopes, out, seen);
                scopes.pop_back();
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
    if (expr->children.empty()) return "auto";
    std::vector<ASTNodePtr> params(expr->children.begin(), expr->children.end() - 1);
    ASTNodePtr body = expr->children.back();

    std::vector<std::string> expected_params;
    std::string expected_ret;
    bool has_expected_fn = fntype::split_fn_type(expected, expected_params, expected_ret);
    if (!expected.empty() && expected != "auto" && !has_expected_fn &&
        !mentions_any(expected, current_fn_tparams_)) {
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
            check_assignable(expected_params[i], p->extra, p->span, "closure parameter");
        }
        validate_type_string(t, p->span, "parameter", true);
        p->extra = t;
        param_types.push_back(t);
    }

    // Return type: annotation, else expected, else inferred.
    std::string ret = expr->extra2;
    if (ret.empty() && has_expected_fn && expected_ret != "auto") ret = expected_ret;
    const bool infer_ret = ret.empty();
    if (!expr->extra2.empty() && has_expected_fn && expected_ret != "auto")
        check_assignable(expected_ret, expr->extra2, expr->span, "closure return type");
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
    size_t deferred_before = deferred_propagate_.size();
    if (infer_ret) inferring_lambda_ret_++;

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
            check_assignable(ret, body_type, body->span, "closure return value");
        }
    }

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
        captures.push_back({name, sym->type});
    }

    symtab_.pop_scope();
    current_fn_name_ = saved_name;
    current_fn_ret_ = saved_ret;
    lambda_depth_--;
    current_decl_name_ = saved_decl;

    expr->extra2 = ret;
    std::string fn_type = fntype::make_fn_type(param_types, ret);
    expr->attrs["fn_type"] = fn_type;
    expr->attrs["captures"] = fntype::encode_captures(captures);
    return fn_type;
}

} // namespace xphage::sema
