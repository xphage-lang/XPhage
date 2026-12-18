#include <cctype>
#include <climits>
#include "../include/trait_expand.hpp"
#include "../include/semantic_analyzer.hpp"
#include "xphage/fn_type.hpp"
#include <sstream>
#include <unordered_set>
#include <algorithm>
#include <functional>
#include <fstream>

namespace xphage::sema {

using diag::Diagnostic;

// True for .../library/<mod>/<mod>.xh — the trusted stdlib
// modules, the one foreign origin the merged AST can see
// (span.file). The trust-zone analysis keys on the same mark.
static bool is_stdlib_module_path(const std::string& p) {
    std::string s = p;
    for (auto& c : s) if (c == '\\') c = '/';
    auto pos = s.rfind("/library/");
    if (pos == std::string::npos) return false;
    std::string rest = s.substr(pos + 9);
    auto slash = rest.find('/');
    if (slash == std::string::npos) return false;
    return rest == rest.substr(0, slash) + "/" +
                       rest.substr(0, slash) + ".xh";
}

// Package identity from an `xpm.toml` manifest: the
// [package] repository (or publisher) plus name and
// version. Identity is the manifest triple, not the
// checkout directory: two copies of the same package
// version are one owner wherever they sit, while the
// same name at two versions — or under two publishers
// — is two owners, so a versioned duplicate cannot
// implement the other copy's nexus. Returns "" when
// the manifest does not carry a full identity, and
// the caller falls back to the directory.
static std::string manifest_identity(
        const std::string& manifest_path) {
    std::ifstream manifest(manifest_path);
    if (!manifest.good()) return "";
    std::string name, version, repository, publisher;
    bool in_package = false;
    std::string line;
    auto trim = [](std::string t) {
        size_t b = t.find_first_not_of(" \t\r\n");
        if (b == std::string::npos) return std::string();
        size_t e = t.find_last_not_of(" \t\r\n");
        return t.substr(b, e - b + 1);
    };
    while (std::getline(manifest, line)) {
        std::string t = trim(line);
        if (t.empty() || t[0] == '#') continue;
        if (t[0] == '[') {
            in_package = (t == "[package]");
            continue;
        }
        if (!in_package) continue;
        size_t eq = t.find('=');
        if (eq == std::string::npos) continue;
        std::string key = trim(t.substr(0, eq));
        std::string value = trim(t.substr(eq + 1));
        if (value.size() < 2 || value.front() != '"')
            continue;
        size_t close = value.find('"', 1);
        if (close == std::string::npos) continue;
        value = value.substr(1, close - 1);
        if (key == "name") name = value;
        else if (key == "version") version = value;
        else if (key == "repository") repository = value;
        else if (key == "publisher") publisher = value;
    }
    const std::string& owner =
        !repository.empty() ? repository : publisher;
    if (owner.empty() || name.empty() || version.empty())
        return "";
    return "pkg:" + owner + "|" + name + "@" + version;
}

// Package origin of a source file: "stdlib" for stdlib
// modules, else the manifest identity of the nearest
// ancestor `xpm.toml` (falling back to that ancestor
// directory when the manifest carries no full
// identity), else "" (unknown). This is the
// dependency-package boundary the orphan rule needs:
// files from another package are foreign even though
// the merged AST has no package field of its own, and
// a `use`/re-export path never rewrites the declaring
// package's origin.
static std::string package_origin(const std::string& p) {
    if (is_stdlib_module_path(p)) return "stdlib";
    std::string s = p;
    for (auto& c : s) if (c == '\\') c = '/';
    size_t slash = s.rfind('/');
    if (slash == std::string::npos) return "";
    std::string dir = s.substr(0, slash);
    while (!dir.empty()) {
        std::ifstream manifest(dir + "/xpm.toml");
        if (manifest.good()) {
            std::string identity =
                manifest_identity(dir + "/xpm.toml");
            return identity.empty() ? dir : identity;
        }
        size_t up = dir.rfind('/');
        if (up == std::string::npos) break;
        if (up == 0) {
            std::ifstream root_manifest("/xpm.toml");
            if (root_manifest.good()) {
                std::string identity =
                    manifest_identity("/xpm.toml");
                return identity.empty() ? "/" : identity;
            }
            break;
        }
        dir = dir.substr(0, up);
    }
    return "";
}
// Receiver type pattern for the coherence overlap check:
// a head name (realm-qualified) applied to argument
// patterns. A bare head naming one of the impl's type
// parameters unifies with any type; constructors unify
// componentwise. Unparseable receivers (tuple, ref
// forms) fall back to exact written-form comparison.
struct RecvPat {
    std::string head;
    std::vector<RecvPat> args;
    bool ok = false;
};

static RecvPat parse_recv_pat(const std::string& s,
                              size_t& pos) {
    RecvPat out;
    auto skip = [&]() {
        while (pos < s.size() &&
               std::isspace((unsigned char)s[pos])) pos++;
    };
    skip();
    size_t start = pos;
    while (pos < s.size() &&
           (std::isalnum((unsigned char)s[pos]) ||
            s[pos] == '_' || s[pos] == ':')) pos++;
    if (pos == start) return out;
    out.head = s.substr(start, pos - start);
    skip();
    if (pos < s.size() && s[pos] == '<') {
        pos++;
        while (true) {
            RecvPat arg = parse_recv_pat(s, pos);
            if (!arg.ok) return RecvPat{};
            out.args.push_back(std::move(arg));
            skip();
            if (pos < s.size() && s[pos] == ',') {
                pos++;
                continue;
            }
            if (pos < s.size() && s[pos] == '>') {
                pos++;
                break;
            }
            return RecvPat{};
        }
    }
    out.ok = true;
    return out;
}

static bool recv_pats_overlap(
        const RecvPat& a,
        const std::vector<std::string>& params_a,
        const RecvPat& b,
        const std::vector<std::string>& params_b) {
    auto is_param = [](const RecvPat& p,
                       const std::vector<std::string>& ps) {
        return p.args.empty() &&
               std::find(ps.begin(), ps.end(), p.head) !=
                   ps.end();
    };
    if (is_param(a, params_a) || is_param(b, params_b))
        return true;
    if (a.head != b.head || a.args.size() != b.args.size())
        return false;
    for (size_t i = 0; i < a.args.size(); i++)
        if (!recv_pats_overlap(a.args[i], params_a,
                               b.args[i], params_b))
            return false;
    return true;
}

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
    sym.capsule_depth = capsule_depth_;
    note_alloc_binding(sym);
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

std::vector<std::string> split_type_args(const std::string& s, std::string& base);
std::string substitute_type_words(std::string t,
                                  const std::vector<std::string>& params,
                                  const std::vector<std::string>& args);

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
                              std::optional<std::string> help,
                              std::optional<Span> secondary,
                              const std::string& secondary_label) {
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

bool lys_is_scalar(const std::string& t) {
    std::string b = fntype::strip_qualifiers(t);
    return b == "bool" || b == "char" || b == "void" ||
           is_numeric_type_name(b) || b == "i64" || b == "f64" ||
           b == "double" || b == "byte";
}

bool lys_paths_alias(const std::string& a, const std::string& b) {
    if (a.empty() || b.empty()) return false;
    if (a == b) return true;
    auto is_prefix = [](const std::string& pre, const std::string& full) {
        return full.size() > pre.size() &&
               full.compare(0, pre.size(), pre) == 0 &&
               (full[pre.size()] == '.' || full[pre.size()] == '[');
    };
    return is_prefix(a, b) || is_prefix(b, a);
}

std::string lys_place_root(const std::string& place) {
    size_t cut = place.find_first_of(".[");
    return cut == std::string::npos ? place : place.substr(0, cut);
}

bool lys_contains_index(const ASTNodePtr& n) {
    if (!n) return false;
    if (n->kind == NodeKind::IndexExpr) return true;
    if (n->kind == NodeKind::MemberExpr && !n->children.empty())
        return lys_contains_index(n->children[0]);
    return false;
}

const std::unordered_set<std::string>& lys_mutating_methods() {
    static const std::unordered_set<std::string> mutating = {
        "push", "pop", "set", "clear", "remove", "remove_at", "reserve",
        "add", "insert", "sort", "reverse",
    };
    return mutating;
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

// ── Lysogen summaries ─────────────────────────────────────────────
// Computed from pulse/method bodies before body checking, by
// fixpoint iteration over the whole program (summaries only grow,
// so recursion and mutual recursion converge). The walker is
// purely syntactic over the AST plus the declaration tables: it
// emits no diagnostics and touches no moved state. It records
// return-borrow sources, parameter mutation/escape/move, method
// self-mutation, and a thread-share class for Echo (recorded
// only in Phase 1; structured-concurrency checking is a later
// phase, so no new error is raised from thread_share).
namespace {

struct LysSources {
    std::set<int> params;
    std::set<int> value_params; // by-value/own param copies
    bool self = false;
    bool global = false;
    bool local = false;
    bool unknown = false;
    void merge(const LysSources& o) {
        params.insert(o.params.begin(), o.params.end());
        value_params.insert(o.value_params.begin(), o.value_params.end());
        self = self || o.self;
        global = global || o.global;
        local = local || o.local;
        unknown = unknown || o.unknown;
    }
    bool empty() const {
        return params.empty() && !self && !global && !local && !unknown;
    }
};

struct LysBinding {
    enum Kind { Param, Self, Global, Local, Borrow } kind = Local;
    int param_idx = -1;
    std::string type;
    LysSources sources; // for Borrow bindings
    // Region sources of a by-value local's initializer, so a
    // returned local keeps the region it was built from
    // (`shadow w = v` returns in v's region, not the caller's).
    LysSources value_sources;
    // Let-bound lambda literal for region-summary inference;
    // cleared on reassignment.
    ASTNodePtr lambda;
    // Closure-typed fields initialised from a visible
    // lambda (spawn literal, a let-bound lambda, another
    // field, or a maker's closure return summary), by
    // field name; a field reassignment erases its entry,
    // a whole-binding reassignment clears the map. This
    // is what lets `return h.score` carry the field
    // closure's summary across the return boundary —
    // closures and records are both region values
    // (Tofte & Talpin, POPL 1994).
    std::map<std::string, ASTNodePtr> field_lambdas;
    // Closure field of a parameter this binding holds
    // (`shadow f = h.score`, `h` a parameter): parameter
    // index + field name, -1 when none. Cleared with the
    // lambda summary on reassignment.
    int param_field_param = -1;
    std::string param_field_name;
    // Closure field of `self` this binding holds
    // (`shadow f = self.score` in a method); empty when
    // none. Cleared with the lambda summary on
    // reassignment.
    std::string self_field_name;
    // Returned-receiver source this binding holds:
    // -1 = self, >= 0 = parameter index, -2 = none.
    // Cleared on reassignment like the lambda summary.
    int receiver_source = -2;
};

struct LysDecl {
    ASTNodePtr node;
    std::string key;       // pulse_summaries_ key
    std::string alias_key; // bare-name key (first declaration wins)
    std::string method_key; // method_sigs_ key, when a method/assoc
    std::string realm_prefix;
    bool is_method = false;
};

template <typename Summary>
bool lys_summary_equal(const Summary& a, const Summary& b) {
    return a.known == b.known && a.returns_borrow == b.returns_borrow &&
           a.return_param_sources == b.return_param_sources &&
           a.return_self == b.return_self &&
           a.return_global == b.return_global &&
           a.return_local == b.return_local &&
           a.return_unknown == b.return_unknown &&
           a.mutates_params == b.mutates_params &&
           a.escapes_params == b.escapes_params &&
           a.stores_params == b.stores_params &&
           a.moves_params == b.moves_params &&
           a.mutates_self == b.mutates_self &&
           a.thread_share == b.thread_share &&
           a.allocates_aggregate == b.allocates_aggregate &&
           a.calls_unknown == b.calls_unknown &&
           a.stores_self == b.stores_self &&
           a.stores_params_into == b.stores_params_into &&
           a.stores_params_via_closure ==
               b.stores_params_via_closure &&
           a.return_lambda == b.return_lambda &&
           a.return_lambda_unknown ==
               b.return_lambda_unknown &&
           a.return_param_field_param ==
               b.return_param_field_param &&
           a.return_param_field_name ==
               b.return_param_field_name &&
           a.return_self_field_name ==
               b.return_self_field_name &&
           a.return_receiver == b.return_receiver &&
           a.return_receiver_unknown ==
               b.return_receiver_unknown &&
           a.return_region_caller == b.return_region_caller &&
           a.return_region_params == b.return_region_params &&
           a.return_region_self == b.return_region_self &&
           a.return_region_global == b.return_region_global &&
           a.return_region_unknown == b.return_region_unknown &&
           a.param_types == b.param_types &&
           a.return_type == b.return_type;
}

// Field path of a member chain rooted at an identifier,
// any number of segments (`h.score`, `o.inner.score`,
// `w.outer.inner.handler.score`): {root name, dotted
// path}, {"", ""} for any other shape. Field summaries
// key on this path, so a closure field at any depth
// carries its summary exactly like a direct field.
std::pair<std::string, std::string>
lys_member_path(const ASTNodePtr& e) {
    if (!e || e->kind != NodeKind::MemberExpr)
        return {"", ""};
    std::string path;
    ASTNodePtr base = e;
    while (base && base->kind == NodeKind::MemberExpr &&
           !base->children.empty() && base->children[0]) {
        path = path.empty() ? base->value
                            : base->value + "." + path;
        base = base->children[0];
    }
    if (base && base->kind == NodeKind::Identifier)
        return {base->value, path};
    return {"", ""};
}

// Erase a field path and everything under it from a
// field-lambda map: reassigning `o.inner` kills
// `inner.score` too, reassigning `o.inner.score` kills
// only that path.
void lys_erase_field_path(
    std::map<std::string, ASTNodePtr>& m,
    const std::string& path) {
    for (auto it = m.begin(); it != m.end();) {
        if (it->first == path ||
            it->first.rfind(path + ".", 0) == 0)
            it = m.erase(it);
        else
            ++it;
    }
}

} // namespace

void SemanticAnalyzer::compute_summaries(const Program& prog) {
    pulse_summaries_.clear();
    std::vector<LysDecl> decls;
    std::function<void(const ASTNodePtr&, const std::string&)> collect =
        [&](const ASTNodePtr& n, const std::string& realm_prefix) {
            if (!n) return;
            if (n->kind == NodeKind::RealmDecl) {
                std::string q = realm_prefix + n->value + "::";
                for (auto& c : n->children) collect(c, q);
                return;
            }
            if (n->kind == NodeKind::ImplDecl && !n->extra.empty()) {
                std::string recv_full = n->extra.substr(0, n->extra.find('<'));
                if (recv_full.find("::") == std::string::npos &&
                    !realm_prefix.empty())
                    recv_full = realm_prefix + recv_full;
                std::string recv = recv_full;
                size_t cc = recv.rfind("::");
                if (cc != std::string::npos) recv = recv.substr(cc + 2);
                for (auto& m : n->children) {
                    if (!m || (m->kind != NodeKind::PulseDecl &&
                               m->kind != NodeKind::MethodDecl) ||
                        m->value.empty())
                        continue;
                    bool has_self = false;
                    for (auto& c : m->children)
                        if (c && c->kind == NodeKind::FieldDecl &&
                            c->value == "self")
                            has_self = true;
                    LysDecl d;
                    d.node = m;
                    d.key = recv_full + "::" + m->value;
                    d.alias_key = recv + "::" + m->value;
                    d.method_key = d.key;
                    d.realm_prefix = realm_prefix;
                    d.is_method = !(m->kind == NodeKind::PulseDecl && !has_self);
                    decls.push_back(std::move(d));
                }
                return;
            }
            if ((n->kind == NodeKind::PulseDecl ||
                 n->kind == NodeKind::AsyncPulseDecl) && !n->value.empty()) {
                LysDecl d;
                d.node = n;
                d.key = realm_prefix + n->value;
                d.alias_key = n->value;
                d.realm_prefix = realm_prefix;
                decls.push_back(std::move(d));
                return;
            }
            if (n->kind == NodeKind::ExternDecl && !n->value.empty()) {
                PulseSummary sum;
                std::string q = qualifier_of(n->extra2);
                sum.returns_borrow = (q == "ref" || q == "mut_ref");
                sum.return_unknown = sum.returns_borrow;
                // Extern: unknown region boundary by definition.
                sum.calls_unknown = true;
                sum.return_type = n->extra2.empty() ? "void" : n->extra2;
                sum.decl_file = n->span.file;
                for (auto& c : n->children)
                    if (c && c->kind == NodeKind::FieldDecl &&
                        !c->value.empty() && c->value != "self")
                        sum.param_types.push_back(
                            c->extra.empty() ? "auto" : c->extra);
                pulse_summaries_[realm_prefix + n->value] = sum;
                if (!pulse_summaries_.count(n->value))
                    pulse_summaries_[n->value] = sum;
                return;
            }
            if (n->kind == NodeKind::Block) {
                for (auto& c : n->children) collect(c, realm_prefix);
            }
        };
    for (auto& n : prog) collect(n, "");

    // One summary computation for one declaration, reading the
    // current summaries of callees.
    auto compute_one = [&](const LysDecl& decl) -> PulseSummary {
        PulseSummary sum;
        const ASTNodePtr& node = decl.node;
        std::string ret_type = node->extra2.empty() ? "void" : node->extra2;
        std::string rq = qualifier_of(ret_type);
        sum.returns_borrow = (rq == "ref" || rq == "mut_ref");
        sum.return_type = ret_type;
        sum.decl_file = node->span.file;
        bool has_body = false;
        for (auto& c : node->children)
            if (c && c->kind == NodeKind::Block) has_body = true;
        if (!has_body) {
            sum.return_unknown = sum.returns_borrow;
            return sum;
        }
        sum.known = true;

        using Env = std::unordered_map<std::string, LysBinding>;
        Env base_env;
        std::vector<std::pair<std::string, std::string>> params;
        for (auto& c : node->children) {
            if (!c || c->kind != NodeKind::FieldDecl || c->value.empty())
                continue;
            if (c->value == "self") continue;
            params.push_back({c->value, c->extra.empty() ? "auto" : c->extra});
            sum.param_types.push_back(params.back().second);
        }
        for (size_t i = 0; i < params.size(); i++) {
            LysBinding b;
            b.kind = LysBinding::Param;
            b.param_idx = (int)i;
            b.receiver_source = (int)i;
            b.type = params[i].second;
            base_env[params[i].first] = b;
        }
        if (decl.is_method) {
            LysBinding b;
            b.kind = LysBinding::Self;
            b.receiver_source = -1;
            // Receiver type from the method key ("Geo::Vec2::sum").
            std::string mk = decl.method_key;
            size_t cc = mk.rfind("::");
            b.type = cc == std::string::npos ? "auto" : mk.substr(0, cc);
            base_env["self"] = b;
        }

        std::function<const PulseSummary*(const ASTNodePtr&)> callee_summary =
            [&](const ASTNodePtr& callee) -> const PulseSummary* {
            if (!callee) return nullptr;
            if (callee->kind == NodeKind::Identifier) {
                if (!decl.realm_prefix.empty()) {
                    auto it = pulse_summaries_.find(decl.realm_prefix +
                                                    callee->value);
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
            }
            return nullptr;
        };

        std::function<std::string(const ASTNodePtr&, const Env&)> type_of;
        std::function<LysSources(const ASTNodePtr&, const Env&)> classify;
        std::function<void(const ASTNodePtr&, Env&)> walk;

        auto lookup_binding = [&](const Env& env,
                                  const std::string& name) -> const LysBinding* {
            auto it = env.find(name);
            return it == env.end() ? nullptr : &it->second;
        };
        // Visible lambda behind a closure-field read
        // `h.score`, when `h`'s spawn initialised that
        // field from a visible lambda and it was not
        // reassigned since.
        std::function<ASTNodePtr(const ASTNodePtr&,
                                 const Env&)>
            visible_lambda;
        auto field_lambda_of =
            [&](const ASTNodePtr& e, const Env& env)
            -> ASTNodePtr {
            auto [root, path] = lys_member_path(e);
            if (root.empty()) return nullptr;
            const LysBinding* src =
                lookup_binding(env, root);
            if (!src) return nullptr;
            auto fit = src->field_lambdas.find(path);
            return fit == src->field_lambdas.end()
                       ? nullptr
                       : fit->second;
        };
        // Visible lambda at a field path of a spawn
        // literal, navigating nested spawns
        // (`spawn Outer { inner: spawn Handler { ... } }`
        // at path `inner.score`).
        std::function<ASTNodePtr(const ASTNodePtr&,
                                 const std::string&,
                                 const Env&)>
            spawn_field_lambda =
                [&](const ASTNodePtr& spawn,
                    const std::string& path,
                    const Env& env) -> ASTNodePtr {
            if (!spawn ||
                spawn->kind != NodeKind::SpawnExpr)
                return nullptr;
            size_t dot = path.find('.');
            std::string head = path.substr(0, dot);
            for (auto& child : spawn->children) {
                if (!child) continue;
                auto fit = child->attrs.find("field");
                if (fit == child->attrs.end() ||
                    fit->second != head)
                    continue;
                if (dot == std::string::npos)
                    return visible_lambda(child, env);
                return spawn_field_lambda(
                    child, path.substr(dot + 1), env);
            }
            return nullptr;
        };
        // Summary of a call's callee, resolving a method
        // callee through the receiver's type (the same
        // resolution `sig_of` uses) so a method's
        // self-field summary is visible to forwarding.
        auto call_summary =
            [&](const ASTNodePtr& e, const Env& env)
            -> const PulseSummary* {
            if (!e || e->kind != NodeKind::CallExpr ||
                e->children.empty() || !e->children[0])
                return nullptr;
            const ASTNodePtr& callee = e->children[0];
            if (const PulseSummary* cs =
                    callee_summary(callee))
                return cs;
            if (callee->kind == NodeKind::MemberExpr &&
                !callee->children.empty() &&
                callee->children[0]) {
                std::string recv_type =
                    type_of(callee->children[0], env);
                std::string base;
                split_type_args(
                    fntype::strip_qualifiers(recv_type), base);
                std::string bare = bare_type_name(base);
                auto mit = method_sigs_.find(
                    base + "::" + callee->value);
                if (mit == method_sigs_.end())
                    mit = method_sigs_.find(
                        bare + "::" + callee->value);
                if (mit != method_sigs_.end() &&
                    !mit->second.is_assoc)
                    return &mit->second.summary;
            }
            return nullptr;
        };
        // Returned-receiver source of an expression:
        // -1 = self, >= 0 = parameter, -2 = not exactly
        // a supplied value (fresh, mixed, unknown).
        std::function<int(const ASTNodePtr&, const Env&)>
            receiver_source_of =
                [&](const ASTNodePtr& e, const Env& env)
            -> int {
            if (!e) return -2;
            if (e->kind == NodeKind::Identifier) {
                const LysBinding* src =
                    lookup_binding(env, e->value);
                return src ? src->receiver_source : -2;
            }
            if (e->kind == NodeKind::CallExpr &&
                !e->children.empty())
                if (const PulseSummary* cs =
                        call_summary(e, env))
                    if (cs->known &&
                        !cs->return_receiver_unknown &&
                        cs->return_receiver >= -1) {
                        if (cs->return_receiver == -1) {
                            if (e->children[0]->kind ==
                                    NodeKind::MemberExpr &&
                                !e->children[0]->children
                                     .empty())
                                return receiver_source_of(
                                    e->children[0]
                                        ->children[0],
                                    env);
                            return -2;
                        }
                        int pi = cs->return_receiver;
                        if ((size_t)pi + 1 <
                            e->children.size())
                            return receiver_source_of(
                                e->children[pi + 1], env);
                    }
            return -2;
        };
        // Visible lambda behind any closure-valued
        // expression shape the summary tracks: a literal,
        // a let-bound binding, a closure field, or a
        // maker's closure return summary.
        visible_lambda =
            [&](const ASTNodePtr& e, const Env& env)
            -> ASTNodePtr {
            if (!e) return nullptr;
            if (e->kind == NodeKind::LambdaExpr) return e;
            if (e->kind == NodeKind::Identifier) {
                const LysBinding* src =
                    lookup_binding(env, e->value);
                return src ? src->lambda : nullptr;
            }
            if (e->kind == NodeKind::MemberExpr)
                return field_lambda_of(e, env);
            if (e->kind == NodeKind::CallExpr &&
                !e->children.empty())
                if (const PulseSummary* cs =
                        call_summary(e, env))
                    if (cs->known &&
                        !cs->return_lambda_unknown) {
                        if (cs->return_lambda)
                            return cs->return_lambda;
                        // Self-field summary resolved
                        // against the receiver: a binding
                        // whose field lambda is visible, or
                        // a spawn literal.
                        if (!cs->return_self_field_name
                                 .empty() &&
                            e->children[0]->kind ==
                                NodeKind::MemberExpr &&
                            !e->children[0]->children
                                 .empty()) {
                            const ASTNodePtr& recv =
                                e->children[0]->children[0];
                            if (recv &&
                                recv->kind ==
                                    NodeKind::Identifier) {
                                if (const LysBinding* src =
                                        lookup_binding(
                                            env, recv->value)) {
                                    auto fit =
                                        src->field_lambdas.find(
                                            cs->return_self_field_name);
                                    if (fit !=
                                        src->field_lambdas.end())
                                        return fit->second;
                                }
                            } else if (recv &&
                                       recv->kind ==
                                           NodeKind::SpawnExpr) {
                                if (ASTNodePtr lam =
                                        spawn_field_lambda(
                                            recv,
                                            cs->return_self_field_name,
                                            env))
                                    return lam;
                            }
                        }
                        // Parameter-field summary resolved
                        // against the supplied argument: a
                        // binding whose field lambda is
                        // visible, or a spawn literal.
                        int pi = cs->return_param_field_param;
                        if (pi >= 0 &&
                            (size_t)pi + 1 < e->children.size()) {
                            const ASTNodePtr& arg =
                                e->children[pi + 1];
                            if (arg &&
                                arg->kind ==
                                    NodeKind::Identifier) {
                                if (const LysBinding* src =
                                        lookup_binding(
                                            env, arg->value)) {
                                    auto fit =
                                        src->field_lambdas.find(
                                            cs->return_param_field_name);
                                    if (fit !=
                                        src->field_lambdas.end())
                                        return fit->second;
                                }
                            } else if (arg &&
                                       arg->kind ==
                                           NodeKind::SpawnExpr) {
                                if (ASTNodePtr lam =
                                        spawn_field_lambda(
                                            arg,
                                            cs->return_param_field_name,
                                            env))
                                    return lam;
                            }
                        }
                    }
            return nullptr;
        };
        // Parameter-field source of a closure-valued
        // expression: `h.score` with `h` a parameter, a
        // let-bound copy of one, or a call forwarding
        // another pulse's parameter-field summary from a
        // parameter argument. {-1, ""} when none.
        std::function<std::pair<int, std::string>(
            const ASTNodePtr&, const Env&)>
            param_field_source =
                [&](const ASTNodePtr& e, const Env& env)
            -> std::pair<int, std::string> {
            if (!e) return {-1, ""};
            if (e->kind == NodeKind::MemberExpr) {
                auto [root, path] = lys_member_path(e);
                if (!root.empty()) {
                    const LysBinding* src =
                        lookup_binding(env, root);
                    // A parameter itself, or a let-bound
                    // returned receiver of one
                    // (`shadow a = pick(h)`, then
                    // `return a.score`).
                    if (src && src->receiver_source >= 0 &&
                        !src->field_lambdas.count(path))
                        return {src->receiver_source, path};
                    return {-1, ""};
                }
                // Direct returned receiver:
                // `return pick(h).score`.
                if (!e->children.empty() && e->children[0] &&
                    e->children[0]->kind ==
                        NodeKind::CallExpr) {
                    int rs = receiver_source_of(
                        e->children[0], env);
                    if (rs >= 0) return {rs, e->value};
                }
                return {-1, ""};
            }
            if (e->kind == NodeKind::Identifier) {
                const LysBinding* src =
                    lookup_binding(env, e->value);
                if (src && src->param_field_param >= 0)
                    return {src->param_field_param,
                            src->param_field_name};
                return {-1, ""};
            }
            if (e->kind == NodeKind::CallExpr &&
                !e->children.empty())
                if (const PulseSummary* cs =
                        call_summary(e, env))
                    if (cs->known &&
                        !cs->return_lambda_unknown &&
                        cs->return_param_field_param >= 0 &&
                        (size_t)cs->return_param_field_param +
                                1 <
                            e->children.size()) {
                        const ASTNodePtr& arg = e->children
                            [cs->return_param_field_param + 1];
                        if (arg &&
                            arg->kind ==
                                NodeKind::Identifier) {
                            const LysBinding* src =
                                lookup_binding(env,
                                               arg->value);
                            if (src &&
                                src->kind ==
                                    LysBinding::Param &&
                                !src->field_lambdas.count(
                                    cs->return_param_field_name))
                                return {src->param_idx,
                                        cs->return_param_field_name};
                        }
                    } else if (cs->known &&
                               !cs->return_lambda_unknown &&
                               !cs->return_self_field_name
                                    .empty() &&
                               e->children[0]->kind ==
                                   NodeKind::MemberExpr &&
                               !e->children[0]->children
                                    .empty() &&
                               e->children[0]->children[0] &&
                               e->children[0]->children[0]
                                       ->kind ==
                                   NodeKind::Identifier) {
                        // `return h.extract()`: the
                        // method's self-field summary
                        // forwarded from a parameter
                        // receiver is this pulse's
                        // parameter-field summary.
                        const LysBinding* src =
                            lookup_binding(
                                env,
                                e->children[0]->children[0]
                                    ->value);
                        if (src &&
                            src->kind ==
                                LysBinding::Param &&
                            !src->field_lambdas.count(
                                cs->return_self_field_name))
                            return {src->param_idx,
                                    cs->return_self_field_name};
                    }
            return {-1, ""};
        };
        // Self-field source of a closure-valued
        // expression in a method: `self.score`, a let-bound
        // copy of one, or a call forwarding another
        // method's self-field summary on `self`
        // (`return self.extract()`). "" when none.
        std::function<std::string(const ASTNodePtr&,
                                  const Env&)>
            self_field_source =
                [&](const ASTNodePtr& e, const Env& env)
            -> std::string {
            if (!e) return "";
            if (e->kind == NodeKind::MemberExpr) {
                auto [root, path] = lys_member_path(e);
                if (!root.empty()) {
                    const LysBinding* src =
                        lookup_binding(env, root);
                    // `self` itself, or a let-bound
                    // returned receiver of it
                    // (`shadow a = self.me()`, then
                    // `return a.score`).
                    if (src &&
                        src->receiver_source == -1 &&
                        !src->field_lambdas.count(path))
                        return path;
                    return "";
                }
                // Direct returned receiver:
                // `return self.me().score`.
                if (!e->children.empty() && e->children[0] &&
                    e->children[0]->kind ==
                        NodeKind::CallExpr &&
                    receiver_source_of(e->children[0],
                                       env) == -1)
                    return e->value;
                return "";
            }
            if (e->kind == NodeKind::Identifier) {
                const LysBinding* src =
                    lookup_binding(env, e->value);
                return src ? src->self_field_name
                           : std::string("");
            }
            if (e->kind == NodeKind::CallExpr &&
                !e->children.empty())
                if (const PulseSummary* cs =
                        call_summary(e, env))
                    if (cs->known &&
                        !cs->return_lambda_unknown &&
                        !cs->return_self_field_name.empty() &&
                        e->children[0]->kind ==
                            NodeKind::MemberExpr &&
                        !e->children[0]->children.empty() &&
                        e->children[0]->children[0] &&
                        e->children[0]->children[0]->kind ==
                            NodeKind::Identifier) {
                        const LysBinding* src =
                            lookup_binding(
                                env,
                                e->children[0]->children[0]
                                    ->value);
                        if (src &&
                            src->kind == LysBinding::Self &&
                            !src->field_lambdas.count(
                                cs->return_self_field_name))
                            return cs->return_self_field_name;
                    }
            return "";
        };
        // Field lambdas of a spawn literal / copied
        // binding, for a new binding's field map.
        std::function<void(
            const ASTNodePtr&, const std::string&,
            const Env&, std::map<std::string, ASTNodePtr>&)>
            collect_field_lambdas =
                [&](const ASTNodePtr& spawn,
                    const std::string& prefix,
                    const Env& env,
                    std::map<std::string, ASTNodePtr>& out) {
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
                if (ASTNodePtr lam =
                        visible_lambda(child, env))
                    out[path] = lam;
                // One nesting level: `inner.score` beside
                // the direct fields.
                if (prefix.empty() &&
                    child->kind == NodeKind::SpawnExpr)
                    collect_field_lambdas(child, path, env,
                                          out);
            }
        };
        std::function<std::map<std::string, ASTNodePtr>(
            const ASTNodePtr&, const Env&)>
            field_lambdas_of =
            [&](const ASTNodePtr& init, const Env& env)
            -> std::map<std::string, ASTNodePtr> {
            std::map<std::string, ASTNodePtr> out;
            if (!init) return out;
            if (init->kind == NodeKind::SpawnExpr) {
                collect_field_lambdas(init, "", env, out);
            } else if (init->kind ==
                       NodeKind::Identifier) {
                if (const LysBinding* src =
                        lookup_binding(env, init->value))
                    out = src->field_lambdas;
            } else if (init->kind == NodeKind::CallExpr &&
                       !init->children.empty()) {
                // Returned receiver: `shadow a = h.me()` /
                // `shadow b = pick(h)` holds the supplied
                // value, closure fields included, when the
                // supplied value is a binding or a spawn.
                if (const PulseSummary* cs =
                        call_summary(init, env))
                    if (cs->known &&
                        !cs->return_receiver_unknown &&
                        cs->return_receiver >= -1) {
                        ASTNodePtr supplied;
                        if (cs->return_receiver == -1) {
                            if (init->children[0]->kind ==
                                    NodeKind::MemberExpr &&
                                !init->children[0]->children
                                     .empty())
                                supplied = init->children[0]
                                               ->children[0];
                        } else if ((size_t)cs
                                           ->return_receiver +
                                       1 <
                                   init->children.size()) {
                            supplied = init->children
                                [cs->return_receiver + 1];
                        }
                        if (supplied)
                            out = field_lambdas_of(supplied,
                                                   env);
                    }
            }
            return out;
        };
        // A reassignment inside a branch/loop/block may
        // install a different closure on only some paths:
        // after the construct, the pre-construct lambda /
        // field summaries of every assigned root binding
        // no longer apply (the branch environments are
        // copies, so without this kill a return after the
        // join would keep the stale summary). Lambda
        // bodies capture by snapshot and are not scanned.
        auto kill_assigned_summaries =
            [&](const ASTNodePtr& n, Env& env) {
            std::function<void(const ASTNodePtr&)> scan =
                [&](const ASTNodePtr& m) {
                if (!m ||
                    m->kind == NodeKind::LambdaExpr ||
                    m->kind == NodeKind::PulseDecl)
                    return;
                if (m->kind == NodeKind::AssignExpr &&
                    !m->children.empty() && m->children[0]) {
                    const ASTNode* t = m->children[0].get();
                    while (t &&
                           (t->kind ==
                                NodeKind::MemberExpr ||
                            t->kind ==
                                NodeKind::IndexExpr) &&
                           !t->children.empty() &&
                           t->children[0])
                        t = t->children[0].get();
                    if (t && t->kind ==
                                 NodeKind::Identifier) {
                        auto it = env.find(t->value);
                        if (it != env.end()) {
                            it->second.lambda = nullptr;
                            it->second.field_lambdas.clear();
                            it->second.param_field_param = -1;
                            it->second.param_field_name.clear();
                            it->second.self_field_name.clear();
                            it->second.receiver_source = -2;
                        }
                    }
                }
                for (auto& c : m->children) scan(c);
            };
            scan(n);
        };
        auto is_global_name = [&](const std::string& name) {
            auto* sym = symtab_.lookup(name);
            return sym && sym->kind == SymbolKind::Variable &&
                   sym->is_global_storage;
        };
        // Root binding of a place chain, or nullptr.
        std::function<const LysBinding*(const ASTNodePtr&, const Env&)> root_binding =
            [&](const ASTNodePtr& n, const Env& env) -> const LysBinding* {
            if (!n) return nullptr;
            if (n->kind == NodeKind::Identifier)
                return lookup_binding(env, n->value);
            if ((n->kind == NodeKind::MemberExpr ||
                 n->kind == NodeKind::IndexExpr) && !n->children.empty())
                return root_binding(n->children[0], env);
            return nullptr;
        };
        auto root_is_global = [&](const ASTNodePtr& n, const Env& env) {
            const ASTNode* r = n.get();
            while (r && (r->kind == NodeKind::MemberExpr ||
                         r->kind == NodeKind::IndexExpr) &&
                   !r->children.empty() && r->children[0])
                r = r->children[0].get();
            if (!r) return false;
            if (r->kind == NodeKind::PathExpr) return true;
            return r->kind == NodeKind::Identifier &&
                   !lookup_binding(env, r->value) && is_global_name(r->value);
        };

        struct SigInfo {
            bool have = false;
            std::vector<std::string> param_types;
            std::string return_type;
            const PulseSummary* summary = nullptr;
            bool is_method = false;
            bool mutates_self = false;
            bool is_enum_ctor = false;
        };
        std::function<SigInfo(const ASTNodePtr&, const Env&)> sig_of =
            [&](const ASTNodePtr& call, const Env& env) -> SigInfo {
            SigInfo info;
            if (!call || call->children.empty() || !call->children[0])
                return info;
            auto& callee = call->children[0];
            info.summary = callee_summary(callee);
            if (info.summary) info.mutates_self = info.summary->mutates_self;
            if (callee->kind == NodeKind::Identifier) {
                Symbol* sym = nullptr;
                if (!decl.realm_prefix.empty())
                    sym = symtab_.lookup(decl.realm_prefix + callee->value);
                if (!sym) sym = symtab_.lookup(callee->value);
                if (sym && sym->fn_sig) {
                    info.have = true;
                    info.param_types = sym->fn_sig->param_types;
                    info.return_type = sym->fn_sig->return_type;
                } else if (const LysBinding* b = lookup_binding(env, callee->value)) {
                    if (fntype::is_fn_type(b->type))
                        info.have = fntype::split_fn_type(
                            b->type, info.param_types, info.return_type);
                } else if (sym && fntype::is_fn_type(sym->type)) {
                    info.have = fntype::split_fn_type(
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
                    info.have = true;
                    info.param_types = mit->second.sig.param_types;
                    info.return_type = mit->second.sig.return_type;
                    info.summary = &mit->second.summary;
                    return info;
                }
                if (auto* sym = symtab_.lookup(callee->value)
                                    ? symtab_.lookup(callee->value)
                                    : symtab_.lookup(last)) {
                    if (sym->fn_sig) {
                        info.have = true;
                        info.param_types = sym->fn_sig->param_types;
                        info.return_type = sym->fn_sig->return_type;
                        return info;
                    }
                }
                if (cc != std::string::npos) {
                    std::string enum_name = callee->value.substr(0, cc);
                    auto eit = enum_decl_nodes_.find(enum_name);
                    if (eit != enum_decl_nodes_.end()) {
                        info.have = true;
                        info.is_enum_ctor = true;
                        info.return_type = enum_name;
                        for (auto& v : eit->second->children)
                            if (v && v->kind == NodeKind::EnumVariant &&
                                v->value == last)
                                for (auto& p : v->children)
                                    info.param_types.push_back(p ? p->extra : "auto");
                    }
                }
                return info;
            }
            if (callee->kind == NodeKind::MemberExpr &&
                !callee->children.empty()) {
                info.is_method = true;
                auto& obj = callee->children[0];
                if ((obj->kind == NodeKind::Identifier ||
                     obj->kind == NodeKind::PathExpr)) {
                    auto eit = enum_decl_nodes_.find(obj->value);
                    auto* osym = symtab_.lookup(obj->value);
                    if (eit != enum_decl_nodes_.end() &&
                        (!osym || osym->kind == SymbolKind::Enum)) {
                        info.have = true;
                        info.is_method = false;
                        info.is_enum_ctor = true;
                        info.return_type = obj->value;
                        for (auto& v : eit->second->children)
                            if (v && v->kind == NodeKind::EnumVariant &&
                                v->value == callee->value)
                                for (auto& p : v->children)
                                    info.param_types.push_back(p ? p->extra : "auto");
                        return info;
                    }
                }
                std::string recv_type = type_of(obj, env);
                std::string base;
                auto targs = split_type_args(fntype::strip_qualifiers(recv_type), base);
                std::string bare = bare_type_name(base);
                auto mit = method_sigs_.find(base + "::" + callee->value);
                if (mit == method_sigs_.end())
                    mit = method_sigs_.find(bare + "::" + callee->value);
                if (mit != method_sigs_.end() && !mit->second.is_assoc) {
                    info.have = true;
                    info.param_types = mit->second.sig.param_types;
                    for (auto& pt : info.param_types)
                        pt = substitute_type_words(pt, mit->second.type_params, targs);
                    info.return_type = substitute_type_words(
                        mit->second.sig.return_type, mit->second.type_params, targs);
                    info.summary = &mit->second.summary;
                    info.mutates_self = mit->second.summary.mutates_self;
                    return info;
                }
                const std::string& m = callee->value;
                if (bare == "Vec" && targs.size() == 1) {
                    info.have = true;
                    if (m == "get" || m == "at" || m == "pop" ||
                        m == "remove_at" || m == "first" || m == "last" ||
                        m == "set")
                        info.return_type = targs[0];
                    else if (m == "len" || m == "size") info.return_type = "int";
                    else if (m == "is_empty") info.return_type = "bool";
                    else if (m == "push" || m == "clear" || m == "reserve") info.return_type = "void";
                    else info.have = false;
                    if (m == "push") info.param_types = {targs[0]};
                    if (m == "reserve") info.param_types = {"int"};
                    if (m == "set") info.param_types = {"int", targs[0]};
                } else if (bare == "Map" && targs.size() == 2) {
                    info.have = true;
                    if (m == "get" || m == "get_or" || m == "set")
                        info.return_type = targs[1];
                    else if (m == "has" || m == "is_empty") info.return_type = "bool";
                    else if (m == "len" || m == "size" || m == "remove")
                        info.return_type = "int";
                    else if (m == "keys") info.return_type = "Vec<" + targs[0] + ">";
                    else if (m == "values") info.return_type = "Vec<" + targs[1] + ">";
                    else if (m == "clear") info.return_type = "void";
                    else info.have = false;
                    if (m == "set") info.param_types = {targs[0], targs[1]};
                } else if (bare == "Set" && targs.size() == 1) {
                    info.have = true;
                    if (m == "add" || m == "has" || m == "is_empty")
                        info.return_type = "bool";
                    else if (m == "len" || m == "size" || m == "remove")
                        info.return_type = "int";
                    else if (m == "to_vec") info.return_type = "Vec<" + targs[0] + ">";
                    else if (m == "clear") info.return_type = "void";
                    else info.have = false;
                    if (m == "add") info.param_types = {targs[0]};
                } else if (fntype::strip_qualifiers(recv_type) == "str") {
                    info.have = true;
                    if (m == "len" || m == "char_len_at") info.return_type = "int";
                    else if (m == "byte_at") info.return_type = "u8";
                    else if (m == "char_at") info.return_type = "char";
                    else if (m == "slice") info.return_type = "str";
                    else info.have = false;
                }
                return info;
            }
            std::string callee_type = type_of(callee, env);
            if (fntype::is_fn_type(callee_type))
                info.have = fntype::split_fn_type(
                    callee_type, info.param_types, info.return_type);
            return info;
        };

        type_of = [&](const ASTNodePtr& n, const Env& env) -> std::string {
            if (!n) return "auto";
            switch (n->kind) {
                case NodeKind::Identifier: {
                    if (const LysBinding* b = lookup_binding(env, n->value))
                        return b->type;
                    if (auto* sym = symtab_.lookup(n->value))
                        if (sym->kind == SymbolKind::Variable) return sym->type;
                    return "auto";
                }
                case NodeKind::PathExpr: {
                    size_t cc = n->value.rfind("::");
                    std::string last = cc == std::string::npos
                        ? n->value : n->value.substr(cc + 2);
                    if (auto* sym = symtab_.lookup(n->value)
                                        ? symtab_.lookup(n->value)
                                        : symtab_.lookup(last))
                        if (sym->kind == SymbolKind::Variable) return sym->type;
                    return "auto";
                }
                case NodeKind::MemberExpr: {
                    if (n->children.empty()) return "auto";
                    auto& obj = n->children[0];
                    if ((obj->kind == NodeKind::Identifier ||
                         obj->kind == NodeKind::PathExpr) &&
                        enum_decl_nodes_.count(obj->value))
                        return obj->value;
                    std::string obj_type = type_of(obj, env);
                    bool is_index = !n->value.empty() &&
                        std::all_of(n->value.begin(), n->value.end(),
                                    [](unsigned char c) { return std::isdigit(c); });
                    if (is_index) {
                        auto elems = tuple_elem_types(obj_type);
                        size_t idx = (size_t)std::stoul(n->value);
                        return idx < elems.size() ? elems[idx] : "auto";
                    }
                    std::string base;
                    auto targs = split_type_args(fntype::strip_qualifiers(obj_type), base);
                    std::string bare = bare_type_name(base);
                    auto fit = forge_fields_.find(base);
                    if (fit == forge_fields_.end()) fit = forge_fields_.find(bare);
                    if (fit != forge_fields_.end()) {
                        auto it = fit->second.find(n->value);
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
                    if (n->children.empty()) return "auto";
                    std::string rt = type_of(n->children[0], env);
                    std::string base;
                    auto args = split_type_args(fntype::strip_qualifiers(rt), base);
                    if (base == "Vec" && args.size() == 1) return args[0];
                    return "auto";
                }
                case NodeKind::SpawnExpr:
                    return n->value.empty() ? "auto" : n->value;
                case NodeKind::CallExpr: {
                    SigInfo info = sig_of(n, env);
                    return info.have && !info.return_type.empty()
                        ? info.return_type : "auto";
                }
                case NodeKind::IntLit: return "int";
                case NodeKind::FloatLit: return "float";
                case NodeKind::BoolLit: return "bool";
                case NodeKind::CharLit: return "char";
                case NodeKind::StringLit:
                case NodeKind::FStringLit: return "str";
                case NodeKind::CastExpr:
                    return n->extra.empty() ? "auto" : n->extra;
                case NodeKind::UnaryOp:
                    if (n->value == "!" || n->value == "not") return "bool";
                    return n->children.empty() ? "auto" : type_of(n->children[0], env);
                case NodeKind::BinaryOp: {
                    const std::string& op = n->value;
                    if (op == "==" || op == "!=" || op == "<" || op == "<=" ||
                        op == ">" || op == ">=" || op == "&&" || op == "||" ||
                        op == "and" || op == "or")
                        return "bool";
                    if (n->children.size() < 2) return "auto";
                    std::string lt = type_of(n->children[0], env);
                    std::string rt = type_of(n->children[1], env);
                    if (lt == "str" && rt == "str" && op == "+") return "str";
                    return lt != "auto" ? lt : rt;
                }
                default:
                    return "auto";
            }
        };

        classify = [&](const ASTNodePtr& n, const Env& env) -> LysSources {
            LysSources out;
            if (!n) { out.unknown = true; return out; }
            switch (n->kind) {
                case NodeKind::Identifier: {
                    if (const LysBinding* b = lookup_binding(env, n->value)) {
                        switch (b->kind) {
                            case LysBinding::Param: {
                                std::string q = qualifier_of(b->type);
                                if (q == "ref" || q == "mut_ref")
                                    out.params.insert(b->param_idx);
                                else {
                                    out.local = true; // own/by-value copy dies here
                                    out.value_params.insert(b->param_idx);
                                }
                                return out;
                            }
                            case LysBinding::Self: out.self = true; return out;
                            case LysBinding::Global: out.global = true; return out;
                            case LysBinding::Borrow: return b->sources;
                            case LysBinding::Local:
                                if (!b->value_sources.empty())
                                    return b->value_sources;
                                out.local = true; return out;
                        }
                    }
                    if (is_global_name(n->value)) { out.global = true; return out; }
                    out.unknown = true;
                    return out;
                }
                case NodeKind::PathExpr:
                    out.global = true; // realm global/const storage
                    return out;
                case NodeKind::MemberExpr:
                    return n->children.empty() ? out
                                               : classify(n->children[0], env);
                case NodeKind::IndexExpr:
                    // Element read is a value copy: a ref to it
                    // borrows a temporary in this pulse, never
                    // the container's storage. An aggregate
                    // element copy may still share the
                    // container's region, so keep both sources.
                    out.local = true;
                    if (!n->children.empty())
                        out.merge(classify(n->children[0], env));
                    return out;
                case NodeKind::CallExpr: {
                    // Summarised lambda literal: result region
                    // is fresh and/or a forwarded argument.
                    if (!n->children.empty() && n->children[0]) {
                        ASTNodePtr lambda_node;
                        auto& c0 = n->children[0];
                        if (c0->kind == NodeKind::LambdaExpr)
                            lambda_node = c0;
                        else if (c0->kind == NodeKind::Identifier)
                            if (const LysBinding* b =
                                    lookup_binding(env, c0->value))
                                lambda_node = b->lambda;
                        if (lambda_node) {
                            LambdaRegion lr =
                                lambda_region_summary(lambda_node);
                            if (lr.return_fresh) out.local = true;
                            for (int idx : lr.return_params)
                                if (idx >= 0 &&
                                    (size_t)idx + 1 < n->children.size())
                                    out.merge(classify(
                                        n->children[idx + 1], env));
                            if (out.empty()) out.local = true;
                            return out;
                        }
                    }
                    SigInfo info = sig_of(n, env);
                    if (!info.have) { out.unknown = true; return out; }
                    std::string q = qualifier_of(info.return_type);
                    if (q != "ref" && q != "mut_ref") {
                        // Aggregate result: its region is the
                        // callee's inferred return region. A
                        // fresh value lives in the caller's
                        // region; a forwarded parameter keeps
                        // that argument's region; an unknown
                        // callee's result region is unknown,
                        // never guessed caller-local.
                        if (lys_is_scalar(info.return_type)) {
                            out.local = true;
                            return out;
                        }
                        if (info.is_enum_ctor) {
                            out.local = true;
                            for (size_t i = 1; i < n->children.size(); i++)
                                out.merge(classify(n->children[i], env));
                            return out;
                        }
                        if (info.summary && info.summary->known) {
                            const PulseSummary& cs = *info.summary;
                            if (cs.return_region_caller) out.local = true;
                            if (cs.return_region_global) out.global = true;
                            if (cs.return_region_unknown) out.unknown = true;
                            auto& ccallee = n->children[0];
                            if (cs.return_region_self && info.is_method &&
                                ccallee->kind == NodeKind::MemberExpr &&
                                !ccallee->children.empty())
                                out.merge(classify(ccallee->children[0], env));
                            for (int idx : cs.return_region_params)
                                if (idx >= 0 &&
                                    (size_t)idx + 1 < n->children.size())
                                    out.merge(classify(n->children[idx + 1], env));
                            if (out.empty()) out.local = true;
                            return out;
                        }
                        // Builtin collection/str method: fresh
                        // value in the caller's region.
                        if (info.is_method && !n->children.empty() &&
                            n->children[0]->kind == NodeKind::MemberExpr) {
                            std::string rt = type_of(
                                n->children[0]->children.empty()
                                    ? nullptr : n->children[0]->children[0],
                                env);
                            std::string rbase;
                            split_type_args(fntype::strip_qualifiers(rt), rbase);
                            std::string rbare = bare_type_name(rbase);
                            if (rbare == "Vec" || rbare == "Map" ||
                                rbare == "Set" ||
                                fntype::strip_qualifiers(rt) == "str") {
                                out.local = true;
                                return out;
                            }
                        }
                        out.unknown = true;
                        return out;
                    }
                    auto& callee = n->children[0];
                    if (info.summary && info.summary->known &&
                        !info.summary->return_unknown) {
                        const PulseSummary& s = *info.summary;
                        if (s.return_local) out.local = true;
                        if (s.return_global) out.global = true;
                        if (s.return_self && info.is_method &&
                            callee->kind == NodeKind::MemberExpr &&
                            !callee->children.empty())
                            out.merge(classify(callee->children[0], env));
                        for (int idx : s.return_param_sources)
                            if (idx >= 0 && (size_t)idx + 1 < n->children.size())
                                out.merge(classify(n->children[idx + 1], env));
                        return out;
                    }
                    // Conservative: any borrow argument may be forwarded.
                    if (info.is_method && callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty())
                        out.merge(classify(callee->children[0], env));
                    for (size_t i = 0; i < info.param_types.size() &&
                                       i + 1 < n->children.size(); i++) {
                        std::string pq = qualifier_of(info.param_types[i]);
                        if (pq == "ref" || pq == "mut_ref")
                            out.merge(classify(n->children[i + 1], env));
                    }
                    if (out.empty()) out.unknown = true;
                    return out;
                }
                case NodeKind::AssignExpr:
                    return n->children.size() >= 2
                        ? classify(n->children[1], env) : out;
                case NodeKind::CastExpr:
                case NodeKind::AwaitExpr:
                case NodeKind::PropagateExpr:
                    out.local = true;
                    if (!n->children.empty())
                        out.merge(classify(n->children[0], env));
                    return out;
                case NodeKind::SpawnExpr:
                case NodeKind::TupleExpr:
                    // Fresh aggregate in the caller's region,
                    // holding its fields/elements by value: a
                    // parameter field keeps its region too.
                    out.local = true;
                    for (auto& c : n->children)
                        out.merge(classify(c, env));
                    return out;
                default:
                    out.local = true; // literal/binary: fresh value
                    return out;
            }
        };

        // Record a store of `src` beyond the current expression.
        // With a known target region (self, or one parameter)
        // the store is region-relative: it is safe exactly
        // when the target outlives the argument. A fresh
        // spawn/tuple/enum target defers the decision to where
        // that aggregate itself flows (value_sources tracks it).
        auto note_escape = [&](const LysSources& src, int share,
                               const LysSources* target = nullptr,
                               bool fresh_target = false) {
            if (src.self && !fresh_target) sum.stores_self = true;
            for (int idx : src.params) sum.escapes_params.insert(idx);
            if (!fresh_target) {
                int target_idx = -2; // -2 none, -1 self, else param
                if (target && !target->global && !target->unknown) {
                    std::set<int> tp = target->params;
                    tp.insert(target->value_params.begin(),
                              target->value_params.end());
                    if (target->self && tp.empty()) target_idx = -1;
                    else if (!target->self && tp.size() == 1)
                        target_idx = *tp.begin();
                }
                auto record = [&](int idx) {
                    if (target_idx != -2 && target_idx != idx)
                        sum.stores_params_into[idx].insert(target_idx);
                    else
                        sum.stores_params.insert(idx);
                };
                for (int idx : src.params) record(idx);
                for (int idx : src.value_params) record(idx);
            }
            if (!src.params.empty() || src.self || src.global)
                sum.thread_share = std::max(sum.thread_share, share);
        };
        auto note_mutation_of = [&](const ASTNodePtr& place, const Env& env) {
            if (const LysBinding* b = root_binding(place, env)) {
                if (b->kind == LysBinding::Param &&
                    qualifier_of(b->type) == "mut_ref")
                    sum.mutates_params.insert(b->param_idx);
                else if (b->kind == LysBinding::Self)
                    sum.mutates_self = true;
                else if (b->kind == LysBinding::Borrow)
                    for (int idx : b->sources.params)
                        sum.mutates_params.insert(idx);
            } else if (root_is_global(place, env)) {
                sum.thread_share = std::max(sum.thread_share, 2);
            }
        };

        walk = [&](const ASTNodePtr& n, Env& env) {
            if (!n) return;
            switch (n->kind) {
                case NodeKind::Block: {
                    Env inner = env;
                    for (auto& c : n->children) walk(c, inner);
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::AtomDecl:
                case NodeKind::ShadowDecl: {
                    ASTNodePtr init = n->children.empty() ? nullptr
                                                          : n->children[0];
                    if (init) walk(init, env);
                    if (n->value.empty()) return;
                    LysBinding b;
                    std::string declared = n->extra;
                    std::string init_type = init ? type_of(init, env) : "auto";
                    b.type = !declared.empty() ? declared : init_type;
                    std::string dq = qualifier_of(declared);
                    std::string iq = qualifier_of(init_type);
                    if (init && (dq == "ref" || dq == "mut_ref" ||
                                 iq == "ref" || iq == "mut_ref")) {
                        b.kind = LysBinding::Borrow;
                        b.sources = classify(init, env);
                    } else {
                        b.kind = LysBinding::Local;
                        if (init) b.value_sources = classify(init, env);
                    }
                    if (init && dq == "own") {
                        if (const LysBinding* rb = root_binding(init, env);
                            rb && rb->kind == LysBinding::Param)
                            sum.moves_params.insert(rb->param_idx);
                    }
                    // Visible lambda summary: a literal, a
                    // copy, a closure-field extraction
                    // (`shadow f = h.score`), or a maker's
                    // closure return summary
                    // (`shadow f = make_reader()`).
                    if (init) {
                        b.lambda = visible_lambda(init, env);
                        b.field_lambdas =
                            field_lambdas_of(init, env);
                        auto pf =
                            param_field_source(init, env);
                        b.param_field_param = pf.first;
                        b.param_field_name = pf.second;
                        b.self_field_name =
                            self_field_source(init, env);
                        b.receiver_source =
                            receiver_source_of(init, env);
                    }
                    env[n->value] = b;
                    return;
                }
                case NodeKind::TupleDestructure: {
                    if (n->children.empty()) return;
                    walk(n->children.back(), env);
                    for (size_t i = 0; i + 1 < n->children.size(); i++) {
                        if (!n->children[i] || n->children[i]->value.empty())
                            continue;
                        LysBinding b;
                        b.kind = LysBinding::Local;
                        b.type = "auto";
                        env[n->children[i]->value] = b;
                    }
                    return;
                }
                case NodeKind::ReturnStmt: {
                    if (n->children.empty() || !n->children[0]) return;
                    walk(n->children[0], env);
                    // Closure return summary (see PulseSummary):
                    // every return path must yield the same
                    // visible lambda literal.
                    if (fntype::is_fn_type(
                            fntype::strip_qualifiers(ret_type))) {
                        auto& rexpr = n->children[0];
                        // Every visible shape counts: a
                        // literal, a let-bound binding, a
                        // closure field (`return h.score`
                        // — the field-return summary), or
                        // a forwarded maker call.
                        ASTNodePtr lam =
                            visible_lambda(rexpr, env);
                        auto pf =
                            param_field_source(rexpr, env);
                        std::string sf =
                            self_field_source(rexpr, env);
                        // Every path must agree: the same
                        // visible lambda, the same
                        // parameter field, or the same
                        // self field. Mixing shapes, or
                        // differing paths, is unknown.
                        bool ok = false;
                        if (lam && pf.first < 0 && sf.empty())
                            ok = !sum.return_lambda ||
                                 sum.return_lambda == lam;
                        else if (!lam && pf.first >= 0 &&
                                 sf.empty())
                            ok = sum.return_param_field_param <
                                     0 ||
                                 (sum.return_param_field_param ==
                                      pf.first &&
                                  sum.return_param_field_name ==
                                      pf.second);
                        else if (!lam && pf.first < 0 &&
                                 !sf.empty())
                            ok = sum.return_self_field_name
                                     .empty() ||
                                 sum.return_self_field_name ==
                                     sf;
                        if (!ok ||
                            (lam &&
                             (sum.return_param_field_param >=
                                  0 ||
                              !sum.return_self_field_name
                                   .empty())) ||
                            (pf.first >= 0 &&
                             (sum.return_lambda ||
                              !sum.return_self_field_name
                                   .empty())) ||
                            (!sf.empty() &&
                             (sum.return_lambda ||
                              sum.return_param_field_param >=
                                  0))) {
                            sum.return_lambda = nullptr;
                            sum.return_param_field_param = -1;
                            sum.return_param_field_name.clear();
                            sum.return_self_field_name.clear();
                            sum.return_lambda_unknown = true;
                        } else if (!sum.return_lambda_unknown) {
                            if (lam) sum.return_lambda = lam;
                            if (pf.first >= 0) {
                                sum.return_param_field_param =
                                    pf.first;
                                sum.return_param_field_name =
                                    pf.second;
                            }
                            if (!sf.empty())
                                sum.return_self_field_name = sf;
                        }
                    }
                    // Returned-receiver agreement: every
                    // return path yields exactly the same
                    // supplied value, or the summary is
                    // unknown and callers stay conservative.
                    {
                        int rs = receiver_source_of(
                            n->children[0], env);
                        if (rs < -1) {
                            sum.return_receiver = -2;
                            sum.return_receiver_unknown = true;
                        } else if (sum.return_receiver == -2 &&
                                   !sum
                                        .return_receiver_unknown) {
                            sum.return_receiver = rs;
                        } else if (sum.return_receiver != rs) {
                            sum.return_receiver = -2;
                            sum.return_receiver_unknown = true;
                        }
                    }
                    LysSources src = classify(n->children[0], env);
                    if (sum.returns_borrow) {
                        sum.return_param_sources.insert(src.params.begin(),
                                                        src.params.end());
                        sum.return_self = sum.return_self || src.self;
                        sum.return_global = sum.return_global || src.global;
                        sum.return_local = sum.return_local || src.local;
                        sum.return_unknown = sum.return_unknown || src.unknown;
                    }
                    // Aggregate return region, inferred from the
                    // body (no annotation): fresh/local values
                    // live in the caller's region, a forwarded
                    // parameter/self/global keeps its region,
                    // anything unprovable stays unknown.
                    if (!lys_is_scalar(ret_type)) {
                        sum.return_region_caller =
                            sum.return_region_caller || src.local;
                        sum.return_region_params.insert(
                            src.params.begin(), src.params.end());
                        sum.return_region_params.insert(
                            src.value_params.begin(),
                            src.value_params.end());
                        sum.return_region_self =
                            sum.return_region_self || src.self;
                        sum.return_region_global =
                            sum.return_region_global || src.global;
                        sum.return_region_unknown =
                            sum.return_region_unknown || src.unknown;
                    }
                    return;
                }
                case NodeKind::IfStmt:
                case NodeKind::ElifStmt: {
                    if (!n->children.empty()) walk(n->children[0], env);
                    for (size_t i = 1; i < n->children.size(); i++) {
                        Env branch = env;
                        walk(n->children[i], branch);
                    }
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::ElseStmt: {
                    Env branch = env;
                    for (auto& c : n->children) walk(c, branch);
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::WhileStmt: {
                    if (!n->children.empty()) walk(n->children[0], env);
                    Env body = env;
                    for (size_t i = 1; i < n->children.size(); i++)
                        walk(n->children[i], body);
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::ForStmt: {
                    ASTNodePtr iter = n->children.empty() ? nullptr
                                                          : n->children[0];
                    if (iter) walk(iter, env);
                    Env body = env;
                    if (!n->value.empty()) {
                        LysBinding b;
                        b.kind = LysBinding::Borrow;
                        b.sources = iter ? classify(iter, env) : LysSources{};
                        std::string it = iter ? type_of(iter, env) : "auto";
                        std::string base;
                        auto args = split_type_args(
                            fntype::strip_qualifiers(it), base);
                        b.type = (base == "Vec" && args.size() == 1)
                            ? args[0] : "auto";
                        body[n->value] = b;
                    }
                    for (size_t i = 1; i < n->children.size(); i++)
                        walk(n->children[i], body);
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::ProbeStmt: {
                    ASTNodePtr subject = n->children.empty() ? nullptr
                                                             : n->children[0];
                    if (subject) walk(subject, env);
                    LysSources src = subject ? classify(subject, env)
                                             : LysSources{};
                    for (size_t i = 1; i < n->children.size(); i++) {
                        auto& arm = n->children[i];
                        if (!arm) continue;
                        Env body = env;
                        auto bit = arm->attrs.find("bindings");
                        if (bit != arm->attrs.end()) {
                            size_t start = 0;
                            const std::string& joined = bit->second;
                            while (start <= joined.size()) {
                                size_t comma = joined.find(',', start);
                                std::string name = joined.substr(
                                    start, comma == std::string::npos
                                               ? std::string::npos
                                               : comma - start);
                                if (!name.empty()) {
                                    LysBinding b;
                                    b.kind = LysBinding::Borrow;
                                    b.sources = src;
                                    b.type = "auto";
                                    body[name] = b;
                                }
                                if (comma == std::string::npos) break;
                                start = comma + 1;
                            }
                        }
                        for (auto& c : arm->children) walk(c, body);
                    }
                    kill_assigned_summaries(n, env);
                    return;
                }
                case NodeKind::LambdaExpr: {
                    sum.allocates_aggregate = true; // environment box
                    // Captures snapshot by value: a captured
                    // parameter/self escapes into the closure
                    // environment (thread-share class 1), but
                    // mutation inside the closure touches the
                    // snapshot, not the parameter. Do not walk the
                    // body for return/mutation events.
                    std::unordered_set<std::string> bound;
                    for (size_t i = 0; i + 1 < n->children.size(); i++)
                        if (n->children[i]) bound.insert(n->children[i]->value);
                    std::function<void(const ASTNodePtr&,
                                       std::unordered_set<std::string>&)>
                        scan = [&](const ASTNodePtr& m,
                                   std::unordered_set<std::string>& scope) {
                            if (!m) return;
                            if (m->kind == NodeKind::Identifier) {
                                if (scope.count(m->value)) return;
                                if (const LysBinding* b =
                                        lookup_binding(env, m->value)) {
                                    if (b->kind == LysBinding::Param) {
                                        sum.escapes_params.insert(b->param_idx);
                                        // The environment box may
                                        // outlive the call (returned
                                        // or stored closure), so a
                                        // captured aggregate counts
                                        // as stored for region
                                        // purposes.
                                        sum.stores_params.insert(b->param_idx);
                                        sum.thread_share =
                                            std::max(sum.thread_share, 1);
                                    } else if (b->kind == LysBinding::Self ||
                                               b->kind == LysBinding::Borrow) {
                                        if (b->kind == LysBinding::Self)
                                            sum.stores_self = true;
                                        for (int idx : b->sources.params) {
                                            sum.escapes_params.insert(idx);
                                            sum.stores_params.insert(idx);
                                        }
                                        sum.thread_share =
                                            std::max(sum.thread_share, 1);
                                    }
                                } else if (is_global_name(m->value)) {
                                    sum.thread_share =
                                        std::max(sum.thread_share, 2);
                                }
                                return;
                            }
                            if (m->kind == NodeKind::AtomDecl ||
                                m->kind == NodeKind::ShadowDecl) {
                                for (auto& c : m->children) scan(c, scope);
                                if (!m->value.empty()) scope.insert(m->value);
                                return;
                            }
                            if (m->kind == NodeKind::ForStmt) {
                                if (!m->children.empty())
                                    scan(m->children[0], scope);
                                auto inner = scope;
                                if (!m->value.empty()) inner.insert(m->value);
                                for (size_t i = 1; i < m->children.size(); i++)
                                    scan(m->children[i], inner);
                                return;
                            }
                            if (m->kind == NodeKind::MemberExpr) {
                                if (!m->children.empty())
                                    scan(m->children[0], scope);
                                return;
                            }
                            for (auto& c : m->children) scan(c, scope);
                        };
                    if (!n->children.empty()) scan(n->children.back(), bound);
                    return;
                }
                case NodeKind::AssignExpr: {
                    if (n->children.size() < 2) return;
                    auto& target = n->children[0];
                    auto& rhs = n->children[1];
                    walk(rhs, env);
                    // Index expressions in the target are reads.
                    std::function<void(const ASTNodePtr&)> walk_index =
                        [&](const ASTNodePtr& t) {
                            if (!t) return;
                            if (t->kind == NodeKind::IndexExpr &&
                                t->children.size() >= 2) {
                                walk(t->children[1], env);
                                walk_index(t->children[0]);
                            } else if (t->kind == NodeKind::MemberExpr &&
                                       !t->children.empty()) {
                                walk_index(t->children[0]);
                            }
                        };
                    walk_index(target);
                    bool compound = n->value != "=" && !n->value.empty();
                    if (target->kind == NodeKind::Identifier) {
                        if (const LysBinding* b =
                                lookup_binding(env, target->value)) {
                            if (b->kind == LysBinding::Param &&
                                qualifier_of(b->type) == "mut_ref")
                                sum.mutates_params.insert(b->param_idx);
                            else if (b->kind == LysBinding::Self)
                                sum.mutates_self = true;
                            else if (b->kind == LysBinding::Borrow &&
                                     !compound) {
                                // Re-root the borrow binding.
                                LysBinding nb = *b;
                                nb.sources = classify(rhs, env);
                                nb.lambda =
                                    visible_lambda(rhs, env);
                                nb.field_lambdas =
                                    field_lambdas_of(rhs, env);
                                nb.receiver_source = -2;
                                env[target->value] = nb;
                            } else if (b->kind == LysBinding::Local &&
                                       !compound) {
                                LysBinding nb = *b;
                                nb.value_sources = classify(rhs, env);
                                // A straight-line reassignment
                                // installs the new value's
                                // visible summaries (branch
                                // environments are copies and
                                // kill_assigned_summaries
                                // clears them at the join).
                                nb.lambda =
                                    visible_lambda(rhs, env);
                                nb.field_lambdas =
                                    field_lambdas_of(rhs, env);
                                nb.receiver_source = -2;
                                env[target->value] = nb;
                            }
                        } else if (is_global_name(target->value)) {
                            note_escape(classify(rhs, env), 2);
                        }
                        if (!compound &&
                            qualifier_of(type_of(target, env)) == "own") {
                            if (const LysBinding* rb = root_binding(rhs, env);
                                rb && rb->kind == LysBinding::Param)
                                sum.moves_params.insert(rb->param_idx);
                        }
                    } else {
                        // Field/index store: mutates the root, and
                        // the stored value escapes into it. A
                        // closure-field store erases that
                        // field's summary in this environment.
                        if (!compound &&
                            target->kind ==
                                NodeKind::MemberExpr) {
                            auto [root, path] =
                                lys_member_path(target);
                            auto it = root.empty()
                                          ? env.end()
                                          : env.find(root);
                            if (it != env.end()) {
                                lys_erase_field_path(
                                    it->second.field_lambdas,
                                    path);
                                if (ASTNodePtr lam =
                                        visible_lambda(
                                            rhs, env))
                                    it->second.field_lambdas
                                        [path] = lam;
                                else
                                    for (auto& kv :
                                         field_lambdas_of(
                                             rhs, env))
                                        it->second
                                            .field_lambdas
                                            [path + "." +
                                             kv.first] =
                                            kv.second;
                                // A field store may install
                                // a different closure: the
                                // binding no longer holds
                                // exactly the supplied
                                // receiver/parameter value.
                                it->second.receiver_source =
                                    -2;
                            }
                        }
                        note_mutation_of(target, env);
                        LysSources tgt = classify(target, env);
                        note_escape(classify(rhs, env),
                                    root_is_global(target, env) ? 2 : 1,
                                    &tgt);
                    }
                    return;
                }
                case NodeKind::CallExpr: {
                    if (n->children.empty() || !n->children[0]) return;
                    auto& callee = n->children[0];
                    SigInfo info = sig_of(n, env);
                    // Region boundary: a callee with no summarised
                    // body (closure value, extern, unresolved)
                    // may store an argument — or its own arena
                    // allocation — beyond the call. Builtin
                    // collection/str methods and enum
                    // construction are known shapes, as is panic.
                    bool builtin_method = false;
                    if (info.is_method && callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty()) {
                        std::string rt = type_of(callee->children[0], env);
                        std::string rbase;
                        split_type_args(fntype::strip_qualifiers(rt), rbase);
                        std::string rbare = bare_type_name(rbase);
                        builtin_method = rbare == "Vec" || rbare == "Map" ||
                            rbare == "Set" ||
                            fntype::strip_qualifiers(rt) == "str";
                    }
                    bool panic_call = callee->kind == NodeKind::Identifier &&
                                      callee->value == "panic";
                    bool thread_call = callee->kind == NodeKind::Identifier &&
                        (callee->value == "task_spawn" ||
                         callee->value == "task_with_lock");
                    // Let-bound lambda literal: summarised body,
                    // known region boundary (see
                    // lambda_region_summary).
                    ASTNodePtr lambda_node =
                        visible_lambda(callee, env);
                    LambdaRegion lambda_region;
                    if (lambda_node)
                        lambda_region =
                            lambda_region_summary(lambda_node);
                    // Calling a closure parameter: no visible
                    // body, but the store effect is conditional
                    // on the closure the caller supplies
                    // (stores_params_via_closure), not an
                    // unconditional unknown store.
                    int closure_param_idx = -1;
                    if (!lambda_node &&
                        callee->kind == NodeKind::Identifier)
                        if (const LysBinding* b =
                                lookup_binding(env, callee->value))
                            if (b->kind == LysBinding::Param &&
                                b->type.find("pulse(") !=
                                    std::string::npos)
                                closure_param_idx = b->param_idx;
                    bool known_callee = info.is_enum_ctor || builtin_method ||
                        panic_call || lambda_node ||
                        (info.summary && info.summary->known);
                    if (!known_callee || thread_call)
                        sum.calls_unknown = true;
                    if (info.summary && info.summary->known &&
                        info.summary->allocates_aggregate)
                        sum.allocates_aggregate = true;
                    if (builtin_method &&
                        (callee->value == "clone" || callee->value == "keys" ||
                         callee->value == "values" ||
                         callee->value == "to_vec" ||
                         callee->value == "split" ||
                         callee->value == "upper" ||
                         callee->value == "lower" ||
                         callee->value == "trim" ||
                         callee->value == "replace" ||
                         callee->value == "slice"))
                        sum.allocates_aggregate = true;
                    if (info.is_method && callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty()) {
                        auto& recv = callee->children[0];
                        walk(recv, env);
                        bool mutating_builtin =
                            lys_mutating_methods().count(callee->value) > 0;
                        if (mutating_builtin || info.mutates_self)
                            note_mutation_of(recv, env);
                        if (mutating_builtin) {
                            // Stored into the container: escapes
                            // into the receiver's region.
                            LysSources tgt = classify(recv, env);
                            for (size_t i = 1; i < n->children.size(); i++)
                                note_escape(classify(n->children[i], env),
                                            1, &tgt);
                        }
                        if (info.summary && info.summary->known &&
                            info.summary->stores_self)
                            note_escape(classify(recv, env),
                                        info.summary->thread_share);
                        if (!known_callee)
                            note_escape(classify(recv, env), 1);
                    } else if (callee->kind != NodeKind::Identifier &&
                               callee->kind != NodeKind::PathExpr) {
                        walk(callee, env);
                    }
                    for (size_t i = 1; i < n->children.size(); i++) {
                        auto& arg = n->children[i];
                        walk(arg, env);
                        size_t pi = i - 1;
                        if (lambda_node) {
                            if (lambda_region.stores_params.count(
                                    (int)pi))
                                note_escape(classify(arg, env), 1);
                            continue;
                        }
                        if (closure_param_idx >= 0) {
                            LysSources src = classify(arg, env);
                            if (src.self) sum.stores_self = true;
                            if (src.global)
                                sum.thread_share =
                                    std::max(sum.thread_share, 1);
                            for (int idx : src.params) {
                                sum.escapes_params.insert(idx);
                                sum.stores_params_via_closure[idx]
                                    .insert({closure_param_idx,
                                             (int)pi});
                            }
                            for (int idx : src.value_params) {
                                sum.escapes_params.insert(idx);
                                sum.stores_params_via_closure[idx]
                                    .insert({closure_param_idx,
                                             (int)pi});
                            }
                            continue;
                        }
                        if (pi >= info.param_types.size()) continue;
                        std::string pq = qualifier_of(info.param_types[pi]);
                        const LysBinding* rb = root_binding(arg, env);
                        if (info.is_enum_ctor) {
                            note_escape(classify(arg, env), 1,
                                        nullptr, true);
                        } else if (!known_callee || thread_call) {
                            // Unknown/thread boundary: the callee
                            // may store the argument beyond the
                            // call, whatever its qualifier.
                            if (!lys_is_scalar(info.param_types[pi]))
                                note_escape(classify(arg, env),
                                            thread_call ? 2 : 1);
                            if (pq == "mut_ref") note_mutation_of(arg, env);
                        } else if (info.summary && info.summary->known &&
                                   (info.summary->stores_params.count((int)pi) ||
                                    info.summary->stores_params_into.count((int)pi) ||
                                    info.summary->stores_params_via_closure.count((int)pi))) {
                            // Region effect propagates: storing
                            // into a storing callee stores here,
                            // into the target argument's region
                            // when the callee stores relatively.
                            if (info.summary->stores_params.count((int)pi))
                                note_escape(classify(arg, env),
                                            info.summary->thread_share);
                            auto iit = info.summary->stores_params_into
                                           .find((int)pi);
                            if (iit != info.summary->stores_params_into.end())
                                for (int tj : iit->second) {
                                    LysSources tgt;
                                    if (tj == -1 && info.is_method &&
                                        callee->kind == NodeKind::MemberExpr &&
                                        !callee->children.empty())
                                        tgt = classify(callee->children[0], env);
                                    else if (tj >= 0 &&
                                             (size_t)tj + 1 < n->children.size())
                                        tgt = classify(n->children[tj + 1], env);
                                    else
                                        tgt.unknown = true;
                                    note_escape(classify(arg, env),
                                                info.summary->thread_share,
                                                &tgt);
                                }
                            // Conditional store via the
                            // callee's closure parameter: the
                            // closure supplied here decides.
                            // A visible literal/bound lambda is
                            // summarised; forwarding this
                            // pulse's own closure parameter
                            // stays conditional; anything else
                            // is an unconditional store.
                            auto vit = info.summary
                                ->stores_params_via_closure
                                .find((int)pi);
                            if (vit != info.summary
                                           ->stores_params_via_closure
                                           .end())
                                for (auto& pr : vit->second) {
                                    int cpi = pr.first;
                                    int pos = pr.second;
                                    ASTNodePtr supplied;
                                    const LysBinding* fwd = nullptr;
                                    if (cpi >= 0 &&
                                        (size_t)cpi + 1 <
                                            n->children.size()) {
                                        auto& cexpr =
                                            n->children[cpi + 1];
                                        if (cexpr &&
                                            cexpr->kind ==
                                                NodeKind::LambdaExpr)
                                            supplied = cexpr;
                                        else if (cexpr &&
                                                 cexpr->kind ==
                                                     NodeKind::Identifier)
                                            if (const LysBinding* b =
                                                    lookup_binding(
                                                        env,
                                                        cexpr->value)) {
                                                supplied = b->lambda;
                                                if (!supplied &&
                                                    b->kind ==
                                                        LysBinding::Param &&
                                                    b->type.find(
                                                        "pulse(") !=
                                                        std::string::npos)
                                                    fwd = b;
                                            }
                                    }
                                    if (supplied) {
                                        LambdaRegion lr =
                                            lambda_region_summary(
                                                supplied);
                                        if (lr.stores_params.count(
                                                pos))
                                            note_escape(
                                                classify(arg, env),
                                                info.summary
                                                    ->thread_share);
                                    } else if (fwd) {
                                        LysSources src =
                                            classify(arg, env);
                                        if (src.self)
                                            sum.stores_self = true;
                                        for (int idx : src.params) {
                                            sum.escapes_params
                                                .insert(idx);
                                            sum.stores_params_via_closure
                                                [idx].insert(
                                                    {fwd->param_idx,
                                                     pos});
                                        }
                                        for (int idx :
                                             src.value_params) {
                                            sum.escapes_params
                                                .insert(idx);
                                            sum.stores_params_via_closure
                                                [idx].insert(
                                                    {fwd->param_idx,
                                                     pos});
                                        }
                                        if (src.params.empty() &&
                                            src.value_params.empty() &&
                                            !src.self)
                                            note_escape(
                                                classify(arg, env),
                                                info.summary
                                                    ->thread_share);
                                    } else {
                                        note_escape(
                                            classify(arg, env),
                                            info.summary
                                                ->thread_share);
                                    }
                                }
                            if (pq == "mut_ref" &&
                                info.summary->mutates_params.count((int)pi))
                                note_mutation_of(arg, env);
                        } else if (pq == "own") {
                            if (rb && rb->kind == LysBinding::Param)
                                sum.moves_params.insert(rb->param_idx);
                            else if (rb && rb->kind == LysBinding::Self)
                                sum.mutates_self = true;
                        } else if (pq == "mut_ref") {
                            bool callee_mutates =
                                !info.summary || !info.summary->known ||
                                info.summary->mutates_params.count((int)pi) > 0;
                            if (callee_mutates) note_mutation_of(arg, env);
                        } else if (pq == "ref") {
                            if (info.summary && info.summary->known &&
                                info.summary->escapes_params.count((int)pi))
                                note_escape(classify(arg, env),
                                            info.summary->thread_share);
                        }
                    }
                    return;
                }
                case NodeKind::SpawnExpr: {
                    sum.allocates_aggregate = true;
                    for (auto& c : n->children) {
                        walk(c, env);
                        note_escape(classify(c, env), 1, nullptr, true);
                    }
                    return;
                }
                case NodeKind::TupleExpr: {
                    for (auto& c : n->children) {
                        walk(c, env);
                        note_escape(classify(c, env), 1, nullptr, true);
                    }
                    return;
                }
                case NodeKind::BinaryOp: {
                    if (n->value == "+" && type_of(n, env) == "str")
                        sum.allocates_aggregate = true;
                    for (auto& c : n->children) walk(c, env);
                    return;
                }
                case NodeKind::PulseDecl:
                case NodeKind::AsyncPulseDecl:
                case NodeKind::AbsorbStmt:
                    return; // separate boundary, summarised on its own
                default: {
                    for (auto& c : n->children) walk(c, env);
                    return;
                }
            }
        };

        Env env = base_env;
        for (auto& c : node->children)
            if (c && c->kind == NodeKind::Block) walk(c, env);
        // A closure-typed return with no visible returned
        // lambda (fallthrough or unresolvable paths) stays
        // unknown; callers keep the conservative summary.
        if (fntype::is_fn_type(
                fntype::strip_qualifiers(ret_type)) &&
            !sum.return_lambda &&
            sum.return_param_field_param < 0 &&
            sum.return_self_field_name.empty())
            sum.return_lambda_unknown = true;
        return sum;
    };

    // Region deepening: mutually recursive pulses generalise
    // by fixpoint over region signatures (Tofte & Talpin
    // region inference, TOPLAS 1998: region variables with
    // generalisation, termination despite polymorphic
    // recursion; Talpin & Jouvelot, JFP 1992). Every
    // declaration starts from a bottom summary (known body,
    // no sources yet) so a not-yet-computed recursive callee
    // contributes nothing instead of polluting the cycle
    // with `unknown`, which summaries-only-grow iteration
    // could never clear. Bare aliases track their claimant
    // every iteration, not only at the end, so a caller
    // through an alias sees the growing signature. The cap
    // bounds iteration; summaries still changing at the cap
    // are widened to unknown rather than trusted.
    std::unordered_map<std::string, size_t> alias_claimant;
    for (size_t i = 0; i < decls.size(); i++) {
        auto& decl = decls[i];
        if (!decl.alias_key.empty() && decl.alias_key != decl.key &&
            !alias_claimant.count(decl.alias_key))
            alias_claimant[decl.alias_key] = i;
        PulseSummary bottom;
        bottom.known = true;
        bottom.return_type =
            decl.node->extra2.empty() ? "void" : decl.node->extra2;
        bottom.decl_file = decl.node->span.file;
        for (auto& c : decl.node->children)
            if (c && c->kind == NodeKind::FieldDecl &&
                !c->value.empty() && c->value != "self")
                bottom.param_types.push_back(
                    c->extra.empty() ? "auto" : c->extra);
        if (!pulse_summaries_.count(decl.key))
            pulse_summaries_[decl.key] = bottom;
        if (!decl.method_key.empty()) {
            auto mit = method_sigs_.find(decl.method_key);
            if (mit != method_sigs_.end() &&
                !mit->second.summary.known)
                mit->second.summary.known = true;
        }
    }
    bool converged = false;
    std::set<std::string> last_changed;
    for (int iter = 0; iter < 100; iter++) {
        bool changed = false;
        last_changed.clear();
        for (size_t di = 0; di < decls.size(); di++) {
            auto& decl = decls[di];
            PulseSummary next = compute_one(decl);
            auto it = pulse_summaries_.find(decl.key);
            if (it == pulse_summaries_.end() ||
                !lys_summary_equal(it->second, next)) {
                pulse_summaries_[decl.key] = next;
                changed = true;
                last_changed.insert(decl.key);
            }
            if (!decl.alias_key.empty() &&
                decl.alias_key != decl.key &&
                alias_claimant[decl.alias_key] == di)
                pulse_summaries_[decl.alias_key] = next;
            if (!decl.method_key.empty()) {
                auto mit = method_sigs_.find(decl.method_key);
                if (mit != method_sigs_.end() &&
                    !lys_summary_equal(mit->second.summary, next)) {
                    mit->second.summary = next;
                    changed = true;
                }
                // Bare receiver alias (first declaration wins,
                // mirroring method_sigs_ registration).
                if (!decl.alias_key.empty() &&
                    decl.alias_key != decl.method_key) {
                    auto ait = method_sigs_.find(decl.alias_key);
                    if (ait != method_sigs_.end() &&
                        ait->second.summary.known == false &&
                        next.known) {
                        // Only fill an untouched alias; a same-named
                        // method on another receiver keeps its own.
                        bool alias_is_this = true;
                        for (auto& other : decls)
                            if (other.method_key == decl.alias_key)
                                alias_is_this = false;
                        if (alias_is_this) ait->second.summary = next;
                    }
                }
            }
        }
        if (!changed) { converged = true; break; }
    }
    if (!converged) {
        // Widening: a signature still growing at the bound is
        // not trusted as precise; name it unknown.
        for (auto& decl : decls) {
            if (!last_changed.count(decl.key)) continue;
            auto widen = [](PulseSummary& sum) {
                sum.return_region_unknown = true;
                sum.calls_unknown = true;
                if (sum.returns_borrow) sum.return_unknown = true;
            };
            auto it = pulse_summaries_.find(decl.key);
            if (it != pulse_summaries_.end()) widen(it->second);
            if (!decl.method_key.empty()) {
                auto mit = method_sigs_.find(decl.method_key);
                if (mit != method_sigs_.end())
                    widen(mit->second.summary);
            }
        }
    }
    // Bare aliases must reflect the converged summary of the
    // first declaration that claimed them.
    std::unordered_set<std::string> claimed;
    for (auto& decl : decls) {
        if (decl.alias_key.empty() || decl.alias_key == decl.key) continue;
        if (!claimed.insert(decl.alias_key).second) continue;
        auto it = pulse_summaries_.find(decl.key);
        if (it != pulse_summaries_.end())
            pulse_summaries_[decl.alias_key] = it->second;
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
                    check_assignable(want, got, c->span, "field initializer");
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


// ── Lysogen Phase 2: capsule ownership helpers ───────────────

void SemanticAnalyzer::capsule_escape_error(const Span& span,
                                            const std::string& what) {
    std::string name = capsule_names_.empty() ? "" : capsule_names_.back();
    error("XP3009", span,
          what + " escapes capsule" +
              (name.empty() ? std::string() : " `" + name + "`") +
              ": aggregates allocated inside a capsule are released "
              "in bulk when the capsule ends",
          7,
          "compute a scalar result inside the capsule and store "
          "that, beam the value inside the capsule, or move the "
          "allocation outside the capsule and mutate it there");
}

int SemanticAnalyzer::root_capsule_depth(const ASTNodePtr& expr) {
    std::string root = root_name_of(expr);
    if (root.empty()) return capsule_depth_;
    if (auto* sym = symtab_.lookup(root)) return sym->capsule_depth;
    return 0; // global / unknown: shallower than any capsule
}

int SemanticAnalyzer::value_capsule_depth(const ASTNodePtr& expr) {
    if (!expr) return 0;
    switch (expr->kind) {
        case NodeKind::SpawnExpr:
        case NodeKind::TupleExpr:
        case NodeKind::CallExpr:
        case NodeKind::LambdaExpr:
            return capsule_depth_;
        case NodeKind::BinaryOp:
            return expr->value == "+" ? capsule_depth_ : 0;
        case NodeKind::Identifier:
        case NodeKind::MemberExpr:
        case NodeKind::IndexExpr:
            return root_capsule_depth(expr);
        default:
            return 0; // literal / scalar expression
    }
}

ASTNodePtr SemanticAnalyzer::visible_lambda_of(
    const ASTNodePtr& expr) {
    if (!expr) return nullptr;
    if (expr->kind == NodeKind::LambdaExpr) return expr;
    if (expr->kind == NodeKind::Identifier) {
        if (auto* sym = symtab_.lookup(expr->value))
            return sym->lambda_literal;
        return nullptr;
    }
    if (expr->kind == NodeKind::MemberExpr)
        return closure_field_lambda_of(expr);
    if (expr->kind == NodeKind::CallExpr)
        return returned_lambda_of(expr);
    return nullptr;
}

void SemanticAnalyzer::note_alloc_binding(const Symbol& sym) {
    if (sym.kind != SymbolKind::Variable || sym.is_parameter) return;
    if (sym.type.empty() || sym.type == "auto" || lys_is_scalar(sym.type))
        return;
    // Stdlib bindings are not the user's allocation decisions.
    if (sym.declared_at.file.find("/library/") != std::string::npos)
        return;
    AllocEntry e;
    e.site_var = "a" + std::to_string(alloc_entries_.size());
    e.pulse = current_fn_name_.empty() ? "<top-level>" : current_fn_name_;
    e.name = sym.name;
    e.type = fntype::strip_qualifiers(sym.type);
    e.line = sym.declared_at.line;
    e.cls = sym.is_global_storage ? "global-escape"
          : sym.capsule_depth > 0 ? "capsule"
                                  : "no-escape";
    if (sym.is_global_storage) e.region = "global";
    else if (sym.capsule_depth > 0) {
        std::string nm = (size_t)sym.capsule_depth <= capsule_names_.size()
            ? capsule_names_[sym.capsule_depth - 1] : "";
        e.region = "capsule:" + (nm.empty() ? std::string("<unnamed>") : nm) +
                   "@" + std::to_string(sym.capsule_depth);
    } else e.region = "caller";
    alloc_entries_.push_back(std::move(e));
}

void SemanticAnalyzer::note_alloc_escape(const ASTNodePtr& expr,
                                         const std::string& cls) {
    if (!expr) return;
    std::string root = root_name_of(expr);
    if (root.empty()) return;
    // Upgrade the most recent binding of this name in this pulse;
    // capsule bindings keep their class (escape is XP3009 there).
    for (auto it = alloc_entries_.rbegin(); it != alloc_entries_.rend(); ++it) {
        if (it->name == root &&
            it->pulse == (current_fn_name_.empty() ? "<top-level>"
                                                  : current_fn_name_)) {
            if (it->cls == "no-escape") it->cls = cls;
            return;
        }
    }
}

std::string SemanticAnalyzer::build_allocation_report() const {
    static const std::unordered_map<std::string, std::string> kStrategy = {
        {"no-escape",     "deterministic free at scope exit"},
        {"capsule",       "arena, bulk release at capsule exit"},
        {"caller-escape", "ownership transfer to caller"},
        {"global-escape", "owned heap allocation"},
        {"thread-escape", "owned transfer to task"},
        {"ffi-escape",    "FFI boundary"},
    };
    std::string out = "XPhage allocation report (Lysogen Phase 2)\n";
    // Inferred region signatures (region polymorphism): each
    // aggregate parameter is quantified over its own region
    // r<i> (self is rself); the result region, allocation and
    // storing effects are inferred from the body — no lifetime
    // annotation is written or needed. Unknown summaries
    // (extern/closure boundaries) are named as trusted
    // boundaries instead of passing silently. Stdlib pulses
    // are omitted: they are not the user's region decisions.
    {
        auto region_line = [&](const std::string& name,
                               const PulseSummary& sum, bool is_method) {
            if (sum.decl_file.find("/library/") != std::string::npos)
                return;
            std::string line = "  pulse " + name + ":";
            std::vector<std::string> vars;
            if (is_method) vars.push_back("rself");
            for (size_t i = 0; i < sum.param_types.size(); i++)
                if (!lys_is_scalar(sum.param_types[i]))
                    vars.push_back("r" + std::to_string(i));
            if (!vars.empty()) {
                line += " forall";
                for (auto& v : vars) line += " " + v;
                line += ".";
            }
            line += " (";
            bool first = true;
            if (is_method) { line += "self@rself"; first = false; }
            for (size_t i = 0; i < sum.param_types.size(); i++) {
                if (!first) line += ", ";
                first = false;
                line += sum.param_types[i];
                if (!lys_is_scalar(sum.param_types[i]))
                    line += "@r" + std::to_string(i);
            }
            line += ") -> " +
                (sum.return_type.empty() ? std::string("void")
                                         : sum.return_type);
            if (!lys_is_scalar(sum.return_type)) {
                std::vector<std::string> srcs;
                if (sum.return_region_caller) srcs.push_back("caller");
                for (int idx : sum.return_region_params)
                    srcs.push_back("r" + std::to_string(idx));
                if (sum.return_region_self) srcs.push_back("rself");
                if (sum.return_region_global) srcs.push_back("global");
                if (sum.return_region_unknown || srcs.empty())
                    srcs.push_back("unknown");
                line += "@";
                for (size_t i = 0; i < srcs.size(); i++)
                    line += (i ? "+" : "") + srcs[i];
            }
            if (!sum.known) line += "  [region unknown: trusted boundary]";
            else {
                if (sum.allocates_aggregate) line += "  [allocates]";
                if (!sum.stores_params.empty()) {
                    line += "  [stores";
                    for (int idx : sum.stores_params)
                        line += " r" + std::to_string(idx);
                    line += "]";
                }
                if (sum.stores_self) line += "  [stores rself]";
                for (auto& kv : sum.stores_params_into)
                    for (int tj : kv.second)
                        line += "  [stores r" + std::to_string(kv.first) +
                                " into " +
                                (tj == -1 ? std::string("rself")
                                          : "r" + std::to_string(tj)) +
                                "]";
                for (auto& kv : sum.stores_params_via_closure)
                    for (auto& pr : kv.second)
                        line += "  [stores r" +
                                std::to_string(kv.first) +
                                " via closure r" +
                                std::to_string(pr.first) + "]";
                if (sum.return_lambda)
                    line += "  [returns closure]";
                if (sum.return_param_field_param >= 0)
                    line += "  [returns closure field r" +
                            std::to_string(
                                sum.return_param_field_param) +
                            "." + sum.return_param_field_name +
                            "]";
                if (!sum.return_self_field_name.empty())
                    line += "  [returns closure field rself." +
                            sum.return_self_field_name + "]";
                if (sum.calls_unknown)
                    line += "  [calls unknown region boundary]";
            }
            out += line + "\n";
        };
        std::vector<std::string> names;
        for (auto& kv : pulse_summaries_) names.push_back(kv.first);
        std::sort(names.begin(), names.end());
        std::set<std::string> seen_bare;
        for (auto& name : names) {
            // Realm-qualified and bare alias share one summary;
            // print the qualified name once.
            size_t cc = name.rfind("::");
            std::string bare = cc == std::string::npos
                ? name : name.substr(cc + 2);
            if (cc == std::string::npos) {
                bool qualified_exists = false;
                for (auto& other : names)
                    if (other.size() > bare.size() + 2 &&
                        other.compare(other.size() - bare.size(),
                                      bare.size(), bare) == 0 &&
                        other[other.size() - bare.size() - 1] == ':' )
                        qualified_exists = true;
                if (qualified_exists) continue;
            }
            if (!seen_bare.insert(name).second) continue;
            if (method_sigs_.count(name)) continue; // printed below
            region_line(name, pulse_summaries_.at(name), false);
        }
        std::vector<std::string> mnames;
        for (auto& kv : method_sigs_) mnames.push_back(kv.first);
        std::sort(mnames.begin(), mnames.end());
        for (auto& name : mnames) {
            auto& mi = method_sigs_.at(name);
            if (!mi.summary.known && mi.summary.decl_file.empty())
                continue;
            region_line(name, mi.summary, !mi.is_assoc);
        }
    }
    if (alloc_entries_.empty()) {
        out += "  no aggregate bindings\n";
        return out;
    }
    std::unordered_map<std::string, int> counts;
    for (auto& e : alloc_entries_) {
        counts[e.cls]++;
        out += "  " + e.pulse + "  " + e.name + ": " + e.type +
               "  line " + std::to_string(e.line) + "  " + e.cls +
               "  -> " + kStrategy.at(e.cls) +
               "  region=" + e.region +
               "  site=" + e.site_var + "\n";
    }
    out += "  summary:";
    for (auto& cls : {"no-escape", "capsule", "caller-escape",
                      "global-escape", "thread-escape", "ffi-escape"})
        if (counts[cls])
            out += " " + std::string(cls) + "=" +
                   std::to_string(counts[cls]);
    out += "\n";
    return out;
}

// ── Lysogen Phase 6: Echo + FFI safety ───────────────────────
// Research basis (cited in the Lysogen design doc, section 23):
// structured concurrency (Smith 2018; OpenJDK JEP 505/525),
// Send/Sync data-race freedom (Rust Reference), reference
// capabilities (Pony: only iso/val/tag cross an actor boundary),
// message passing (Hoare CSP), FFI contracts (Rustonomicon;
// design-by-contract). Ideas reimplemented in XPhage's own
// style: snapshot capture is the Send path, immutable globals
// the Sync path, and the compiler — not annotations — decides.
//
// XP3015: a task/Echo child touches a mutable global or flux.
//   The parent may write it concurrently: that is exactly a
//   data race (concurrent access, one write, no ordering).
// XP3016: a task/Echo child captures a ref/mut_ref alias or a
//   raw pointer from the parent. A snapshot copy would be safe;
//   an alias into parent storage is mutable sharing.
// XP3017: an FFI contract is malformed, or a call site provably
//   violates it (literal null into nonnull, negative length).
// XP3018: warning — a pointer/callback extern with no contract.
// Honest limits: a closure forwarded through a parameter, a
// method call's body, and foreign code behind a contract are
// trusted boundaries; stdlib modules are the trusted
// implementation layer (their shared state is synchronized by
// design), exactly as in the Phase 4 trust zones.
void SemanticAnalyzer::check_echo_ffi_safety(const Program& prog) {
    auto is_stdlib_file = [](const std::string& p) {
        std::string s = p;
        for (auto& c : s) if (c == '\\') c = '/';
        auto pos = s.rfind("/library/");
        if (pos == std::string::npos) return false;
        std::string rest = s.substr(pos + 9);
        auto slash = rest.find('/');
        if (slash == std::string::npos) return false;
        return rest == rest.substr(0, slash) + "/" +
                           rest.substr(0, slash) + ".xh";
    };
    auto is_raw_ptr = [](const std::string& t) {
        return t.find("*mut") != std::string::npos ||
               t.find("*const") != std::string::npos;
    };

    // Collect pulse bodies and extern declarations (bare names;
    // realm members also register under their bare name, the
    // same approximation pass 1 uses). Methods also register
    // under `Type::name` with their receiver type, so a child
    // task calling `w.go()` can be followed into the method body
    // (a flux touch or thread(main) FFI call hidden in a method
    // is the same race as one written inline).
    struct PulseInfo {
        ASTNodePtr node;
        std::string self_type;
        std::vector<std::pair<std::string, std::string>> params;
        std::vector<std::string> tparams;
        std::string ret;
    };
    std::unordered_map<std::string, PulseInfo> pulses;
    std::unordered_map<std::string, PulseInfo> methods;
    std::unordered_map<std::string, std::vector<PulseInfo>> methods_by_name;
    std::unordered_map<std::string, ASTNodePtr> externs;
    std::function<void(const ASTNodePtr&, const std::string&)> collect =
        [&](const ASTNodePtr& n, const std::string& self_type) {
            if (!n) return;
            if ((n->kind == NodeKind::PulseDecl ||
                 n->kind == NodeKind::AsyncPulseDecl ||
                 n->kind == NodeKind::MethodDecl) && !n->value.empty()) {
                PulseInfo info;
                info.node = n;
                info.self_type = self_type;
                info.ret = n->extra2;
                for (auto& c : n->children) {
                    if (!c) continue;
                    if (c->kind == NodeKind::FieldDecl && !c->value.empty())
                        info.params.push_back({c->value, c->extra});
                    if (c->kind == NodeKind::TypeParamDecl && !c->value.empty())
                        info.tparams.push_back(c->value);
                }
                if (!self_type.empty()) {
                    std::string key = self_type + "::" + n->value;
                    if (!methods.count(key)) {
                        methods[key] = info;
                        methods_by_name[n->value].push_back(info);
                    }
                }
                if (!pulses.count(n->value)) pulses[n->value] = info;
            }
            if (n->kind == NodeKind::ExternDecl && !n->value.empty())
                if (!externs.count(n->value)) externs[n->value] = n;
            if (n->kind == NodeKind::ImplDecl) {
                std::string recv = n->extra.substr(0, n->extra.find('<'));
                size_t cc = recv.rfind("::");
                if (cc != std::string::npos) recv = recv.substr(cc + 2);
                for (auto& c : n->children) collect(c, recv);
                return;
            }
            if (n->kind == NodeKind::RealmDecl ||
                n->kind == NodeKind::Block)
                for (auto& c : n->children) collect(c, self_type);
        };
    for (auto& n : prog) collect(n, "");

    // ── FFI contract validation (XP3017 / XP3018) ──
    struct Clause { std::string name; std::vector<std::string> args; };
    auto parse_contract = [](const std::string& s) {
        std::vector<Clause> out;
        size_t i = 0;
        while (i < s.size()) {
            size_t semi = s.find(';', i);
            std::string part = s.substr(
                i, semi == std::string::npos ? std::string::npos : semi - i);
            i = semi == std::string::npos ? s.size() : semi + 1;
            if (part.empty()) continue;
            Clause cl;
            size_t lp = part.find('(');
            cl.name = part.substr(0, lp);
            if (lp != std::string::npos && part.back() == ')') {
                std::string inside = part.substr(lp + 1, part.size() - lp - 2);
                size_t j = 0;
                while (j < inside.size()) {
                    size_t comma = inside.find(',', j);
                    std::string a = inside.substr(
                        j, comma == std::string::npos ? std::string::npos
                                                      : comma - j);
                    if (!a.empty()) cl.args.push_back(a);
                    j = comma == std::string::npos ? inside.size() : comma + 1;
                }
            }
            out.push_back(cl);
        }
        return out;
    };
    std::unordered_map<std::string, std::vector<Clause>> contracts;
    std::unordered_map<std::string, std::vector<std::string>> extern_params;
    for (auto& [name, decl] : externs) {
        std::vector<std::pair<std::string, std::string>> params;
        for (auto& c : decl->children)
            if (c && c->kind == NodeKind::FieldDecl)
                params.push_back({c->value, c->extra});
        for (auto& p : params) extern_params[name].push_back(p.first);
        auto param_type = [&](const std::string& pn) -> std::string {
            for (auto& p : params) if (p.first == pn) return p.second;
            return "";
        };
        auto cit = decl->attrs.find("ffi_contract");
        if (cit == decl->attrs.end()) {
            bool risky = is_raw_ptr(decl->extra2);
            for (auto& p : params)
                // A callback of the wrong shape is already XP2076;
                // do not mask it with a contract warning.
                if (is_raw_ptr(p.second) ||
                    fntype::is_c_callback_type(
                        fntype::strip_qualifiers(p.second)))
                    risky = true;
            if (risky && !is_stdlib_file(decl->span.file))
                warning("XP3018", decl->span,
                        "extern pulse `" + name +
                            "` crosses a pointer or callback with no "
                            "FFI contract",
                        (uint32_t)name.size(),
                        "declare the boundary, e.g. `contract { "
                        "nonnull(p) length(p, n) owner(caller) "
                        "free(none) thread(safe) callback(scoped) }` "
                        "after the signature");
            continue;
        }
        auto clauses = parse_contract(cit->second);
        contracts[name] = clauses;
        auto bad = [&](const std::string& what) {
            error("XP3017", decl->span,
                  "FFI contract of extern pulse `" + name + "`: " + what,
                  (uint32_t)name.size(),
                  "clauses are nonnull(p), nullable(p), length(p, n), "
                  "owner(caller|callee|shared), free(caller|callee|"
                  "none), thread(safe|unsafe|main), callback(scoped|"
                  "stored|none), encoding(utf8|bytes|ascii)");
        };
        for (auto& cl : clauses) {
            if (cl.name == "nonnull" || cl.name == "nullable") {
                if (cl.args.size() != 1 || param_type(cl.args[0]).empty())
                    bad("`" + cl.name + "` must name one parameter");
                else if (!is_raw_ptr(param_type(cl.args[0])) &&
                         fntype::strip_qualifiers(param_type(cl.args[0])) != "str")
                    bad("`" + cl.name + "(" + cl.args[0] +
                        ")` names a parameter that is not a pointer or str");
            } else if (cl.name == "length") {
                if (cl.args.size() != 2)
                    bad("`length` takes (buffer, length) parameters");
                else {
                    std::string bt = param_type(cl.args[0]);
                    std::string lt = fntype::strip_qualifiers(
                        param_type(cl.args[1]));
                    if (bt.empty() || lt.empty())
                        bad("`length` names an unknown parameter");
                    else if (!is_raw_ptr(bt) &&
                             fntype::strip_qualifiers(bt) != "str")
                        bad("`length` buffer `" + cl.args[0] +
                            "` is not a pointer or str parameter");
                    else if (lt != "int" && lt != "usize" && lt != "isize" &&
                             lt != "u64" && lt != "i64" && lt != "u32" &&
                             lt != "i32")
                        bad("`length` count `" + cl.args[1] +
                            "` is not an integer parameter");
                }
            } else if (cl.name == "owner") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "caller" && cl.args[0] != "callee" &&
                     cl.args[0] != "shared"))
                    bad("`owner` must be caller, callee or shared");
            } else if (cl.name == "free") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "caller" && cl.args[0] != "callee" &&
                     cl.args[0] != "none"))
                    bad("`free` must be caller, callee or none");
            } else if (cl.name == "thread") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "safe" && cl.args[0] != "unsafe" &&
                     cl.args[0] != "main"))
                    bad("`thread` must be safe, unsafe or main");
            } else if (cl.name == "callback") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "scoped" && cl.args[0] != "stored" &&
                     cl.args[0] != "none"))
                    bad("`callback` must be scoped, stored or none");
                else if (cl.args[0] != "none") {
                    bool has_cb = false;
                    for (auto& p : params)
                        if (fntype::contains_fn_type(p.second)) has_cb = true;
                    if (!has_cb)
                        bad("`callback(" + cl.args[0] +
                            ")` but no parameter is a callback");
                }
            } else if (cl.name == "encoding") {
                if (cl.args.size() != 1 ||
                    (cl.args[0] != "utf8" && cl.args[0] != "bytes" &&
                     cl.args[0] != "ascii"))
                    bad("`encoding` must be utf8, bytes or ascii");
            } else {
                bad("unknown clause `" + cl.name + "`");
            }
        }
    }

    // ── Echo / task Send+Sync proof (XP3015/16/19, XP3017) ──
    // Two-bit structural summary per type, inferred, never
    // annotated (Rust Reference auto-trait shape): Send = a
    // snapshot may cross into a child task; Sync = sharing is
    // safe (a closure environment shared between tasks, a work
    // closure invoked concurrently, an immutable global).
    // Scalars/str are both; a raw pointer is neither; `ref T`
    // is Send/Sync iff T is Sync; `mut_ref T` is Send iff T is,
    // never Sync; collections/tuples/forge/enum iff every part
    // is, with generic arguments substituted into fields; a
    // closure type is Send but not Sync (its environment box is
    // shared by snapshot copies and may mutate captures — a
    // literal closure is judged by its actual captures below).
    // A top-level ref/mut_ref capture is XP3016 regardless of
    // Sync: a detached child may outlive the borrowed frame.
    struct Binding {
        std::string type;
        ASTNodePtr lambda; // set when bound directly to a closure literal
        std::shared_ptr<std::unordered_map<std::string, Binding>> lambda_scope;
        bool is_param = false;
    };
    using Scope = std::unordered_map<std::string, Binding>;
    // Spawn callees, work-closure argument index, and whether
    // the work closure is invoked concurrently from several
    // tasks (then its captures must be Sync, not merely Send).
    struct SpawnSite { size_t arg; bool shared; };
    static const std::unordered_map<std::string, SpawnSite> kSpawn = {
        {"task_spawn", {0, false}}, {"echo_spawn", {0, false}},
        {"echo_spawn_cancellable", {0, false}},
        {"echo_str_spawn", {0, false}},
        {"echo_str_spawn_cancellable", {0, false}},
        {"echo_float_spawn", {0, false}},
        {"echo_float_spawn_cancellable", {0, false}},
        {"echo_bool_spawn", {0, false}},
        {"echo_bool_spawn_cancellable", {0, false}},
        {"echo_agg_spawn", {0, false}},
        {"echo_agg_spawn_cancellable", {0, false}},
        {"task_map_int", {1, true}},
        {"echo_scope_spawn", {1, false}},
        {"http_server_serve_concurrent", {1, true}},
    };

    struct TypeDecl {
        std::vector<std::string> tparams;
        std::vector<std::pair<std::string, std::string>> fields; // name, type
    };
    std::unordered_map<std::string, TypeDecl> type_decls;
    {
        std::function<void(const ASTNodePtr&)> collect_types =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                if ((n->kind == NodeKind::ForgeDecl ||
                     n->kind == NodeKind::EnumDecl) && !n->value.empty() &&
                    !type_decls.count(n->value)) {
                    TypeDecl td;
                    for (auto& c : n->children) {
                        if (!c) continue;
                        if (c->kind == NodeKind::TypeParamDecl)
                            td.tparams.push_back(c->value);
                        else if (n->kind == NodeKind::ForgeDecl &&
                                 c->kind == NodeKind::FieldDecl &&
                                 !c->extra.empty())
                            td.fields.push_back({c->value, c->extra});
                        else if (n->kind == NodeKind::EnumDecl &&
                                 c->kind == NodeKind::EnumVariant)
                            for (size_t i = 0; i < c->children.size(); i++)
                                if (c->children[i] &&
                                    !c->children[i]->extra.empty())
                                    td.fields.push_back(
                                        {c->value + "[" + std::to_string(i) + "]",
                                         c->children[i]->extra});
                    }
                    type_decls[n->value] = td;
                }
                for (auto& c : n->children) collect_types(c);
            };
        for (auto& n : prog) collect_types(n);
    }
    // Global/const/flux declared types, for immutable-global
    // Sync judgement and type inference.
    std::unordered_map<std::string, std::string> global_types;
    {
        std::function<void(const ASTNodePtr&)> collect_globals =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                if ((n->kind == NodeKind::ConstDecl ||
                     n->kind == NodeKind::FluxDecl ||
                     n->kind == NodeKind::GlobalDecl ||
                     n->kind == NodeKind::AtomDecl ||
                     n->kind == NodeKind::ShadowDecl) &&
                    !n->value.empty() && !n->extra.empty() &&
                    !global_types.count(n->value))
                    global_types[n->value] = n->extra;
                if (n->kind == NodeKind::RealmDecl ||
                    n->kind == NodeKind::Block)
                    for (auto& c : n->children) collect_globals(c);
            };
        for (auto& n : prog) collect_globals(n);
    }

    struct Summary {
        bool send = true, sync = true;
        std::string send_why, sync_why;
    };
    std::unordered_map<std::string, Summary> summary_memo;
    std::function<Summary(const std::string&, std::set<std::string>&, bool&)>
        summarize = [&](const std::string& raw, std::set<std::string>& visiting,
                        bool& cycle_hit) -> Summary {
        std::string t = fntype::trim(raw);
        Summary s;
        if (t.empty() || t == "auto") return s; // unknown: trusted leaf
        auto memo = summary_memo.find(t);
        if (memo != summary_memo.end()) return memo->second;
        std::string q = qualifier_of(t);
        if (q == "ref" || q == "mut_ref" || q == "own") {
            Summary inner = summarize(fntype::strip_qualifiers(t), visiting,
                                      cycle_hit);
            if (q == "own") return inner;
            if (q == "ref") {
                s.send = s.sync = inner.sync;
                if (!inner.sync) {
                    s.send_why = "`ref` is Send only if its referent is Sync: " +
                                 inner.sync_why;
                    s.sync_why = inner.sync_why;
                }
            } else {
                s.send = inner.send;
                s.send_why = inner.send_why;
                s.sync = false;
                s.sync_why = "`mut_ref` is exclusive access and is never Sync";
            }
            return s;
        }
        if (fntype::is_fn_type(t)) {
            s.sync = false;
            s.sync_why = "a closure environment is shared by snapshot "
                         "copies and may mutate its captures";
            return s;
        }
        if (is_raw_ptr(t)) {
            s.send = s.sync = false;
            s.send_why = s.sync_why =
                "a raw pointer has no ownership or synchronization";
            return s;
        }
        if (t == "flux" || t.compare(0, 5, "flux ") == 0 ||
            t.compare(0, 5, "flux<") == 0) {
            s.send = s.sync = false;
            s.send_why = s.sync_why =
                "`flux` is unsynchronized shared mutable state";
            return s;
        }
        auto combine = [&](const std::vector<std::pair<std::string, std::string>>& parts,
                           const std::string& head) {
            for (auto& [label, pt] : parts) {
                Summary p = summarize(pt, visiting, cycle_hit);
                if (!p.send && s.send) {
                    s.send = false;
                    s.send_why = label + " of `" + head + "` is not Send: " +
                                 p.send_why;
                }
                if (!p.sync && s.sync) {
                    s.sync = false;
                    s.sync_why = label + " of `" + head + "` is not Sync: " +
                                 p.sync_why;
                }
            }
        };
        bool memoize = true;
        if (t.size() >= 2 && t.front() == '(' && t.back() == ')') {
            std::vector<std::pair<std::string, std::string>> parts;
            auto elems = fntype::split_top_level(t.substr(1, t.size() - 2));
            for (size_t i = 0; i < elems.size(); i++)
                parts.push_back({"element " + std::to_string(i), elems[i]});
            combine(parts, t);
        } else if (t.size() >= 2 && t.front() == '[' && t.back() == ']') {
            std::string inner = t.substr(1, t.size() - 2);
            size_t semi = inner.rfind(';');
            if (semi != std::string::npos) inner = inner.substr(0, semi);
            combine({{"element", inner}}, t);
        } else {
            std::string head;
            auto targs = split_type_args(t, head);
            std::string bare = bare_type_name(head);
            auto dit = type_decls.find(head);
            if (dit == type_decls.end()) dit = type_decls.find(bare);
            if (dit != type_decls.end()) {
                if (!visiting.insert(t).second) {
                    cycle_hit = true; // coinductive: recursive type
                    return s;
                }
                std::vector<std::pair<std::string, std::string>> parts;
                for (auto& [fname, ftype] : dit->second.fields)
                    parts.push_back(
                        {"field `" + fname + "`",
                         substitute_type_words(ftype, dit->second.tparams, targs)});
                bool before = cycle_hit;
                combine(parts, bare);
                visiting.erase(t);
                memoize = (cycle_hit == before);
            } else if (!targs.empty()) {
                // Vec/Map/Set/Option/Result and unknown generics:
                // the summary is the conjunction of the arguments.
                std::vector<std::pair<std::string, std::string>> parts;
                for (size_t i = 0; i < targs.size(); i++)
                    parts.push_back({"type argument " + std::to_string(i),
                                     targs[i]});
                combine(parts, bare);
            }
            // else: scalar/str/unknown opaque or generic parameter:
            // a trusted leaf (generic instantiation is checked at
            // spawn-capturing call sites below).
        }
        if (memoize && !cycle_hit) summary_memo[t] = s;
        return s;
    };
    auto summary_of = [&](const std::string& t) {
        std::set<std::string> visiting;
        bool cycle = false;
        return summarize(t, visiting, cycle);
    };
    auto mutable_global = [&](const std::string& name) {
        auto* sym = symtab_.lookup(name);
        return sym && sym->kind == SymbolKind::Variable &&
               sym->is_global_storage && sym->is_mutable;
    };
    // Best-effort type of an expression in a scope, for binding
    // inference: `shadow p = &x`, `shadow h = make()`,
    // `shadow q = job.work`, `shadow e = xs[0]` must carry a
    // type the summary can judge, not fall back to trusted.
    std::function<std::string(const ASTNodePtr&, const Scope&)> infer_type =
        [&](const ASTNodePtr& e, const Scope& scope) -> std::string {
        if (!e) return "";
        switch (e->kind) {
            case NodeKind::IntLit: return "int";
            case NodeKind::FloatLit: return "float";
            case NodeKind::BoolLit: return "bool";
            case NodeKind::StringLit:
            case NodeKind::FStringLit: return "str";
            case NodeKind::CharLit: return "char";
            case NodeKind::Identifier: {
                auto it = scope.find(e->value);
                if (it != scope.end() && !it->second.type.empty())
                    return it->second.type;
                auto g = global_types.find(e->value);
                return g == global_types.end() ? "" : g->second;
            }
            case NodeKind::SpawnExpr: return e->value;
            case NodeKind::LambdaExpr:
                return "pulse() -> " +
                       (e->extra2.empty() ? std::string("int") : e->extra2);
            case NodeKind::UnaryOp: {
                if (e->children.empty()) return "";
                std::string inner = infer_type(e->children[0], scope);
                if (e->value == "&")
                    return "*mut " + (inner.empty() ? std::string("int") : inner);
                if (e->value == "*") {
                    size_t p = inner.find("mut ");
                    if (p != std::string::npos) return inner.substr(p + 4);
                    p = inner.find("const ");
                    if (p != std::string::npos) return inner.substr(p + 6);
                    return inner;
                }
                return inner;
            }
            case NodeKind::MemberExpr: {
                if (e->children.empty()) return "";
                std::string obj = infer_type(e->children[0], scope);
                std::string head;
                auto targs = split_type_args(fntype::strip_qualifiers(obj), head);
                std::string bare = bare_type_name(head);
                auto dit = type_decls.find(bare);
                if (dit != type_decls.end())
                    for (auto& [fname, ftype] : dit->second.fields)
                        if (fname == e->value)
                            return substitute_type_words(ftype, dit->second.tparams,
                                                         targs);
                auto fit = forge_fields_.find(bare);
                if (fit != forge_fields_.end()) {
                    auto f = fit->second.find(e->value);
                    if (f != fit->second.end()) {
                        auto tp = forge_tparams_.find(bare);
                        return substitute_type_words(
                            f->second,
                            tp == forge_tparams_.end()
                                ? std::vector<std::string>{}
                                : tp->second,
                            targs);
                    }
                }
                return "";
            }
            case NodeKind::IndexExpr: {
                if (e->children.empty()) return "";
                std::string obj = infer_type(e->children[0], scope);
                std::string head;
                auto targs = split_type_args(fntype::strip_qualifiers(obj), head);
                std::string bare = bare_type_name(head);
                if (bare == "Vec" || bare == "Set")
                    return targs.empty() ? "" : targs[0];
                if (bare == "Map") return targs.size() > 1 ? targs[1] : "";
                if (bare == "str") return "char";
                return "";
            }
            case NodeKind::CallExpr: {
                if (e->children.empty() || !e->children[0]) return "";
                auto& callee = e->children[0];
                if (callee->kind == NodeKind::Identifier) {
                    auto pit = pulses.find(callee->value);
                    if (pit != pulses.end()) return pit->second.ret;
                    auto xit = externs.find(callee->value);
                    if (xit != externs.end()) return xit->second->extra2;
                    return "";
                }
                if (callee->kind == NodeKind::MemberExpr &&
                    !callee->children.empty()) {
                    // Enum construction: Option.Some(x) -> Option<...>
                    auto& obj = callee->children[0];
                    if (obj->kind == NodeKind::Identifier &&
                        type_decls.count(obj->value) &&
                        !scope.count(obj->value))
                        return obj->value;
                    std::string recv = infer_type(obj, scope);
                    std::string bare = bare_type_name(recv);
                    auto mit = methods.find(bare + "::" + callee->value);
                    if (mit != methods.end()) return mit->second.ret;
                    if (callee->value == "len" || callee->value == "size")
                        return "int";
                    if (callee->value == "get" || callee->value == "at" ||
                        callee->value == "first" || callee->value == "last" ||
                        callee->value == "pop") {
                        std::string head;
                        auto targs = split_type_args(
                            fntype::strip_qualifiers(recv), head);
                        return targs.empty() ? "" : targs[0];
                    }
                    return "";
                }
                return "";
            }
            case NodeKind::BinaryOp: {
                if (e->value == "==" || e->value == "!=" || e->value == "<" ||
                    e->value == ">" || e->value == "<=" || e->value == ">=" ||
                    e->value == "&&" || e->value == "||")
                    return "bool";
                return e->children.empty() ? ""
                                           : infer_type(e->children[0], scope);
            }
            default: return "";
        }
    };
    auto binding_of = [&](const ASTNodePtr& decl, const Scope& scope) {
        Binding b;
        b.type = decl->extra;
        ASTNodePtr init = decl->children.empty() ? nullptr : decl->children[0];
        if (b.type.empty() && init) b.type = infer_type(init, scope);
        if (init && init->kind == NodeKind::LambdaExpr) {
            b.lambda = init;
            b.lambda_scope = std::make_shared<Scope>(scope);
        } else if (init && init->kind == NodeKind::Identifier) {
            auto src = scope.find(init->value);
            if (src != scope.end()) {
                b.lambda = src->second.lambda;
                b.lambda_scope = src->second.lambda_scope;
            }
        }
        return b;
    };
    // Root identifier of a place expression (a.b[0] -> a).
    std::function<std::string(const ASTNodePtr&)> place_root =
        [&](const ASTNodePtr& e) -> std::string {
        if (!e) return "";
        if (e->kind == NodeKind::Identifier) return e->value;
        if ((e->kind == NodeKind::MemberExpr ||
             e->kind == NodeKind::IndexExpr) && !e->children.empty())
            return place_root(e->children[0]);
        return "";
    };
    // Does this body mutate the named capture (assign to it or a
    // place under it, call a mutating method on it, or pass it to
    // a mut_ref parameter)? Names declared inside shadow it.
    std::function<bool(const ASTNodePtr&, const std::string&)> mutates_name =
        [&](const ASTNodePtr& root, const std::string& name) {
        std::set<std::string> declared;
        bool found = false;
        std::function<void(const ASTNodePtr&)> rec =
            [&](const ASTNodePtr& n) {
                if (!n || found) return;
                if (n->kind == NodeKind::FieldDecl && n->value == name)
                    declared.insert(name);
                if ((n->kind == NodeKind::AtomDecl ||
                     n->kind == NodeKind::ShadowDecl) && n->value == name) {
                    for (auto& c : n->children) rec(c);
                    declared.insert(name);
                    return;
                }
                if (!declared.count(name)) {
                    if (n->kind == NodeKind::AssignExpr &&
                        n->children.size() >= 2 &&
                        place_root(n->children[0]) == name) {
                        found = true;
                        return;
                    }
                    if (n->kind == NodeKind::CallExpr &&
                        n->children.size() >= 1 && n->children[0] &&
                        n->children[0]->kind == NodeKind::MemberExpr &&
                        lys_mutating_methods().count(n->children[0]->value) &&
                        !n->children[0]->children.empty() &&
                        place_root(n->children[0]->children[0]) == name) {
                        found = true;
                        return;
                    }
                    if (n->kind == NodeKind::CallExpr &&
                        n->children.size() >= 1 && n->children[0] &&
                        n->children[0]->kind == NodeKind::Identifier) {
                        auto pit = pulses.find(n->children[0]->value);
                        if (pit != pulses.end())
                            for (size_t i = 1; i < n->children.size(); i++) {
                                size_t pi = i - 1;
                                if (pi < pit->second.params.size() &&
                                    qualifier_of(pit->second.params[pi].second) ==
                                        "mut_ref" &&
                                    place_root(n->children[i]) == name) {
                                    found = true;
                                    return;
                                }
                            }
                    }
                }
                for (auto& c : n->children) rec(c);
            };
        rec(root);
        return found;
    };

    // Judge one captured binding crossing into a child. `shared`
    // means the capturing closure itself is shared/concurrent,
    // so a mutated aggregate capture is a Sync failure (XP3019)
    // even though a snapshot into one child would be Send.
    std::function<void(const ASTNodePtr&, const Binding&, bool,
                       const ASTNodePtr&)> judge_capture;
    std::function<void(const ASTNodePtr&, const Scope&, const Span&,
                       const std::string&)> judge_closure_shared;
    judge_capture = [&](const ASTNodePtr& use, const Binding& b, bool shared,
                        const ASTNodePtr& work_root) {
        const std::string& name = use->value;
        if (b.lambda) {
            // A literal closure captured into a child shares its
            // environment with the parent: judge its captures.
            judge_closure_shared(b.lambda,
                                 b.lambda_scope ? *b.lambda_scope : Scope{},
                                 use->span, name);
            return;
        }
        std::string q = qualifier_of(b.type);
        Summary s = summary_of(b.type);
        if (q == "ref" || q == "mut_ref" || is_raw_ptr(b.type) || !s.send) {
            error("XP3016", use->span,
                  "task/Echo child captures `" + name + "` of type `" +
                      (b.type.empty() ? std::string("auto") : b.type) +
                      "`: " +
                      ((q == "ref" || q == "mut_ref")
                           ? "a `" + q +
                                 "` alias into parent storage cannot cross "
                                 "into a child task (the child may outlive "
                                 "the borrowed frame)"
                           : "it is not Send (" + s.send_why + ")"),
                  (uint32_t)name.size(),
                  "capture a snapshot copy instead (bind the value with "
                  "`atom` first), share immutable data, or communicate "
                  "through a channel, atomic, mutex or generational handle");
            return;
        }
        if (!s.sync) {
            error("XP3019", use->span,
                  "task/Echo child captures `" + name + "` of type `" +
                      b.type + "`: it is Send but not Sync (" + s.sync_why +
                      "), so sharing it with a child races with the parent",
                  (uint32_t)name.size(),
                  "spawn the closure directly so its captures are judged "
                  "as Send, capture scalars or immutable data, or share "
                  "through a channel, atomic or mutex");
            return;
        }
        if (shared && work_root &&
            mutates_name(work_root, name)) {
            error("XP3019", use->span,
                  "concurrently invoked work closure mutates captured `" +
                      name + "` of type `" + b.type +
                      "`: its environment is shared between tasks and is "
                      "not Sync",
                  (uint32_t)name.size(),
                  "capture scalars or immutable data, give each task its "
                  "own snapshot, or guard the state with a mutex/atomic");
        }
    };
    // A closure value shared between tasks: its environment may
    // be mutated by concurrent calls, so every capture must be
    // Sync and unmutated (scalar/str/read-only aggregate pass).
    judge_closure_shared = [&](const ASTNodePtr& lambda, const Scope& cap_scope,
                               const Span& span, const std::string& name) {
        std::set<std::string> declared;
        std::set<std::string> judged;
        std::function<void(const ASTNodePtr&)> rec =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                switch (n->kind) {
                    case NodeKind::FieldDecl:
                        if (!n->value.empty()) declared.insert(n->value);
                        break;
                    case NodeKind::AtomDecl:
                    case NodeKind::ShadowDecl:
                        for (auto& c : n->children) rec(c);
                        if (!n->value.empty()) declared.insert(n->value);
                        return;
                    case NodeKind::ForStmt:
                        if (!n->value.empty()) declared.insert(n->value);
                        break;
                    case NodeKind::Identifier: {
                        if (declared.count(n->value) ||
                            judged.count(n->value))
                            return;
                        judged.insert(n->value);
                        auto it = cap_scope.find(n->value);
                        if (it != cap_scope.end()) {
                            // Reuse capture judgement in shared mode:
                            // the lambda body is the work root.
                            ASTNodePtr use = n;
                            judge_capture(use, it->second, true, lambda);
                            return;
                        }
                        if (mutable_global(n->value))
                            error("XP3015", n->span,
                                  "shared closure `" + name +
                                      "` touches mutable global `" + n->value +
                                      "`: concurrent calls race on it (data "
                                      "race)",
                                  (uint32_t)n->value.size(),
                                  "share through a channel, atomic or mutex; "
                                  "immutable globals and consts may be read "
                                  "freely");
                        return;
                    }
                    default: break;
                }
                for (auto& c : n->children) rec(c);
            };
        rec(lambda);
        (void)span;
    };

    std::function<void(const ASTNodePtr&, const Scope&,
                       std::set<std::string>&, bool, const std::string&)>
        walk_task;
    std::function<void(const PulseInfo&, std::set<std::string>&)> follow_pulse =
        [&](const PulseInfo& info, std::set<std::string>& visited) {
            if (is_stdlib_file(info.node->span.file)) return;
            std::string key = info.self_type + "::" + info.node->value;
            if (!visited.insert(key).second) return;
            walk_task(info.node, Scope{}, visited, false, info.self_type);
        };
    // Generic pulse whose spawn closure captures a parameter of
    // type-parameter type: the parameter is trusted inside the
    // generic body, so judge the concrete argument at call sites.
    std::unordered_map<std::string,
                       std::vector<std::pair<size_t, std::string>>>
        generic_spawn_params;
    for (auto& [pname, info] : pulses) {
        if (info.tparams.empty()) continue;
        std::set<std::string> tps(info.tparams.begin(), info.tparams.end());
        std::function<void(const ASTNodePtr&)> scan =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                if (n->kind == NodeKind::CallExpr && !n->children.empty() &&
                    n->children[0] &&
                    n->children[0]->kind == NodeKind::Identifier) {
                    auto sp = kSpawn.find(n->children[0]->value);
                    size_t ai = sp == kSpawn.end() ? 0 : 1 + sp->second.arg;
                    if (sp != kSpawn.end() && ai < n->children.size() &&
                        n->children[ai] &&
                        n->children[ai]->kind == NodeKind::LambdaExpr) {
                        std::set<std::string> used;
                        std::function<void(const ASTNodePtr&)> ids =
                            [&](const ASTNodePtr& m) {
                                if (!m) return;
                                if (m->kind == NodeKind::Identifier)
                                    used.insert(m->value);
                                for (auto& c : m->children) ids(c);
                            };
                        ids(n->children[ai]);
                        for (size_t i = 0; i < info.params.size(); i++) {
                            if (!used.count(info.params[i].first)) continue;
                            for (auto& tp : tps)
                                if (info.params[i].second == tp ||
                                    info.params[i].second.find("<" + tp + ">") !=
                                        std::string::npos ||
                                    info.params[i].second.find("<" + tp + ",") !=
                                        std::string::npos ||
                                    info.params[i].second.find(", " + tp + ">") !=
                                        std::string::npos)
                                    generic_spawn_params[pname].push_back({i, tp});
                        }
                    }
                }
                for (auto& c : n->children) scan(c);
            };
        scan(info.node);
    }
    std::function<void(const ASTNodePtr&, const Scope&)> check_generic_call =
        [&](const ASTNodePtr& call, const Scope& scope) {
            if (!call || call->children.empty() || !call->children[0] ||
                call->children[0]->kind != NodeKind::Identifier)
                return;
            auto git = generic_spawn_params.find(call->children[0]->value);
            if (git == generic_spawn_params.end()) return;
            auto pit = pulses.find(call->children[0]->value);
            if (pit == pulses.end()) return;
            for (auto& [pi, tp] : git->second) {
                if (1 + pi >= call->children.size()) continue;
                auto& arg = call->children[1 + pi];
                std::string arg_type = infer_type(arg, scope);
                std::string bound = arg_type;
                std::string ptype = pit->second.params[pi].second;
                if (ptype != tp) {
                    // Vec<T> / Wrap<T>: bind T from the argument's
                    // matching type argument position.
                    std::string ph, ah;
                    auto pargs = split_type_args(ptype, ph);
                    auto aargs = split_type_args(arg_type, ah);
                    bound = "";
                    for (size_t i = 0; i < pargs.size() && i < aargs.size(); i++)
                        if (fntype::trim(pargs[i]) == tp) bound = aargs[i];
                }
                if (bound.empty()) continue;
                Binding b;
                b.type = bound;
                ASTNodePtr use = arg->kind == NodeKind::Identifier
                                     ? arg
                                     : call->children[0];
                // Judge with the argument's span/name shape.
                if (arg->kind == NodeKind::Identifier)
                    judge_capture(arg, b, false, nullptr);
                else {
                    Summary s = summary_of(bound);
                    if (!s.send)
                        error("XP3016", arg->span,
                              "argument of type `" + bound + "` to `" +
                                  call->children[0]->value +
                                  "` is captured by a child task inside it "
                                  "and is not Send (" +
                                  s.send_why + ")",
                              1,
                              "pass a Send value, or restructure so the "
                              "child captures a snapshot of safe data");
                    else if (!s.sync)
                        error("XP3019", arg->span,
                              "argument of type `" + bound + "` to `" +
                                  call->children[0]->value +
                                  "` is captured by a child task inside it "
                                  "and is not Sync (" +
                                  s.sync_why + ")",
                              1,
                              "pass scalars or immutable data, or share "
                              "through a channel, atomic or mutex");
                }
                (void)use;
            }
        };

    // Walk a task body: `enclosing` is the parent scope whose
    // bindings a closure literal captures (empty for a named
    // pulse, whose parameters are its own). Locals declared in
    // the body are tracked with inferred types so a nested
    // spawn is judged against real types, not `auto`.
    walk_task = [&](const ASTNodePtr& root, const Scope& enclosing,
                    std::set<std::string>& visited, bool shared,
                    const std::string& self_type) {
        Scope locals;
        if (root && (root->kind == NodeKind::PulseDecl ||
                     root->kind == NodeKind::AsyncPulseDecl ||
                     root->kind == NodeKind::MethodDecl ||
                     root->kind == NodeKind::LambdaExpr))
            for (auto& c : root->children)
                if (c && c->kind == NodeKind::FieldDecl && !c->value.empty()) {
                    Binding b;
                    b.type = c->value == "self" ? self_type : c->extra;
                    b.is_param = true;
                    locals[c->value] = b;
                }
        // `self` is a local of a named method body, but a
        // capture when the task body is a closure literal.
        if (!self_type.empty() && !locals.count("self") && root &&
            root->kind != NodeKind::LambdaExpr) {
            Binding b;
            b.type = self_type;
            b.is_param = true;
            locals["self"] = b;
        }
        std::function<void(const ASTNodePtr&)> rec =
            [&](const ASTNodePtr& n) {
                if (!n) return;
                switch (n->kind) {
                    case NodeKind::FieldDecl:
                        return;
                    case NodeKind::AtomDecl:
                    case NodeKind::ShadowDecl: {
                        for (auto& c : n->children) rec(c);
                        if (!n->value.empty()) {
                            Scope merged = enclosing;
                            for (auto& [k, v] : locals) merged[k] = v;
                            locals[n->value] = binding_of(n, merged);
                        }
                        return;
                    }
                    case NodeKind::AssignExpr: {
                        for (auto& c : n->children) rec(c);
                        if (n->children.size() >= 2 && n->children[0] &&
                            n->children[0]->kind == NodeKind::Identifier &&
                            (n->value == "=" || n->value.empty())) {
                            Scope merged = enclosing;
                            for (auto& [k, v] : locals) merged[k] = v;
                            Binding b;
                            b.type = infer_type(n->children[1], merged);
                            if (n->children[1]->kind == NodeKind::LambdaExpr) {
                                b.lambda = n->children[1];
                                b.lambda_scope =
                                    std::make_shared<Scope>(merged);
                            }
                            auto old = locals.find(n->children[0]->value);
                            if (b.type.empty() && old != locals.end())
                                b.type = old->second.type;
                            locals[n->children[0]->value] = b;
                        }
                        return;
                    }
                    case NodeKind::ForStmt: {
                        for (auto& c : n->children) rec(c);
                        if (!n->value.empty() && !locals.count(n->value)) {
                            Binding b;
                            b.type = "auto";
                            locals[n->value] = b;
                        }
                        return;
                    }
                    case NodeKind::TupleDestructure: {
                        if (!n->children.empty()) rec(n->children.back());
                        for (size_t i = 0; i + 1 < n->children.size(); i++)
                            if (n->children[i] &&
                                !n->children[i]->value.empty())
                                locals[n->children[i]->value] = Binding{"auto"};
                        return;
                    }
                    case NodeKind::ProbeArm: {
                        auto it = n->attrs.find("bindings");
                        if (it != n->attrs.end()) {
                            std::string s = it->second;
                            size_t j = 0;
                            while (j < s.size()) {
                                size_t comma = s.find(',', j);
                                std::string b = s.substr(
                                    j, comma == std::string::npos
                                           ? std::string::npos
                                           : comma - j);
                                size_t colon = b.find(':');
                                std::string btype = colon == std::string::npos
                                                        ? "auto"
                                                        : b.substr(colon + 1);
                                if (colon != std::string::npos)
                                    b = b.substr(0, colon);
                                if (!b.empty())
                                    locals[b] = Binding{btype};
                                j = comma == std::string::npos
                                        ? s.size() : comma + 1;
                            }
                        }
                        break;
                    }
                    case NodeKind::Identifier: {
                        if (locals.count(n->value)) return;
                        auto enc = enclosing.find(n->value);
                        if (enc != enclosing.end()) {
                            judge_capture(n, enc->second, shared, root);
                            return;
                        }
                        if (mutable_global(n->value)) {
                            error("XP3015", n->span,
                                  "task/Echo child touches mutable global `" +
                                      n->value +
                                      "`: the parent may write it "
                                      "concurrently (data race)",
                                  (uint32_t)n->value.size(),
                                  "pass a snapshot copy into the child, or "
                                  "share through a channel, atomic or mutex; "
                                  "immutable globals and consts may be read "
                                  "freely");
                            return;
                        }
                        auto g = global_types.find(n->value);
                        if (g != global_types.end()) {
                            Summary s = summary_of(g->second);
                            if (!s.sync)
                                error("XP3019", n->span,
                                      "task/Echo child reads global `" +
                                          n->value + "` of type `" + g->second +
                                          "`, which is not Sync (" +
                                          s.sync_why + ")",
                                      (uint32_t)n->value.size(),
                                      "make the global immutable scalar/str "
                                      "data, or share through a channel, "
                                      "atomic or mutex");
                        }
                        return;
                    }
                    case NodeKind::CallExpr: {
                        if (n->children.empty() || !n->children[0]) break;
                        auto& callee = n->children[0];
                        Scope merged = enclosing;
                        for (auto& [k, v] : locals) merged[k] = v;
                        if (callee->kind == NodeKind::Identifier) {
                            const std::string& cname = callee->value;
                            auto sp = kSpawn.find(cname);
                            if (sp != kSpawn.end()) {
                                size_t ai = 1 + sp->second.arg;
                                for (size_t i = 1; i < n->children.size(); i++) {
                                    auto& arg = n->children[i];
                                    if (i != ai || !arg) {
                                        rec(arg);
                                        continue;
                                    }
                                    if (arg->kind == NodeKind::LambdaExpr) {
                                        std::set<std::string> vis = visited;
                                        walk_task(arg, merged, vis,
                                                  sp->second.shared, self_type);
                                    } else if (arg->kind ==
                                               NodeKind::Identifier) {
                                        auto bit = merged.find(arg->value);
                                        if (bit != merged.end() &&
                                            bit->second.lambda) {
                                            std::set<std::string> vis = visited;
                                            walk_task(
                                                bit->second.lambda,
                                                bit->second.lambda_scope
                                                    ? *bit->second.lambda_scope
                                                    : merged,
                                                vis, sp->second.shared,
                                                self_type);
                                        } else {
                                            auto pit = pulses.find(arg->value);
                                            if (pit != pulses.end())
                                                follow_pulse(pit->second,
                                                             visited);
                                            // Forwarded through a parameter:
                                            // trusted boundary (honest limit).
                                        }
                                    } else {
                                        rec(arg);
                                    }
                                }
                                return;
                            }
                            check_generic_call(n, merged);
                            // FFI thread clause enforcement in a child.
                            auto xit = externs.find(cname);
                            if (xit != externs.end() &&
                                !is_stdlib_file(xit->second->span.file)) {
                                auto cit = contracts.find(cname);
                                if (cit != contracts.end()) {
                                    for (auto& cl : cit->second)
                                        if (cl.name == "thread" &&
                                            cl.args.size() == 1 &&
                                            (cl.args[0] == "main" ||
                                             cl.args[0] == "unsafe"))
                                            error(
                                                "XP3017", callee->span,
                                                "extern pulse `" + cname +
                                                    "` declares thread(" +
                                                    cl.args[0] +
                                                    ") in its FFI contract but "
                                                    "is called from a child "
                                                    "task",
                                                (uint32_t)cname.size(),
                                                "call it on the main task, or "
                                                "declare thread(safe) only if "
                                                "the foreign code really is "
                                                "thread-safe");
                                } else {
                                    bool risky = is_raw_ptr(xit->second->extra2);
                                    for (auto& c : xit->second->children)
                                        if (c && c->kind == NodeKind::FieldDecl &&
                                            (is_raw_ptr(c->extra) ||
                                             fntype::is_c_callback_type(
                                                 fntype::strip_qualifiers(
                                                     c->extra))))
                                            risky = true;
                                    if (risky)
                                        warning(
                                            "XP3018", callee->span,
                                            "extern pulse `" + cname +
                                                "` crosses a pointer or "
                                                "callback with no FFI "
                                                "contract and is called from "
                                                "a child task, so its "
                                                "thread-safety is undeclared",
                                            (uint32_t)cname.size(),
                                            "declare `contract { ... "
                                            "thread(safe) }` if the foreign "
                                            "code is thread-safe");
                                }
                            }
                            auto pit = pulses.find(cname);
                            if (pit != pulses.end() &&
                                pit->second.self_type.empty())
                                follow_pulse(pit->second, visited);
                        } else if (callee->kind == NodeKind::MemberExpr &&
                                   !callee->children.empty()) {
                            // Method call: follow the impl body so a
                            // flux touch / thread(main) FFI call in a
                            // method is judged like inline code.
                            std::string recv_type =
                                infer_type(callee->children[0], merged);
                            std::string bare = bare_type_name(recv_type);
                            auto mit = methods.find(bare + "::" + callee->value);
                            if (mit != methods.end()) {
                                follow_pulse(mit->second, visited);
                            } else {
                                auto bit = methods_by_name.find(callee->value);
                                if (bit != methods_by_name.end() &&
                                    bit->second.size() == 1)
                                    follow_pulse(bit->second[0], visited);
                            }
                        }
                        break;
                    }
                    default:
                        break;
                }
                for (auto& c : n->children) rec(c);
            };
        rec(root);
    };

    // General walk with sequential scope threading: find spawn
    // sites, FFI contract call sites and generic instantiations.
    std::function<void(const ASTNodePtr&, Scope&, const std::string&)>
        thread_locals = [&](const ASTNodePtr& n, Scope& scope,
                            const std::string& self_type) {
        if (!n) return;
        if (n->kind == NodeKind::ImplDecl) {
            std::string recv = n->extra.substr(0, n->extra.find('<'));
            size_t cc = recv.rfind("::");
            if (cc != std::string::npos) recv = recv.substr(cc + 2);
            for (auto& c : n->children) thread_locals(c, scope, recv);
            return;
        }
        if (n->kind == NodeKind::PulseDecl ||
            n->kind == NodeKind::AsyncPulseDecl ||
            n->kind == NodeKind::MethodDecl) {
            Scope inner;
            for (auto& c : n->children) {
                if (!c) continue;
                if (c->kind == NodeKind::FieldDecl && !c->value.empty()) {
                    Binding b;
                    b.type = c->value == "self" ? self_type : c->extra;
                    b.is_param = true;
                    inner[c->value] = b;
                } else {
                    thread_locals(c, inner, self_type);
                }
            }
            return;
        }
        if (n->kind == NodeKind::Block) {
            Scope inner = scope;
            for (auto& c : n->children) thread_locals(c, inner, self_type);
            return;
        }
        if ((n->kind == NodeKind::AtomDecl ||
             n->kind == NodeKind::ShadowDecl ||
             n->kind == NodeKind::ConstDecl ||
             n->kind == NodeKind::FluxDecl) && !n->value.empty()) {
            for (auto& c : n->children) thread_locals(c, scope, self_type);
            scope[n->value] = binding_of(n, scope);
            return;
        }
        if (n->kind == NodeKind::AssignExpr && n->children.size() >= 2) {
            thread_locals(n->children[1], scope, self_type);
            if (n->children[0] &&
                n->children[0]->kind == NodeKind::Identifier &&
                (n->value == "=" || n->value.empty())) {
                Binding b;
                b.type = infer_type(n->children[1], scope);
                if (n->children[1]->kind == NodeKind::LambdaExpr) {
                    b.lambda = n->children[1];
                    b.lambda_scope = std::make_shared<Scope>(scope);
                } else if (n->children[1]->kind == NodeKind::Identifier) {
                    auto src = scope.find(n->children[1]->value);
                    if (src != scope.end()) {
                        b.lambda = src->second.lambda;
                        b.lambda_scope = src->second.lambda_scope;
                    }
                }
                auto old = scope.find(n->children[0]->value);
                if (b.type.empty() && old != scope.end())
                    b.type = old->second.type;
                scope[n->children[0]->value] = b;
            }
            return;
        }
        if (n->kind == NodeKind::LambdaExpr) {
            Scope inner = scope;
            for (auto& c : n->children) {
                if (!c) continue;
                if (c->kind == NodeKind::FieldDecl && !c->value.empty()) {
                    Binding b;
                    b.type = c->extra;
                    b.is_param = true;
                    inner[c->value] = b;
                } else {
                    thread_locals(c, inner, self_type);
                }
            }
            return;
        }
        if (n->kind == NodeKind::CallExpr && !n->children.empty() &&
            n->children[0] &&
            n->children[0]->kind == NodeKind::Identifier) {
            const std::string& callee = n->children[0]->value;
            auto sp = kSpawn.find(callee);
            if (sp != kSpawn.end() && is_stdlib_file(n->span.file)) {
                // Stdlib internals are the trusted implementation
                // layer: task_map_int/echo_* forward the caller's
                // work closure into task_spawn, and that closure
                // is judged Sync/Send at the user's call site.
                for (auto& c : n->children) thread_locals(c, scope, self_type);
                return;
            }
            if (sp != kSpawn.end()) {
                size_t ai = 1 + sp->second.arg;
                for (size_t i = 1; i < n->children.size(); i++) {
                    auto& arg = n->children[i];
                    if (i != ai || !arg) {
                        thread_locals(arg, scope, self_type);
                        continue;
                    }
                    // EchoAgg result crosses back to the parent:
                    // its type must be Send/Sync too.
                    if ((callee == "echo_agg_spawn" ||
                         callee == "echo_agg_spawn_cancellable") &&
                        arg->kind == NodeKind::LambdaExpr &&
                        !arg->extra2.empty()) {
                        Summary s = summary_of(arg->extra2);
                        if (!s.send)
                            error("XP3016", arg->span,
                                  "Echo result type `" + arg->extra2 +
                                      "` crosses back from the child task "
                                      "and is not Send (" +
                                      s.send_why + ")",
                                  1,
                                  "return Send data (scalars, str, "
                                  "aggregates of Send fields) from the "
                                  "child");
                        else if (!s.sync)
                            error("XP3019", arg->span,
                                  "Echo result type `" + arg->extra2 +
                                      "` crosses back from the child task "
                                      "and is not Sync (" +
                                      s.sync_why + ")",
                                  1,
                                  "return scalars, str, or aggregates "
                                  "without closure/raw-pointer fields");
                    }
                    if (arg->kind == NodeKind::LambdaExpr) {
                        std::set<std::string> vis;
                        walk_task(arg, scope, vis, sp->second.shared,
                                  self_type);
                    } else if (arg->kind == NodeKind::Identifier) {
                        auto bit = scope.find(arg->value);
                        if (bit != scope.end() && bit->second.lambda) {
                            std::set<std::string> vis;
                            walk_task(bit->second.lambda,
                                      bit->second.lambda_scope
                                          ? *bit->second.lambda_scope
                                          : scope,
                                      vis, sp->second.shared, self_type);
                        } else {
                            auto pit = pulses.find(arg->value);
                            if (pit != pulses.end()) {
                                std::set<std::string> vis;
                                follow_pulse(pit->second, vis);
                            }
                            // A closure forwarded through a parameter
                            // is a trusted boundary (honest limit).
                        }
                    } else {
                        thread_locals(arg, scope, self_type);
                    }
                }
                return;
            }
            check_generic_call(n, scope);
            // FFI contract call-site proof (XP3017).
            auto cit = contracts.find(callee);
            if (cit != contracts.end()) {
                auto& pnames = extern_params[callee];
                auto arg_of = [&](const std::string& pn) -> ASTNodePtr {
                    for (size_t i = 0; i < pnames.size(); i++)
                        if (pnames[i] == pn && 1 + i < n->children.size())
                            return n->children[1 + i];
                    return nullptr;
                };
                for (auto& cl : cit->second) {
                    if (cl.name == "nonnull" && cl.args.size() == 1) {
                        auto arg = arg_of(cl.args[0]);
                        if (arg && (arg->kind == NodeKind::NullLit ||
                                    (arg->kind == NodeKind::IntLit &&
                                     arg->value == "0")))
                            error("XP3017", arg->span,
                                  "call to extern `" + callee +
                                      "` passes null for `" + cl.args[0] +
                                      "`, which its FFI contract "
                                      "declares nonnull",
                                  1,
                                  "pass a live buffer, or change the "
                                  "contract to nullable(" + cl.args[0] +
                                      ") if the C side accepts null");
                    }
                    if (cl.name == "length" && cl.args.size() == 2) {
                        auto arg = arg_of(cl.args[1]);
                        if (arg && arg->kind == NodeKind::UnaryOp &&
                            arg->value == "-" && !arg->children.empty() &&
                            arg->children[0] &&
                            arg->children[0]->kind == NodeKind::IntLit &&
                            arg->children[0]->value != "0")
                            error("XP3017", arg->span,
                                  "call to extern `" + callee +
                                      "` passes a negative length for `" +
                                      cl.args[1] +
                                      "`, violating its FFI contract "
                                      "length(" + cl.args[0] + ", " +
                                      cl.args[1] + ")",
                                  1,
                                  "lengths crossing FFI must be >= 0 "
                                  "and within the buffer");
                    }
                }
            }
        }
        for (auto& c : n->children) thread_locals(c, scope, self_type);
    };
    Scope top;
    for (auto& n : prog) thread_locals(n, top, "");
}

// ── Polonius-style loan solver (XP3020) ──────────────────────
// Research basis: Polonius loan analysis (official book,
// rust-lang.github.io/polonius/rules/loans.html and
// relations.html), Matsakis, "Polonius revisited, part 1"
// (2023), and Rust RFC 2229 (closure captures are precise
// places, judged at the capture point). An origin is the set
// of loans a reference may have
// come from; subset relations between origins are closed
// transitively (Polonius rules R1–R3 in our AST-point form),
// loans flow along program points while their origin is
// live, stop where killed, and a live loan invalidated by a
// conflicting access is an error. XPhage specialises that to
// its snapshot-binding semantics: each local ref/mut_ref
// binding is a loan with its own origin id; a reborrow or a
// conditional origin through calls adds a subset edge from
// the source origin into the loan's origin instead of copying
// place strings, and the solver closes the subset graph by
// fixpoint to get each loan's origin place set. Names are
// resolved to binding identities in a forward scope walk, so
// a shadowed loan in an inner scope is a distinct loan from
// the outer one it shadows (and a shadowed origin place does
// not alias the outer place). Liveness is backward and
// location-sensitive: branches join by union, loops by
// fixpoint, reassignment kills. Mutating the origin while
// the loan is live afterwards, or mutating through a local
// mut_ref loan (a snapshot copy — the write would be
// silently lost), is XP3020. Placeholder origins stand for
// the unknown loans behind ref/mut_ref parameters, self and
// a borrow return: a local loan flowing into a placeholder
// (returned, assigned/stored into a parameter place, or
// handed to a callee summary that stores/escapes that
// parameter) is an illegal subset, XP3021 — the Polonius
// placeholder rule — suppressed where XP3005 already
// reports the same return. A lambda body is its own
// liveness region: captures snapshot by value, so a
// mutation point inside the body invalidates only loans
// declared inside that body (an outer loan's origin is not
// touched by mutating the captured snapshot), and a nested
// lambda capture counts as a use at the capture point.
// Per-point subset step: a straight-line reassignment of a
// mut_ref loan issues a fresh loan identity at that point,
// with subset edges from the new right-hand side only, so
// mutating the old origin afterwards is not judged against
// the new loan (and mutating the new origin is). A
// reassignment inside a branch or loop does not split;
// instead the new right-hand side's origins flow into the
// loan's origin as subset edges, so at the join the loan's
// origin is the union of the origins it may borrow on any
// path (Polonius: an origin is a set of loans, subset
// edges close transitively and propagate to join points
// where the origin is live — rust-lang.github.io/polonius
// loan rules R1-R3, in this AST-point form). Mutating any
// origin in the union while the loan is live afterwards
// is XP3020. When every branch of an if/else reassigns
// the loan (a must-analysis over statement-level plain
// reassignments, nested if/else by intersection), the
// pre-branch origin is killed at the join: a fresh loan
// identity is issued there whose origin is the union of
// the branches' final right-hand sides only, so mutating
// the old origin after the join is legal while mutating
// any branch's new origin stays XP3020 (Polonius loan
// kill at a join where every incoming edge reassigns).
// Inside a branch the union still judges conservatively,
// and a loan reassigned on only some paths keeps the
// full union. The same kill applies at a loop join when
// the loop is guaranteed to run at least once — a `for`
// over a provably non-empty range (literal bounds, or
// bounds naming `const` int declarations whose values
// constant-propagate, Wegman & Zadeck, TOPLAS 1991, in
// this AST-point form; a mutable `shadow`/`flux` bound
// proves nothing), `while true`, or a const-bound
// `while` whose condition constant-propagates true on
// entry (`while N > 0`; a counter declared with a
// const initializer immediately before the loop keeps
// its value at the first check, `shadow i = 0` +
// `while i < N` — a mutation in between proves
// nothing). A const-known `if` condition is the same
// kill at a branch join: the taken side alone reaches
// the join, so `if N < M { r = b }` needs no else arm
// — the
// body definitely reassigns the loan on every path, and
// no break/continue can leave the loop before the
// reassignment (a break after the reassignment is fine:
// that path has overwritten the loan too): every path
// reaching the join has overwritten the loan, so the
// pre-loop origin is dead there. A loop that may run zero
// times keeps the full union.
// Honest bound: subset edges are otherwise body-wide (not
// per-point as in MIR Polonius) and points are AST
// statements, not a CFG; anything unprovable (unknown
// callee) keeps the loan live to the end of its scope.
void SemanticAnalyzer::check_loan_liveness(const Program& prog) {
    struct Origin {
        int id = -1;
        int binding = 0;      // binding identity of the root
        std::string suffix;   // ".field", "[0]", "[]" …
        std::string display;  // place as written, for messages
        bool local = false;   // root is a local binding
        bool placeholder = false;
        bool borrowed = false; // reached through a loan/call
        std::string label;    // placeholder name, for messages
    };
    struct Loan {
        std::string name;
        int origin = -1;      // this loan's origin id
        bool mut = false;
        Span span;
        int lambda_depth = 0;
        std::set<int> places; // origin ids, after subset closure
    };
    struct Binding {
        int id = 0;
        int loan = -1;
        bool is_param = false;
        int placeholder = -1; // placeholder origin id, if any
    };
    struct ResolvedPlace {
        bool ok = false;
        int binding = 0;
        int root_loan = -1;
        bool root_is_param = false;
        bool root_is_local = false;
        int root_placeholder = -1;
        std::string suffix;
        std::string display;
        std::string root;
    };
    // Place path of an expression, "" when not a place. A
    // dynamic index becomes "[]" so it overlaps any element.
    std::function<std::string(const ASTNodePtr&)> place_of =
        [&](const ASTNodePtr& n) -> std::string {
        if (!n) return "";
        if (n->kind == NodeKind::Identifier) return n->value;
        if (n->kind == NodeKind::MemberExpr && !n->children.empty()) {
            std::string base = place_of(n->children[0]);
            return base.empty() ? "" : base + "." + n->value;
        }
        if (n->kind == NodeKind::IndexExpr && n->children.size() >= 2) {
            std::string base = place_of(n->children[0]);
            if (base.empty()) return "";
            auto& idx = n->children[1];
            if (idx && idx->kind == NodeKind::IntLit)
                return base + "[" + idx->value + "]";
            return base + "[]";
        }
        return "";
    };
    auto suffixes_overlap = [](const std::string& a,
                               const std::string& b) {
        // Same binding: paths overlap when one prefixes the
        // other at a path boundary, dynamic index wildcards.
        auto norm = [](std::string p) {
            size_t i = 0;
            while ((i = p.find('[', i)) != std::string::npos) {
                size_t j = p.find(']', i);
                if (j == std::string::npos) break;
                p.replace(i, j - i + 1, "[]");
                i += 2;
            }
            return p;
        };
        return lys_paths_alias("x" + norm(a), "x" + norm(b));
    };

    // Const-bound range guarantee: a `for` over
    // `lo..hi` runs at least once when both bounds are
    // compile-time int constants with lo < hi. Bounds
    // may be literals, `const` declarations (top-level
    // or local, shadowing respected) and +,-,* over
    // those — constant propagation over a flat
    // constant/unknown lattice (Wegman & Zadeck,
    // "Constant Propagation with Conditional Branches",
    // TOPLAS 1991), reduced to lexical scope here: a
    // mutable binding, parameter, loop variable or
    // unprovable initializer is unknown (bottom), never
    // guessed. Recorded per ForStmt node before the
    // loan walk, because the must-analysis asks about a
    // loop inside a branch before the walk enters it.
    using ConstEnv =
        std::map<std::string, std::optional<long long>>;
    std::function<bool(const ASTNodePtr&, const ConstEnv&,
                       long long&)>
        eval_const_int =
            [&](const ASTNodePtr& e, const ConstEnv& env,
                long long& out) -> bool {
        if (!e) return false;
        if (e->kind == NodeKind::IntLit) {
            try {
                size_t used = 0;
                out = std::stoll(e->value, &used);
                return used == e->value.size();
            } catch (...) {
                return false;
            }
        }
        if (e->kind == NodeKind::Identifier) {
            auto it = env.find(e->value);
            if (it == env.end() || !it->second)
                return false;
            out = *it->second;
            return true;
        }
        if (e->kind == NodeKind::UnaryOp &&
            (e->value == "-" || e->value == "+") &&
            e->children.size() == 1) {
            long long v = 0;
            if (!eval_const_int(e->children[0], env, v))
                return false;
            if (e->value == "-") {
                if (v == LLONG_MIN) return false;
                v = -v;
            }
            out = v;
            return true;
        }
        if (e->kind == NodeKind::BinaryOp &&
            (e->value == "+" || e->value == "-" ||
             e->value == "*") &&
            e->children.size() == 2) {
            long long a = 0, b = 0;
            if (!eval_const_int(e->children[0], env, a) ||
                !eval_const_int(e->children[1], env, b))
                return false;
            __int128 r = e->value == "+"
                             ? (__int128)a + b
                             : e->value == "-"
                                   ? (__int128)a - b
                                   : (__int128)a * b;
            if (r < LLONG_MIN || r > LLONG_MAX)
                return false;
            out = (long long)r;
            return true;
        }
        return false;
    };
    // Const-bool condition: a comparison over const
    // ints, a bool literal, or !/&&/|| of those. This
    // is the same flat-lattice constant propagation
    // applied to a branch/loop condition: `while N > 0`
    // and `if N < M` are decided at compile time, so
    // the body/then-branch definitely runs.
    std::function<bool(const ASTNodePtr&, const ConstEnv&,
                       bool&)>
        eval_const_bool =
            [&](const ASTNodePtr& e, const ConstEnv& env,
                bool& out) -> bool {
        if (!e) return false;
        if (e->kind == NodeKind::BoolLit) {
            out = e->value == "true";
            return e->value == "true" ||
                   e->value == "false";
        }
        if (e->kind == NodeKind::UnaryOp &&
            e->value == "!" && e->children.size() == 1) {
            bool v = false;
            if (!eval_const_bool(e->children[0], env, v))
                return false;
            out = !v;
            return true;
        }
        if (e->kind == NodeKind::BinaryOp &&
            e->children.size() == 2) {
            if (e->value == "&&" || e->value == "||") {
                bool a = false, b = false;
                if (!eval_const_bool(e->children[0], env,
                                     a) ||
                    !eval_const_bool(e->children[1], env,
                                     b))
                    return false;
                out = e->value == "&&" ? (a && b)
                                       : (a || b);
                return true;
            }
            if (e->value == "<" || e->value == "<=" ||
                e->value == ">" || e->value == ">=" ||
                e->value == "==" || e->value == "!=") {
                long long a = 0, b = 0;
                if (!eval_const_int(e->children[0], env,
                                    a) ||
                    !eval_const_int(e->children[1], env,
                                    b))
                    return false;
                out = e->value == "<"    ? a < b
                      : e->value == "<=" ? a <= b
                      : e->value == ">"  ? a > b
                      : e->value == ">=" ? a >= b
                      : e->value == "==" ? a == b
                                         : a != b;
                return true;
            }
        }
        return false;
    };
    // Top-level consts, order-independent by fixpoint;
    // a name declared with disagreeing values is
    // poisoned to unknown rather than guessed.
    ConstEnv global_consts;
    {
        std::set<std::string> poisoned;
        for (bool changed = true; changed;) {
            changed = false;
            for (auto& n : prog) {
                if (!n ||
                    n->kind != NodeKind::ConstDecl ||
                    n->value.empty() ||
                    poisoned.count(n->value) ||
                    n->children.empty())
                    continue;
                long long v = 0;
                if (!eval_const_int(n->children[0],
                                    global_consts, v))
                    continue;
                auto it = global_consts.find(n->value);
                if (it == global_consts.end()) {
                    global_consts[n->value] = v;
                    changed = true;
                } else if (!it->second ||
                           *it->second != v) {
                    global_consts[n->value] = std::nullopt;
                    poisoned.insert(n->value);
                    changed = true;
                }
            }
        }
    }
    std::map<const ASTNode*, bool> range_nonempty;
    // `while` whose condition constant-propagates true
    // on entry (const-bound condition, or a counter
    // declared with a const initializer immediately
    // before the loop, so nothing can mutate it before
    // the first condition check): the body runs at
    // least once exactly like `while true`.
    std::map<const ASTNode*, bool> while_guaranteed;
    // `if`/`elif` whose condition constant-propagates:
    // the taken side is known, so the branch join is
    // that side's definite reassignments alone (a
    // derived-bound condition like `if N < M` needs no
    // else arm to kill the pre-branch origin).
    std::map<const ASTNode*, std::optional<bool>>
        if_const;
    std::function<void(const ASTNodePtr&, ConstEnv&)>
        const_scan = [&](const ASTNodePtr& m,
                         ConstEnv& env) {
        if (!m) return;
        if (m->kind == NodeKind::Block) {
            ConstEnv inner = env;
            // Counter-init adjacency: a mutable int
            // binding declared with a const initializer
            // immediately before a `while`/`if` still
            // holds that value at the condition check —
            // no statement in between can mutate it — so
            // `shadow i = 0` + `while i < N` is a
            // const-bound first iteration. Any other
            // statement in between clears the fact.
            std::optional<std::pair<std::string,
                                    long long>>
                prev_init;
            for (auto& c : m->children) {
                if (c && (c->kind ==
                              NodeKind::WhileStmt ||
                          c->kind == NodeKind::IfStmt ||
                          c->kind == NodeKind::ElifStmt) &&
                    prev_init && !c->children.empty()) {
                    ConstEnv cond_env = inner;
                    cond_env[prev_init->first] =
                        prev_init->second;
                    bool v = false;
                    if (eval_const_bool(c->children[0],
                                        cond_env, v)) {
                        if (c->kind ==
                            NodeKind::WhileStmt)
                            while_guaranteed[c.get()] = v;
                        else
                            if_const[c.get()] = v;
                    }
                }
                const_scan(c, inner);
                prev_init.reset();
                if (c &&
                    (c->kind == NodeKind::ShadowDecl ||
                     c->kind == NodeKind::AtomDecl) &&
                    !c->value.empty() &&
                    !c->children.empty()) {
                    long long v = 0;
                    // The initializer was scanned (and
                    // the name poisoned as mutable) by
                    // const_scan above; evaluate it in
                    // the env without this binding by
                    // re-deriving from a copy with the
                    // name removed when it shadowed a
                    // const of the same name is not
                    // attempted — a self-named init is
                    // simply not a counter fact.
                    ConstEnv init_env = inner;
                    init_env.erase(c->value);
                    if (eval_const_int(c->children[0],
                                       init_env, v))
                        prev_init =
                            std::make_pair(c->value, v);
                }
            }
            return;
        }
        if (m->kind == NodeKind::WhileStmt) {
            bool v = false;
            if (!m->children.empty() &&
                eval_const_bool(m->children[0], env, v) &&
                !while_guaranteed.count(m.get()))
                while_guaranteed[m.get()] = v;
            for (auto& c : m->children) {
                ConstEnv inner = env;
                const_scan(c, inner);
            }
            return;
        }
        if (m->kind == NodeKind::IfStmt ||
            m->kind == NodeKind::ElifStmt) {
            bool v = false;
            if (!m->children.empty() &&
                eval_const_bool(m->children[0], env, v) &&
                !if_const.count(m.get()))
                if_const[m.get()] = v;
            for (auto& c : m->children) {
                ConstEnv inner = env;
                const_scan(c, inner);
            }
            return;
        }
        if (m->kind == NodeKind::PulseDecl ||
            m->kind == NodeKind::AsyncPulseDecl ||
            m->kind == NodeKind::MethodDecl) {
            ConstEnv inner = global_consts;
            for (auto& c : m->children) {
                if (c && c->kind == NodeKind::FieldDecl &&
                    !c->value.empty())
                    inner[c->value] = std::nullopt;
            }
            for (auto& c : m->children)
                const_scan(c, inner);
            return;
        }
        if (m->kind == NodeKind::LambdaExpr) {
            ConstEnv inner = env;
            for (auto& c : m->children) {
                if (c && c->kind == NodeKind::FieldDecl &&
                    !c->value.empty())
                    inner[c->value] = std::nullopt;
            }
            for (auto& c : m->children)
                const_scan(c, inner);
            return;
        }
        if (m->kind == NodeKind::ForStmt) {
            bool nonempty = false;
            if (!m->children.empty() && m->children[0] &&
                m->children[0]->kind ==
                    NodeKind::RangeExpr &&
                m->children[0]->children.size() >= 2) {
                long long lo = 0, hi = 0;
                nonempty =
                    eval_const_int(
                        m->children[0]->children[0], env,
                        lo) &&
                    eval_const_int(
                        m->children[0]->children[1], env,
                        hi) &&
                    lo < hi;
            }
            range_nonempty[m.get()] = nonempty;
            ConstEnv inner = env;
            if (!m->value.empty())
                inner[m->value] = std::nullopt;
            for (size_t i = 1; i < m->children.size();
                 i++)
                const_scan(m->children[i], inner);
            return;
        }
        if (m->kind == NodeKind::ProbeArm) {
            ConstEnv inner = env;
            auto bit = m->attrs.find("bindings");
            if (bit != m->attrs.end()) {
                std::string cur;
                for (char ch : bit->second + ",") {
                    if (ch == ',') {
                        if (!cur.empty())
                            inner[cur] = std::nullopt;
                        cur.clear();
                    } else cur += ch;
                }
            }
            for (auto& c : m->children)
                const_scan(c, inner);
            return;
        }
        if ((m->kind == NodeKind::AtomDecl ||
             m->kind == NodeKind::ShadowDecl ||
             m->kind == NodeKind::ConstDecl ||
             m->kind == NodeKind::FluxDecl ||
             m->kind == NodeKind::GlobalDecl) &&
            !m->value.empty()) {
            for (auto& c : m->children)
                const_scan(c, env);
            long long v = 0;
            if (m->kind == NodeKind::ConstDecl &&
                !m->children.empty() &&
                eval_const_int(m->children[0], env, v))
                env[m->value] = v;
            else
                env[m->value] = std::nullopt;
            return;
        }
        for (auto& c : m->children) {
            ConstEnv inner = env;
            const_scan(c, inner);
        }
    };

    std::function<void(const ASTNodePtr&)> visit_decl =
        [&](const ASTNodePtr& n) {
        if (!n) return;
        if ((n->kind == NodeKind::PulseDecl ||
             n->kind == NodeKind::AsyncPulseDecl ||
             n->kind == NodeKind::MethodDecl) && !n->value.empty()) {
            {
                ConstEnv env = global_consts;
                const_scan(n, env);
            }
            std::vector<Origin> origins;
            std::map<std::tuple<int, std::string, bool>, int>
                place_origin;
            std::vector<std::pair<int, int>> subset; // from -> into
            std::vector<Loan> loans;
            std::map<const ASTNode*, ResolvedPlace> resolved;
            std::map<const ASTNode*, int> use_loan;   // identifier
            std::map<const ASTNode*, int> decl_loan;  // decl node
            std::map<const ASTNode*, int> assign_loan; // reassign
            // Loans issued at a join where every incoming
            // path reassigns — all-branch if/else, or a
            // guaranteed-to-run loop whose body definitely
            // reassigns (old origin killed there).
            std::map<const ASTNode*, std::vector<int>>
                join_loans;
            std::map<const ASTNode*, int> lambda_depth_of;
            struct FlowSite {
                int from_origin;   // fresh origin for the value
                int placeholder;   // placeholder it flows into
                Span span;
                std::string what;  // "return", "assignment", …
            };
            std::vector<FlowSite> flow_sites;
            int return_placeholder = -1;
            int next_binding = 1;
            std::map<std::string, int> global_binding;
            auto new_origin = [&]() {
                Origin o;
                o.id = (int)origins.size();
                origins.push_back(o);
                return o.id;
            };
            auto origin_for_place =
                [&](const ResolvedPlace& rp, bool borrowed) {
                auto key = std::make_tuple(rp.binding, rp.suffix,
                                           borrowed);
                auto it = place_origin.find(key);
                if (it != place_origin.end()) return it->second;
                int id = new_origin();
                origins[id].binding = rp.binding;
                origins[id].suffix = rp.suffix;
                origins[id].display = rp.display;
                origins[id].local = rp.root_is_local;
                origins[id].borrowed = borrowed;
                place_origin[key] = id;
                return id;
            };
            // Origin ids an expression's borrow may come from:
            // a place (through a loan: the loan origin's places
            // with the sub-place appended), or a call whose
            // summary return sources name argument expressions
            // (recursively, so conditional origins compose
            // through two calls).
            std::function<void(const ASTNodePtr&, int, bool)>
                expr_flows_into =
                [&](const ASTNodePtr& e, int into, bool borrowed) {
                if (!e) return;
                auto rit = resolved.find(e.get());
                if (rit != resolved.end() && rit->second.ok) {
                    const ResolvedPlace& rp = rit->second;
                    if (rp.root_loan >= 0) {
                        // Reborrow: subset edge from each place
                        // origin of the source loan (suffix
                        // appended) into this origin. The source
                        // loan's places are its subset closure so
                        // far; loans are created in program order
                        // and a reborrow only names earlier loans.
                        int src = loans[rp.root_loan].origin;
                        std::set<int> src_places;
                        // closure of src over current edges
                        std::set<int> seen{src};
                        std::vector<int> work{src};
                        while (!work.empty()) {
                            int cur = work.back(); work.pop_back();
                            if (!origins[cur].display.empty())
                                src_places.insert(cur);
                            for (auto& ed : subset)
                                if (ed.second == cur &&
                                    seen.insert(ed.first).second)
                                    work.push_back(ed.first);
                        }
                        for (int pid : src_places) {
                            ResolvedPlace sub;
                            sub.ok = true;
                            sub.binding = origins[pid].binding;
                            sub.suffix = origins[pid].suffix + rp.suffix;
                            sub.display = origins[pid].display + rp.suffix;
                            sub.root_is_local = origins[pid].local;
                            subset.push_back(
                                {origin_for_place(sub, true), into});
                        }
                    } else {
                        subset.push_back(
                            {origin_for_place(rp, borrowed), into});
                        if (rp.root_placeholder >= 0)
                            subset.push_back(
                                {rp.root_placeholder, into});
                    }
                    return;
                }
                if (e->kind == NodeKind::CallExpr &&
                    !e->children.empty()) {
                    CallInfo info = call_info_of(e);
                    if (info.summary && info.summary->known) {
                        for (int idx :
                             info.summary->return_param_sources)
                            if (idx >= 0 &&
                                (size_t)idx + 1 < e->children.size())
                                expr_flows_into(e->children[idx + 1],
                                                into, true);
                        if (info.summary->return_self &&
                            e->children[0]->kind ==
                                NodeKind::MemberExpr &&
                            !e->children[0]->children.empty())
                            expr_flows_into(
                                e->children[0]->children[0], into,
                                true);
                    }
                }
            };

            // Forward scope walk: resolve names to binding
            // identities, create loans and subset edges.
            std::map<std::string, std::vector<Binding>> scope;
            auto lookup = [&](const std::string& name)
                -> const Binding* {
                auto it = scope.find(name);
                if (it == scope.end() || it->second.empty())
                    return nullptr;
                return &it->second.back();
            };
            // Whole-scope snapshot: a branch may also change
            // a binding's loan identity (reassignment split),
            // and the join must see the pre-branch identity.
            auto snapshot = [&]() { return scope; };
            auto restore =
                [&](const std::map<std::string,
                                   std::vector<Binding>>& snap) {
                    scope = snap;
                };
            int lambda_depth = 0;
            int control_depth = 0;
            // Record a value flowing into a placeholder origin
            // (illegal-subset check after subset closure).
            auto record_flow = [&](const ASTNodePtr& expr,
                                   int placeholder, const Span& span,
                                   const std::string& what) {
                if (!expr || placeholder < 0) return;
                int fresh = new_origin();
                size_t before = subset.size();
                expr_flows_into(expr, fresh, false);
                if (subset.size() == before) return;
                subset.push_back({fresh, placeholder});
                flow_sites.push_back({fresh, placeholder, span, what});
            };
            // Must-analysis: loans definitely reassigned on
            // every path through a block (statement-level
            // plain reassignments; a nested if/else or an
            // exhaustive probe contributes the
            // intersection of its branches/arms; a
            // guaranteed-to-run loop contributes its
            // body's definite reassignments, other loops
            // and a non-exhaustive probe contribute
            // nothing, they may not run). Shared by the
            // all-branch join kill and the guaranteed-loop
            // join kill.
            // A branch/arm that definitely returns never
            // reaches the join, so it is excluded from the
            // join intersection: every path that does reach
            // the join is a remaining branch (Polonius join
            // liveness is over reaching paths only). A
            // break/continue/yield before the return could
            // reach a loop join with the old origin, so any
            // such exit makes the shape conservative.
            // A probe guarantees some arm runs when it is
            // exhaustive: a wildcard arm, both bool arms,
            // or every variant of one enum named (the
            // constructor-coverage case of Maranget's
            // pattern-match exhaustiveness, JFP 2007; no
            // guards exist to make an arm fail, and a
            // missing variant keeps the join union).
            auto probe_exhaustive =
                [&](const ASTNodePtr& m) -> bool {
                if (!m || m->children.size() < 2)
                    return false;
                bool wild = false, bt = false, bf = false;
                bool all_bool = true, all_enum = true;
                std::string enum_name;
                std::set<std::string> covered;
                for (size_t i = 1;
                     i < m->children.size(); i++) {
                    auto& arm = m->children[i];
                    if (!arm) continue;
                    const std::string& v = arm->value;
                    if (v == "_") wild = true;
                    if (v == "true") bt = true;
                    else if (v == "false") bf = true;
                    else all_bool = false;
                    size_t dot = v.rfind('.');
                    if (dot == std::string::npos) {
                        all_enum = false;
                    } else {
                        std::string en =
                            v.substr(0, dot);
                        if (enum_name.empty())
                            enum_name = en;
                        else if (en != enum_name)
                            all_enum = false;
                        covered.insert(
                            v.substr(dot + 1));
                    }
                }
                if (wild) return true;
                if (all_bool && bt && bf) return true;
                if (all_enum && !enum_name.empty()) {
                    auto it =
                        enum_decl_nodes_.find(enum_name);
                    if (it == enum_decl_nodes_.end())
                        it = enum_decl_nodes_.find(
                            bare_type_name(enum_name));
                    if (it != enum_decl_nodes_.end()) {
                        int variants = 0;
                        for (auto& c :
                             it->second->children) {
                            if (!c || c->kind !=
                                          NodeKind::
                                              EnumVariant)
                                continue;
                            variants++;
                            if (!covered.count(c->value))
                                return false;
                        }
                        return variants > 0;
                    }
                }
                return false;
            };
            std::function<bool(const ASTNodePtr&)>
                contains_exit =
                [&](const ASTNodePtr& m) -> bool {
                if (!m) return false;
                if (m->kind == NodeKind::BreakStmt ||
                    m->kind == NodeKind::ContinueStmt ||
                    m->kind == NodeKind::YieldStmt)
                    return true;
                if (m->kind == NodeKind::WhileStmt ||
                    m->kind == NodeKind::ForStmt ||
                    m->kind == NodeKind::LambdaExpr ||
                    m->kind == NodeKind::PulseDecl ||
                    m->kind == NodeKind::AsyncPulseDecl ||
                    m->kind == NodeKind::MethodDecl)
                    return false;
                for (auto& c : m->children)
                    if (contains_exit(c)) return true;
                return false;
            };
            std::function<bool(const ASTNodePtr&)>
                definitely_returns =
                [&](const ASTNodePtr& m) -> bool {
                if (!m) return false;
                if (m->kind == NodeKind::ReturnStmt)
                    return true;
                if (m->kind == NodeKind::Block ||
                    m->kind == NodeKind::ElseStmt ||
                    m->kind == NodeKind::CapsuleBlock ||
                    m->kind == NodeKind::UnsafeBlock) {
                    for (auto& stmt : m->children) {
                        if (contains_exit(stmt))
                            return false;
                        if (definitely_returns(stmt))
                            return true;
                    }
                    return false;
                }
                if (m->kind == NodeKind::IfStmt ||
                    m->kind == NodeKind::ElifStmt) {
                    bool has_else = false;
                    bool any = false;
                    for (size_t i = 1;
                         i < m->children.size(); i++) {
                        auto& br = m->children[i];
                        if (!br) continue;
                        if (br->kind ==
                            NodeKind::ElseStmt)
                            has_else = true;
                        any = true;
                        bool br_returns =
                            (br->kind ==
                                 NodeKind::ElifStmt &&
                             br->children.size() >= 2)
                                ? definitely_returns(
                                      br->children[1])
                                : definitely_returns(br);
                        if (!br_returns) return false;
                    }
                    return has_else && any;
                }
                if (m->kind == NodeKind::ProbeStmt) {
                    bool any = false;
                    for (size_t i = 1;
                         i < m->children.size(); i++) {
                        auto& arm = m->children[i];
                        if (!arm) continue;
                        any = true;
                        bool arm_returns = false;
                        for (auto& c : arm->children) {
                            if (!c || c->kind !=
                                          NodeKind::Block)
                                continue;
                            if (contains_exit(c)) {
                                arm_returns = false;
                                break;
                            }
                            if (definitely_returns(c)) {
                                arm_returns = true;
                                break;
                            }
                        }
                        if (!arm_returns) return false;
                    }
                    return probe_exhaustive(m) && any;
                }
                return false;
            };
            // Does this if-branch (then-block, elif
            // then-block, or else) definitely return?
            auto branch_returns =
                [&](const ASTNodePtr& br) -> bool {
                if (!br) return false;
                if (br->kind == NodeKind::ElifStmt &&
                    br->children.size() >= 2)
                    return definitely_returns(
                        br->children[1]);
                return definitely_returns(br);
            };
            struct DefReassign {
                std::string name;
                int loan = -1;
                int binding = 0;
                std::vector<ASTNodePtr> rhss;
            };
            // Exit-order analysis (defined below, after
            // `definite`): can a break/continue targeting
            // a loop execute before a loan is reassigned.
            struct ExitOrder {
                bool exit_before = false;
                bool def = false;
            };
            std::function<ExitOrder(const ASTNodePtr&,
                                    const std::string&)>
                exit_order;
            // A loop guaranteed to run at least once:
            // `while true`, a const-bound `while` whose
            // condition constant-propagates true on
            // entry (counter-init adjacency included),
            // or `for` over a provably non-empty range
            // (literal or const-bound, recorded by
            // const_scan above).
            auto loop_guaranteed =
                [&](const ASTNodePtr& m) -> bool {
                if (!m || m->children.size() < 2)
                    return false;
                if (m->kind == NodeKind::WhileStmt) {
                    if (m->children[0] &&
                        m->children[0]->kind ==
                            NodeKind::BoolLit &&
                        m->children[0]->value == "true")
                        return true;
                    auto wit =
                        while_guaranteed.find(m.get());
                    return wit != while_guaranteed.end() &&
                           wit->second;
                }
                if (m->kind != NodeKind::ForStmt)
                    return false;
                auto it = range_nonempty.find(m.get());
                return it != range_nonempty.end() &&
                       it->second;
            };
            // Definite reassignments a guaranteed loop
            // contributes to its enclosing branch/block:
            // the body definitely reassigns the loan and
            // no break/continue targeting the loop can
            // leave it first, so every path past the loop
            // has overwritten the loan (the loop-join
            // kill, as a branch contribution). A loop
            // that may run zero times contributes nothing.
            std::function<std::map<std::string,
                                   DefReassign>(
                const ASTNodePtr&)>
                guaranteed_loop_defs;
            std::function<std::map<std::string,
                                   DefReassign>(
                const ASTNodePtr&)>
                definite =
                [&](const ASTNodePtr& blk)
                -> std::map<std::string,
                            DefReassign> {
                std::map<std::string, DefReassign>
                    out;
                if (!blk) return out;
                if (blk->kind == NodeKind::ElseStmt) {
                    for (auto& c : blk->children) {
                        auto sub = definite(c);
                        for (auto& kv : sub)
                            out[kv.first] = kv.second;
                    }
                    return out;
                }
                if (blk->kind == NodeKind::IfStmt ||
                    blk->kind == NodeKind::ElifStmt) {
                    // Const-known condition: only the
                    // taken side reaches the join, so
                    // its definite reassignments are the
                    // join's (no else arm needed when
                    // the condition is provably true; a
                    // provably false condition with a
                    // plain else arm is the else side).
                    {
                        auto cit =
                            if_const.find(blk.get());
                        if (cit != if_const.end() &&
                            cit->second &&
                            blk->children.size() >= 2) {
                            if (*cit->second)
                                return definite(
                                    blk->children[1]);
                            if (blk->kind ==
                                    NodeKind::IfStmt &&
                                blk->children.size() ==
                                    3 &&
                                blk->children[2] &&
                                blk->children[2]->kind ==
                                    NodeKind::ElseStmt)
                                return definite(
                                    blk->children[2]);
                        }
                    }
                    bool has_else = false;
                    std::map<std::string, DefReassign>
                        inter;
                    bool first = true;
                    for (size_t i = 1;
                         i < blk->children.size();
                         i++) {
                        auto& br = blk->children[i];
                        if (br && br->kind ==
                                      NodeKind::ElseStmt)
                            has_else = true;
                        // Elif is a flattened
                        // branch: its then-block is
                        // one path, the following
                        // elif/else children are
                        // the others.
                        // A returning branch never
                        // reaches the join: excluded.
                        if (branch_returns(br))
                            continue;
                        auto sub =
                            (br && br->kind ==
                                       NodeKind::ElifStmt &&
                             br->children.size() >= 2)
                                ? definite(
                                      br->children[1])
                                : definite(br);
                        if (first) {
                            inter = sub;
                            first = false;
                        } else {
                            std::map<std::string,
                                     DefReassign>
                                keep;
                            for (auto& kv : inter)
                                if (sub.count(kv.first)) {
                                    keep[kv.first] =
                                        kv.second;
                                    auto& extra =
                                        sub.at(kv.first)
                                            .rhss;
                                    keep[kv.first]
                                        .rhss.insert(
                                            keep[kv.first]
                                                .rhss.end(),
                                            extra.begin(),
                                            extra.end());
                                }
                            inter = keep;
                        }
                    }
                    return has_else && !first ? inter
                                    : std::map<
                                          std::string,
                                          DefReassign>{};
                }
                if (blk->kind == NodeKind::ProbeStmt) {
                    // Probe-arm join: only an exhaustive
                    // probe (wildcard, both bool arms, or
                    // every enum variant) guarantees some
                    // arm runs, so only then does the
                    // intersection of the
                    // arms' definite reassignments hold at
                    // the join (the same must-analysis as
                    // if/else; Polonius loan liveness at a
                    // join is the union of the paths, and a
                    // loan overwritten on every path is
                    // dead there). A pattern binding shadows
                    // the outer loan of the same name in
                    // its arm, so that arm contributes
                    // nothing for the name.
                    bool has_wildcard =
                        probe_exhaustive(blk);
                    std::map<std::string, DefReassign>
                        inter;
                    bool first = true;
                    for (size_t i = 1;
                         i < blk->children.size(); i++) {
                        auto& arm = blk->children[i];
                        if (!arm) continue;
                        std::map<std::string, DefReassign>
                            sub;
                        for (auto& c : arm->children) {
                            if (!c ||
                                c->kind != NodeKind::Block)
                                continue;
                            auto part = definite(c);
                            for (auto& kv : part)
                                sub[kv.first] = kv.second;
                        }
                        // A returning arm never reaches
                        // the join: excluded.
                        {
                            bool arm_returns = false;
                            for (auto& c : arm->children) {
                                if (!c || c->kind !=
                                              NodeKind::Block)
                                    continue;
                                if (contains_exit(c)) {
                                    arm_returns = false;
                                    break;
                                }
                                if (definitely_returns(c)) {
                                    arm_returns = true;
                                    break;
                                }
                            }
                            if (arm_returns) continue;
                        }
                        auto bit =
                            arm->attrs.find("bindings");
                        if (bit != arm->attrs.end() &&
                            !bit->second.empty()) {
                            size_t start = 0;
                            const std::string& joined =
                                bit->second;
                            while (start <= joined.size()) {
                                size_t comma = joined.find(
                                    ',', start);
                                std::string name =
                                    joined.substr(
                                        start,
                                        comma ==
                                                std::string::
                                                    npos
                                            ? std::string::npos
                                            : comma - start);
                                if (!name.empty())
                                    sub.erase(name);
                                if (comma ==
                                    std::string::npos)
                                    break;
                                start = comma + 1;
                            }
                        }
                        if (first) {
                            inter = sub;
                            first = false;
                        } else {
                            std::map<std::string,
                                     DefReassign>
                                keep;
                            for (auto& kv : inter)
                                if (sub.count(kv.first) &&
                                    sub.at(kv.first).loan ==
                                        kv.second.loan &&
                                    sub.at(kv.first)
                                            .binding ==
                                        kv.second.binding) {
                                    keep[kv.first] =
                                        kv.second;
                                    auto& extra =
                                        sub.at(kv.first)
                                            .rhss;
                                    keep[kv.first]
                                        .rhss.insert(
                                            keep[kv.first]
                                                .rhss.end(),
                                            extra.begin(),
                                            extra.end());
                                }
                            inter = keep;
                        }
                    }
                    return has_wildcard && !first
                               ? inter
                               : std::map<std::string,
                                          DefReassign>{};
                }
                if (blk->kind == NodeKind::UnsafeBlock ||
                    blk->kind == NodeKind::CapsuleBlock)
                    return blk->children.empty()
                               ? out
                               : definite(blk->children[0]);
                if (blk->kind != NodeKind::Block)
                    return out;
                std::set<std::string> declared;
                for (auto& stmt : blk->children) {
                    if (!stmt) continue;
                    if ((stmt->kind ==
                             NodeKind::AtomDecl ||
                         stmt->kind ==
                             NodeKind::ShadowDecl ||
                         stmt->kind ==
                             NodeKind::ConstDecl ||
                         stmt->kind ==
                             NodeKind::FluxDecl) &&
                        !stmt->value.empty()) {
                        declared.insert(stmt->value);
                        out.erase(stmt->value);
                        continue;
                    }
                    if (stmt->kind ==
                            NodeKind::ExprStmt &&
                        !stmt->children.empty() &&
                        stmt->children[0]->kind ==
                            NodeKind::AssignExpr &&
                        stmt->children[0]
                                ->children.size() >= 2) {
                        auto& asg = stmt->children[0];
                        auto& t = asg->children[0];
                        if (t->kind ==
                                NodeKind::Identifier &&
                            !declared.count(t->value) &&
                            (asg->value == "=" ||
                             asg->value.empty())) {
                            if (const Binding* b =
                                    lookup(t->value))
                                if (b->loan >= 0 &&
                                    loans[b->loan].mut)
                                    out[t->value] =
                                        DefReassign{
                                            t->value,
                                            b->loan,
                                            b->id,
                                            {asg->children[1]}};
                        }
                        continue;
                    }
                    if (stmt->kind ==
                            NodeKind::IfStmt ||
                        stmt->kind ==
                            NodeKind::ElifStmt ||
                        stmt->kind ==
                            NodeKind::ProbeStmt) {
                        auto sub = definite(stmt);
                        for (auto& kv : sub)
                            if (!declared.count(kv.first))
                                out[kv.first] = kv.second;
                    }
                    if (stmt->kind ==
                            NodeKind::UnsafeBlock ||
                        stmt->kind ==
                            NodeKind::CapsuleBlock) {
                        auto sub = definite(stmt);
                        for (auto& kv : sub)
                            if (!declared.count(kv.first))
                                out[kv.first] = kv.second;
                    }
                    if (stmt->kind ==
                            NodeKind::WhileStmt ||
                        stmt->kind ==
                            NodeKind::ForStmt) {
                        auto sub =
                            guaranteed_loop_defs(stmt);
                        for (auto& kv : sub)
                            if (!declared.count(kv.first))
                                out[kv.first] = kv.second;
                    }
                }
                return out;
            };
            // Order analysis for the loop-join kill: can a
            // break/continue targeting this loop execute
            // before `name` is plainly reassigned, and does
            // every non-exiting path through the node
            // reassign it? A break after the reassignment
            // still reaches the join with the loan
            // overwritten, so only exits before it block
            // the kill. Nested loops' exits target them,
            // not this loop; a return never reaches the
            // join. Anything unprovable (probe arms,
            // shadowing declarations) stays conservative.
            exit_order =
                [&](const ASTNodePtr& m,
                    const std::string& name) -> ExitOrder {
                if (!m) return {};
                if (m->kind == NodeKind::BreakStmt ||
                    m->kind == NodeKind::ContinueStmt ||
                    m->kind == NodeKind::YieldStmt)
                    return {true, false};
                if (m->kind == NodeKind::WhileStmt ||
                    m->kind == NodeKind::ForStmt) {
                    // Nested guaranteed loop: its exits
                    // target it, not the enclosing loop,
                    // and it definitely reassigns the loan
                    // before any of them exactly when the
                    // loop-join kill applies to it — so
                    // the enclosing loop sees a definite
                    // reassignment with no exit before it.
                    // A loop that may run zero times, or
                    // break before reassigning, contributes
                    // nothing.
                    if (guaranteed_loop_defs(m).count(name))
                        return {false, true};
                    return {};
                }
                if (m->kind == NodeKind::LambdaExpr ||
                    m->kind == NodeKind::PulseDecl ||
                    m->kind == NodeKind::AsyncPulseDecl ||
                    m->kind == NodeKind::ReturnStmt)
                    return {};
                if (m->kind == NodeKind::UnsafeBlock ||
                    m->kind == NodeKind::CapsuleBlock)
                    return m->children.empty()
                               ? ExitOrder{}
                               : exit_order(m->children[0],
                                            name);
                if (m->kind == NodeKind::Block ||
                    m->kind == NodeKind::ElseStmt) {
                    ExitOrder out;
                    for (auto& stmt : m->children) {
                        if (out.def) break;
                        if (stmt &&
                            (stmt->kind ==
                                 NodeKind::AtomDecl ||
                             stmt->kind ==
                                 NodeKind::ShadowDecl ||
                             stmt->kind ==
                                 NodeKind::ConstDecl ||
                             stmt->kind ==
                                 NodeKind::FluxDecl) &&
                            stmt->value == name)
                            break; // shadowed: outer loan
                                   // never reassigned here
                        ExitOrder sub =
                            exit_order(stmt, name);
                        out.exit_before =
                            out.exit_before ||
                            sub.exit_before;
                        out.def = out.def || sub.def;
                    }
                    return out;
                }
                if (m->kind == NodeKind::IfStmt ||
                    m->kind == NodeKind::ElifStmt) {
                    bool has_else = false;
                    bool all_def = m->children.size() >= 2;
                    ExitOrder out;
                    for (size_t i = 1;
                         i < m->children.size(); i++) {
                        auto& br = m->children[i];
                        if (br && br->kind ==
                                      NodeKind::ElseStmt)
                            has_else = true;
                        ExitOrder sub =
                            (br && br->kind ==
                                       NodeKind::ElifStmt &&
                             br->children.size() >= 2)
                                ? exit_order(
                                      br->children[1], name)
                                : exit_order(br, name);
                        // A returning branch never
                        // reaches the loop join either.
                        if (branch_returns(br))
                            sub = {false, true};
                        out.exit_before =
                            out.exit_before ||
                            sub.exit_before;
                        all_def = all_def && sub.def;
                    }
                    out.def = has_else && all_def;
                    return out;
                }
                if (m->kind == NodeKind::ProbeStmt) {
                    // Nested probe join inside a guaranteed
                    // loop: an exhaustive probe always runs
                    // some arm, so the loan is definite
                    // when every arm reassigns it before
                    // any break/continue targeting the
                    // loop; a returning arm never reaches
                    // the join, a pattern binding shadowing
                    // the loan contributes nothing, and a
                    // non-exhaustive probe may run no arm.
                    bool has_wildcard =
                        probe_exhaustive(m);
                    bool all_def = m->children.size() >= 2;
                    ExitOrder out;
                    for (size_t i = 1;
                         i < m->children.size(); i++) {
                        auto& arm = m->children[i];
                        if (!arm) continue;
                        bool shadowed = false;
                        auto bit =
                            arm->attrs.find("bindings");
                        if (bit != arm->attrs.end()) {
                            size_t start = 0;
                            const std::string& joined =
                                bit->second;
                            while (start <= joined.size()) {
                                size_t comma = joined.find(
                                    ',', start);
                                std::string nm =
                                    joined.substr(
                                        start,
                                        comma ==
                                                std::string::
                                                    npos
                                            ? std::string::npos
                                            : comma - start);
                                if (nm == name)
                                    shadowed = true;
                                if (comma ==
                                    std::string::npos)
                                    break;
                                start = comma + 1;
                            }
                        }
                        ExitOrder sub;
                        bool arm_returns = false;
                        for (auto& c : arm->children) {
                            if (!c || c->kind !=
                                          NodeKind::Block)
                                continue;
                            if (contains_exit(c)) {
                                arm_returns = false;
                                break;
                            }
                            if (definitely_returns(c)) {
                                arm_returns = true;
                                break;
                            }
                        }
                        if (arm_returns)
                            sub = {false, true};
                        else if (!shadowed)
                            for (auto& c : arm->children) {
                                if (!c || c->kind !=
                                              NodeKind::Block)
                                    continue;
                                ExitOrder part =
                                    exit_order(c, name);
                                sub.exit_before =
                                    sub.exit_before ||
                                    part.exit_before;
                                sub.def =
                                    sub.def || part.def;
                            }
                        out.exit_before =
                            out.exit_before ||
                            sub.exit_before;
                        all_def = all_def && sub.def;
                    }
                    out.def = has_wildcard && all_def;
                    return out;
                }
                if (m->kind == NodeKind::ExprStmt &&
                    !m->children.empty() &&
                    m->children[0]->kind ==
                        NodeKind::AssignExpr &&
                    m->children[0]->children.size() >= 2) {
                    auto& asg = m->children[0];
                    auto& t = asg->children[0];
                    if (t->kind == NodeKind::Identifier &&
                        t->value == name &&
                        (asg->value == "=" ||
                         asg->value.empty()))
                        return {false, true};
                    return {};
                }
                // Any other statement: an exit nested in it
                // may run before any reassignment it
                // contains.
                ExitOrder out;
                for (auto& c : m->children) {
                    ExitOrder sub = exit_order(c, name);
                    out.exit_before =
                        out.exit_before || sub.exit_before;
                }
                return out;
            };
            guaranteed_loop_defs =
                [&](const ASTNodePtr& m)
                -> std::map<std::string, DefReassign> {
                std::map<std::string, DefReassign> out;
                if (!loop_guaranteed(m)) return out;
                for (auto& kv : definite(m->children[1])) {
                    ExitOrder eo =
                        exit_order(m->children[1], kv.first);
                    if (eo.def && !eo.exit_before)
                        out[kv.first] = kv.second;
                }
                return out;
            };
            // Issue fresh join loans for a guaranteed loop
            // whose body definitely reassigns each loan
            // before any exit targeting the loop.
            auto issue_loop_join =
                [&](const ASTNodePtr& m,
                    const std::map<std::string, DefReassign>&
                        loop_defs) {
                if (m->children.size() < 2) return;
                for (auto& kv : loop_defs) {
                    ExitOrder eo =
                        exit_order(m->children[1], kv.first);
                    if (!eo.def || eo.exit_before) continue;
                    Loan loan;
                    loan.name = kv.first;
                    loan.mut = true;
                    loan.span = m->span;
                    loan.lambda_depth = lambda_depth;
                    loan.origin = new_origin();
                    size_t edges_before = subset.size();
                    for (auto& rhs : kv.second.rhss)
                        expr_flows_into(rhs, loan.origin,
                                        false);
                    if (subset.size() == edges_before)
                        continue;
                    int id = (int)loans.size();
                    loans.push_back(std::move(loan));
                    join_loans[m.get()].push_back(id);
                    auto sit = scope.find(kv.first);
                    if (sit != scope.end() &&
                        !sit->second.empty() &&
                        sit->second.back().id ==
                            kv.second.binding)
                        sit->second.back().loan = id;
                }
            };
            // Block-join kill: a capsule/unsafe block is
            // straight-line, so a loan definitely
            // reassigned on every path through it (plain
            // reassignment, nested branch/probe join,
            // guaranteed loop) is killed at the block
            // exit and the fresh loan's origin is the
            // union of the final right-hand sides. The
            // walk snapshot/restore around the block
            // would otherwise resurrect the pre-block
            // origin. Only at control depth 0; inside a
            // branch/loop the enclosing join's
            // definite() already accounts for the block.
            auto issue_block_join =
                [&](const ASTNodePtr& m) {
                if (m->children.empty()) return;
                for (auto& kv : definite(m)) {
                    ExitOrder eo =
                        exit_order(m->children[0],
                                   kv.first);
                    if (!eo.def || eo.exit_before) continue;
                    Loan loan;
                    loan.name = kv.first;
                    loan.mut = true;
                    loan.span = m->span;
                    loan.lambda_depth = lambda_depth;
                    loan.origin = new_origin();
                    size_t edges_before = subset.size();
                    for (auto& rhs : kv.second.rhss)
                        expr_flows_into(rhs, loan.origin,
                                        false);
                    if (subset.size() == edges_before)
                        continue;
                    int id = (int)loans.size();
                    loans.push_back(std::move(loan));
                    join_loans[m.get()].push_back(id);
                    auto sit = scope.find(kv.first);
                    if (sit != scope.end() &&
                        !sit->second.empty() &&
                        sit->second.back().id ==
                            kv.second.binding)
                        sit->second.back().loan = id;
                }
            };
            std::function<void(const ASTNodePtr&)> walk =
                [&](const ASTNodePtr& m) {
                if (!m) return;
                if (m != n && (m->kind == NodeKind::PulseDecl ||
                               m->kind == NodeKind::AsyncPulseDecl ||
                               m->kind == NodeKind::MethodDecl))
                    return;
                // Record the resolved place of this node under
                // the scope in force here.
                {
                    std::string place = place_of(m);
                    if (!place.empty()) {
                        ResolvedPlace rp;
                        rp.ok = true;
                        rp.display = place;
                        rp.root = lys_place_root(place);
                        rp.suffix = place.substr(rp.root.size());
                        if (const Binding* b = lookup(rp.root)) {
                            rp.binding = b->id;
                            rp.root_loan = b->loan;
                            rp.root_is_param = b->is_param;
                            rp.root_is_local = !b->is_param;
                            rp.root_placeholder = b->placeholder;
                        } else {
                            auto git = global_binding.find(rp.root);
                            if (git == global_binding.end())
                                git = global_binding.emplace(
                                    rp.root, -(int)global_binding.size() - 1).first;
                            rp.binding = git->second;
                        }
                        resolved[m.get()] = rp;
                        if (m->kind == NodeKind::Identifier &&
                            rp.root_loan >= 0)
                            use_loan[m.get()] = rp.root_loan;
                    }
                }
                switch (m->kind) {
                    case NodeKind::Block:
                    case NodeKind::ElseStmt:
                    case NodeKind::QuantumStmt:
                    case NodeKind::VortexStmt: {
                        auto snap = snapshot();
                        for (auto& c : m->children) walk(c);
                        restore(snap);
                        return;
                    }
                    case NodeKind::CapsuleBlock:
                    case NodeKind::UnsafeBlock: {
                        auto snap = snapshot();
                        for (auto& c : m->children) walk(c);
                        restore(snap);
                        if (control_depth == 0)
                            issue_block_join(m);
                        return;
                    }
                    case NodeKind::IfStmt:
                    case NodeKind::ElifStmt:
                    case NodeKind::ProbeStmt: {
                        if (!m->children.empty()) walk(m->children[0]);
                        // All-branch reassign kill: collect,
                        // per branch, the loans definitely
                        // reassigned on every path through
                        // that branch (statement-level plain
                        // reassignments; a nested if/else
                        // contributes the intersection of its
                        // branches; loops contribute
                        // nothing, they may not run). An
                        // exhaustive probe (wildcard, both
                        // bool arms, every enum variant) is
                        // the same join over its arms: some
                        // arm always runs, so a loan
                        // reassigned in every arm is killed
                        // at the join and the fresh loan's
                        // origin is the union of the arms'
                        // right-hand sides (`definite`
                        // already intersected the arms,
                        // pattern shadowing included); a
                        // non-exhaustive probe may run no
                        // arm and the union stays. Only at
                        // control depth 0 — a nested branch
                        // join still unions conservatively.
                        bool all_branch =
                            control_depth == 0 &&
                            ((m->kind == NodeKind::IfStmt &&
                              m->children.size() >= 2) ||
                             (m->kind ==
                                  NodeKind::ProbeStmt &&
                              m->children.size() >= 2));
                        std::vector<std::map<std::string,
                                             DefReassign>>
                            branch_defs;
                        if (all_branch &&
                            m->kind == NodeKind::IfStmt) {
                            // Const-known condition: the
                            // join loan comes from the
                            // taken side alone.
                            auto cit =
                                if_const.find(m.get());
                            if (cit != if_const.end() &&
                                cit->second &&
                                *cit->second) {
                                if (!branch_returns(
                                        m->children[1]))
                                    branch_defs.push_back(
                                        definite(
                                            m->children[1]));
                                all_branch =
                                    !branch_defs.empty();
                            } else if (
                                cit != if_const.end() &&
                                cit->second &&
                                !*cit->second &&
                                m->children.size() == 3 &&
                                m->children[2] &&
                                m->children[2]->kind ==
                                    NodeKind::ElseStmt) {
                                if (!branch_returns(
                                        m->children[2]))
                                    branch_defs.push_back(
                                        definite(
                                            m->children[2]));
                                all_branch =
                                    !branch_defs.empty();
                            } else if (
                                m->children.size() < 3) {
                                all_branch = false;
                            } else {
                            bool has_else = false;
                            for (size_t i = 1;
                                 i < m->children.size(); i++) {
                                auto& br = m->children[i];
                                if (br && br->kind ==
                                              NodeKind::ElseStmt)
                                    has_else = true;
                                // Returning branches never
                                // reach the join.
                                if (branch_returns(br))
                                    continue;
                                branch_defs.push_back(
                                    (br && br->kind ==
                                               NodeKind::ElifStmt &&
                                     br->children.size() >= 2)
                                        ? definite(br->children[1])
                                        : definite(br));
                            }
                            all_branch = has_else;
                            }
                        } else if (all_branch) {
                            all_branch =
                                probe_exhaustive(m);
                            if (all_branch)
                                branch_defs.push_back(
                                    definite(m));
                        }
                        control_depth++;
                        for (size_t i = 1; i < m->children.size(); i++) {
                            auto snap = snapshot();
                            walk(m->children[i]);
                            restore(snap);
                        }
                        control_depth--;
                        if (all_branch && !branch_defs.empty()) {
                            // Loans reassigned on every branch:
                            // issue a fresh loan at the join
                            // whose origin is the union of the
                            // branches' final right-hand sides;
                            // the pre-branch origin is killed.
                            for (auto& kv : branch_defs[0]) {
                                bool every = true;
                                for (size_t i = 1;
                                     i < branch_defs.size(); i++)
                                    if (!branch_defs[i].count(
                                            kv.first) ||
                                        branch_defs[i]
                                                .at(kv.first)
                                                .loan != kv.second.loan)
                                        every = false;
                                if (!every) continue;
                                Loan loan;
                                loan.name = kv.first;
                                loan.mut = true;
                                loan.span = m->span;
                                loan.lambda_depth = lambda_depth;
                                loan.origin = new_origin();
                                size_t edges_before = subset.size();
                                for (auto& bd : branch_defs)
                                    for (auto& rhs :
                                         bd.at(kv.first).rhss)
                                        expr_flows_into(
                                            rhs, loan.origin,
                                            false);
                                if (subset.size() == edges_before)
                                    continue;
                                int id = (int)loans.size();
                                loans.push_back(std::move(loan));
                                join_loans[m.get()].push_back(id);
                                auto sit = scope.find(kv.first);
                                if (sit != scope.end() &&
                                    !sit->second.empty() &&
                                    sit->second.back().id ==
                                        kv.second.binding)
                                    sit->second.back().loan = id;
                            }
                        }
                        return;
                    }
                    case NodeKind::WhileStmt: {
                        if (!m->children.empty()) walk(m->children[0]);
                        // Loop-join kill, `while true` form:
                        // the body runs at least once, so
                        // when it definitely reassigns a
                        // loan before any break/continue
                        // targeting the loop, every path
                        // reaching the join has overwritten
                        // it and the pre-loop origin is dead
                        // there. Any other condition may run
                        // zero times and keeps the union.
                        // Only at control depth 0.
                        std::map<std::string, DefReassign>
                            loop_defs;
                        bool guaranteed =
                            control_depth == 0 &&
                            loop_guaranteed(m);
                        if (guaranteed)
                            loop_defs =
                                definite(m->children[1]);
                        control_depth++;
                        auto snap = snapshot();
                        for (size_t i = 1;
                             i < m->children.size(); i++)
                            walk(m->children[i]);
                        restore(snap);
                        control_depth--;
                        if (guaranteed)
                            issue_loop_join(m, loop_defs);
                        return;
                    }
                    case NodeKind::ForStmt: {
                        if (!m->children.empty()) walk(m->children[0]);
                        // Loop-join kill: a `for` over a
                        // provably non-empty range runs its
                        // body at least once. When the body
                        // definitely reassigns a loan on
                        // every path and no break/continue
                        // targeting this loop can leave it
                        // first, every path reaching the join
                        // has overwritten the loan, so the
                        // pre-loop origin is killed there
                        // (fresh loan, body RHS origins
                        // only). Only at control depth 0; a
                        // loop that may run zero times keeps
                        // the branch-join union.
                        std::map<std::string, DefReassign>
                            loop_defs;
                        bool guaranteed =
                            control_depth == 0 &&
                            loop_guaranteed(m);
                        if (guaranteed)
                            loop_defs = definite(
                                m->children[1]);
                        control_depth++;
                        auto snap = snapshot();
                        if (!m->value.empty())
                            scope[m->value].push_back(
                                Binding{next_binding++, -1, false});
                        for (size_t i = 1; i < m->children.size(); i++)
                            walk(m->children[i]);
                        restore(snap);
                        control_depth--;
                        if (guaranteed)
                            issue_loop_join(m, loop_defs);
                        return;
                    }
                    case NodeKind::ProbeArm: {
                        auto snap = snapshot();
                        auto bit = m->attrs.find("bindings");
                        if (bit != m->attrs.end()) {
                            std::string cur;
                            for (char ch : bit->second + ",") {
                                if (ch == ',') {
                                    if (!cur.empty())
                                        scope[cur].push_back(Binding{
                                            next_binding++, -1, false});
                                    cur.clear();
                                } else cur += ch;
                            }
                        }
                        for (auto& c : m->children) walk(c);
                        restore(snap);
                        return;
                    }
                    case NodeKind::LambdaExpr: {
                        auto snap = snapshot();
                        int saved_control = control_depth;
                        control_depth = 0;
                        lambda_depth++;
                        lambda_depth_of[m.get()] = lambda_depth;
                        for (auto& c : m->children) {
                            if (c && c->kind == NodeKind::FieldDecl &&
                                !c->value.empty())
                                scope[c->value].push_back(Binding{
                                    next_binding++, -1, true});
                            else
                                walk(c);
                        }
                        lambda_depth--;
                        control_depth = saved_control;
                        restore(snap);
                        return;
                    }
                    case NodeKind::AtomDecl:
                    case NodeKind::ShadowDecl:
                    case NodeKind::ConstDecl:
                    case NodeKind::FluxDecl: {
                        if (!m->children.empty()) walk(m->children[0]);
                        Binding b{next_binding++, -1, false};
                        std::string q = qualifier_of(m->extra);
                        if ((q == "ref" || q == "mut_ref") &&
                            !m->value.empty() && !m->children.empty()) {
                            Loan loan;
                            loan.name = m->value;
                            loan.mut = q == "mut_ref";
                            loan.span = m->span;
                            loan.lambda_depth = lambda_depth;
                            loan.origin = new_origin();
                            size_t edges_before = subset.size();
                            expr_flows_into(m->children[0],
                                            loan.origin, false);
                            if (subset.size() > edges_before) {
                                b.loan = (int)loans.size();
                                decl_loan[m.get()] = b.loan;
                                loans.push_back(std::move(loan));
                            }
                        }
                        if (!m->value.empty())
                            scope[m->value].push_back(b);
                        return;
                    }
                    case NodeKind::ReturnStmt:
                    case NodeKind::YieldStmt: {
                        for (auto& c : m->children) walk(c);
                        if (return_placeholder >= 0 &&
                            !m->children.empty())
                            record_flow(m->children[0],
                                        return_placeholder, m->span,
                                        "return");
                        return;
                    }
                    case NodeKind::AssignExpr: {
                        for (auto& c : m->children) walk(c);
                        if (m->children.size() >= 2) {
                            auto rit = resolved.find(
                                m->children[0].get());
                            if (rit != resolved.end() &&
                                rit->second.root_placeholder >= 0)
                                record_flow(m->children[1],
                                            rit->second.root_placeholder,
                                            m->span, "assignment");
                            // Per-point subset step: a
                            // straight-line reassignment of a
                            // mut_ref loan issues a fresh loan
                            // at this point, subset edges from
                            // the new right-hand side only.
                            // Later uses resolve to the new
                            // loan; the old loan is killed
                            // here by liveness. Inside a
                            // branch/loop there is no split:
                            // the new origins flow into the
                            // existing loan's origin, so the
                            // join sees the union of origins
                            // the loan may borrow.
                            auto& target = m->children[0];
                            bool plain =
                                target->kind ==
                                    NodeKind::Identifier &&
                                (m->value == "=" ||
                                 m->value.empty());
                            if (plain && control_depth == 0 &&
                                rit != resolved.end() &&
                                rit->second.root_loan >= 0 &&
                                loans[rit->second.root_loan].mut) {
                                Loan loan;
                                loan.name = target->value;
                                loan.mut = true;
                                loan.span = m->span;
                                loan.lambda_depth = lambda_depth;
                                loan.origin = new_origin();
                                size_t edges_before = subset.size();
                                expr_flows_into(m->children[1],
                                                loan.origin, false);
                                if (subset.size() > edges_before) {
                                    int id = (int)loans.size();
                                    loans.push_back(std::move(loan));
                                    assign_loan[m.get()] = id;
                                    auto sit = scope.find(
                                        target->value);
                                    if (sit != scope.end() &&
                                        !sit->second.empty() &&
                                        sit->second.back().id ==
                                            rit->second.binding)
                                        sit->second.back().loan = id;
                                }
                            } else if (plain && control_depth > 0 &&
                                       rit != resolved.end() &&
                                       rit->second.root_loan >= 0) {
                                // Branch/loop join union: the
                                // loan may still borrow its old
                                // origin (branch not taken) or
                                // the new one (taken), so both
                                // flow into its origin.
                                expr_flows_into(
                                    m->children[1],
                                    loans[rit->second.root_loan]
                                        .origin,
                                    false);
                            }
                        }
                        return;
                    }
                    case NodeKind::CallExpr: {
                        for (auto& c : m->children) walk(c);
                        if (!m->children.empty() && m->children[0]) {
                            auto& callee = m->children[0];
                            // Storing builtin/method on a
                            // placeholder receiver: x.push(r).
                            if (callee->kind == NodeKind::MemberExpr &&
                                callee->children.size() >= 1 &&
                                lys_mutating_methods().count(
                                    callee->value)) {
                                auto rit = resolved.find(
                                    callee->children[0].get());
                                if (rit != resolved.end() &&
                                    rit->second.root_placeholder >= 0)
                                    for (size_t i = 1;
                                         i < m->children.size(); i++)
                                        record_flow(
                                            m->children[i],
                                            rit->second.root_placeholder,
                                            m->span, "store");
                            }
                            // Callee summary stores/escapes the
                            // parameter: the argument flows into
                            // the callee's placeholder.
                            CallInfo info = call_info_of(m);
                            if (info.summary && info.summary->known) {
                                for (size_t i = 1;
                                     i < m->children.size(); i++) {
                                    int pi = (int)i - 1;
                                    const auto& sum = *info.summary;
                                    if (sum.escapes_params.count(pi) ||
                                        sum.stores_params.count(pi) ||
                                        sum.stores_params_into.count(pi)) {
                                        int ph = new_origin();
                                        origins[ph].placeholder = true;
                                        origins[ph].label =
                                            "stored parameter of `" +
                                            (callee->kind ==
                                                 NodeKind::Identifier
                                                 ? callee->value
                                                 : callee->value) +
                                            "`";
                                        record_flow(m->children[i], ph,
                                                    m->span, "call");
                                    }
                                }
                            }
                        }
                        return;
                    }
                    default:
                        for (auto& c : m->children) walk(c);
                        return;
                }
            };
            // Parameters (and self) are bindings in force for
            // the whole body. A ref/mut_ref parameter (and
            // self) gets a placeholder origin: the unknown
            // loans behind it. A borrow return gets one too.
            for (auto& c : n->children) {
                if (!c || c->kind != NodeKind::FieldDecl ||
                    c->value.empty())
                    continue;
                Binding b{next_binding++, -1, true, -1};
                std::string q = qualifier_of(c->extra);
                if (q == "ref" || q == "mut_ref" ||
                    c->value == "self") {
                    b.placeholder = new_origin();
                    origins[b.placeholder].placeholder = true;
                    origins[b.placeholder].label =
                        c->value == "self"
                            ? std::string("self")
                            : "parameter `" + c->value + "`";
                }
                scope[c->value].push_back(b);
            }
            {
                std::string rq = qualifier_of(n->extra2);
                if (rq == "ref" || rq == "mut_ref") {
                    return_placeholder = new_origin();
                    origins[return_placeholder].placeholder = true;
                    origins[return_placeholder].label = "return";
                }
            }
            for (auto& c : n->children)
                if (c && c->kind == NodeKind::Block) walk(c);
            if (loans.empty() && flow_sites.empty()) return;

            // Subset closure (R1–R3 fixpoint): each loan's
            // origin place set is every place origin that flows
            // into its origin, transitively.
            for (auto& loan : loans) {
                std::set<int> seen{loan.origin};
                std::vector<int> work{loan.origin};
                while (!work.empty()) {
                    int cur = work.back(); work.pop_back();
                    if (!origins[cur].display.empty())
                        loan.places.insert(cur);
                    for (auto& ed : subset)
                        if (ed.second == cur &&
                            seen.insert(ed.first).second)
                            work.push_back(ed.first);
                }
            }

            // Illegal subset (XP3021): a local place origin in
            // the subset closure of a value flowing into a
            // placeholder means a local loan would outlive its
            // origin. XP3005 already reporting the same line
            // (return of a local borrow) suppresses the
            // duplicate.
            {
                std::set<std::pair<uint32_t, int>> reported_flow;
                for (auto& site : flow_sites) {
                    std::set<int> seen{site.from_origin};
                    std::vector<int> work{site.from_origin};
                    const Origin* local_place = nullptr;
                    while (!work.empty() && !local_place) {
                        int cur = work.back(); work.pop_back();
                        if (origins[cur].local &&
                            origins[cur].borrowed &&
                            !origins[cur].display.empty()) {
                            local_place = &origins[cur];
                            break;
                        }
                        for (auto& ed : subset)
                            if (ed.second == cur &&
                                seen.insert(ed.first).second)
                                work.push_back(ed.first);
                    }
                    if (!local_place) continue;
                    bool xp3005_same_line = false;
                    for (auto& d : diags_)
                        if (d.code == "XP3005" &&
                            d.span.file == site.span.file &&
                            d.span.line == site.span.line)
                            xp3005_same_line = true;
                    if (xp3005_same_line) continue;
                    if (!reported_flow.insert(
                            {site.span.line, site.placeholder}).second)
                        continue;
                    error("XP3021", site.span,
                          "local loan of `" + local_place->display +
                          "` flows into placeholder origin `" +
                          origins[site.placeholder].label +
                          "` (" + site.what + "): the borrow would "
                          "outlive `" + local_place->display +
                          "`, which is destroyed when this pulse "
                          "returns",
                          7,
                          "return or store a borrow of a "
                          "parameter, self or a global instead, or "
                          "bind a plain copy of `" +
                          local_place->display +
                          "` when the value itself is what should "
                          "escape");
                }
            }

            std::set<std::pair<int, uint32_t>> reported;
            auto report = [&](int li, const Span& span,
                              const std::string& what,
                              const std::string& help) {
                const Loan& loan = loans[li];
                if (!reported.insert({li, span.line}).second) return;
                error("XP3020", span, what,
                      (uint32_t)loan.name.size(), help,
                      loan.span,
                      "loan `" + loan.name + "` issued here");
            };
            // Loans used in a subtree, by resolved identity,
            // restricted to loans declared at `only_depth`. A
            // lambda capture of such a loan counts as a use at
            // the capture point; a loan declared inside a
            // nested lambda does not.
            std::function<void(const ASTNodePtr&, std::set<int>&,
                               int, int)>
                uses_of = [&](const ASTNodePtr& m, std::set<int>& out,
                              int depth, int only_depth) {
                if (!m) return;
                if (m->kind == NodeKind::PulseDecl ||
                    m->kind == NodeKind::AsyncPulseDecl ||
                    m->kind == NodeKind::MethodDecl)
                    return;
                if (m->kind == NodeKind::LambdaExpr) {
                    for (auto& c : m->children)
                        if (!c || c->kind != NodeKind::FieldDecl)
                            uses_of(c, out, depth + 1, only_depth);
                    return;
                }
                if (m->kind == NodeKind::Identifier) {
                    auto it = use_loan.find(m.get());
                    if (it != use_loan.end() &&
                        loans[it->second].lambda_depth == only_depth)
                        out.insert(it->second);
                    return;
                }
                if (m->kind == NodeKind::AssignExpr &&
                    m->children.size() >= 2) {
                    auto& t = m->children[0];
                    bool plain = t->kind == NodeKind::Identifier &&
                                 (m->value == "=" || m->value.empty());
                    if (!plain) uses_of(t, out, depth, only_depth);
                    uses_of(m->children[1], out, depth, only_depth);
                    return;
                }
                for (auto& c : m->children) uses_of(c, out, depth, only_depth);
            };
            // Check mutations in one expression/statement
            // against the loans live after it. `depth` is the
            // lambda nesting of the body being checked: only
            // loans declared at that depth are judged here.
            // A lambda body is its own loan-liveness region —
            // captures snapshot by value, so mutating a
            // captured origin inside the body touches the
            // snapshot, not an outer loan's origin, while a
            // loan declared inside the body can be invalidated
            // by a mutation point inside the same body.
            std::function<void(const ASTNodePtr&,
                               const std::set<int>&, int)>
                check_mutations =
                [&](const ASTNodePtr& m,
                    const std::set<int>& live_after, int depth) {
                if (!m) return;
                if (m->kind == NodeKind::PulseDecl ||
                    m->kind == NodeKind::AsyncPulseDecl ||
                    m->kind == NodeKind::MethodDecl)
                    return;
                if (m->kind == NodeKind::LambdaExpr) {
                    auto dit = lambda_depth_of.find(m.get());
                    int body_depth = dit == lambda_depth_of.end()
                                         ? depth + 1 : dit->second;
                    if (!m->children.empty()) {
                        auto& body = m->children.back();
                        if (body &&
                            body->kind == NodeKind::Block) {
                            std::set<int> live;
                            for (auto it = body->children.rbegin();
                                 it != body->children.rend();
                                 ++it) {
                                check_mutations(*it, live,
                                                body_depth);
                                // Declaration issues the loan;
                                // plain reassignment kills it.
                                auto dl = decl_loan.find(it->get());
                                if (dl != decl_loan.end())
                                    live.erase(dl->second);
                                if ((*it)->kind ==
                                        NodeKind::ExprStmt &&
                                    !(*it)->children.empty() &&
                                    (*it)->children[0]->kind ==
                                        NodeKind::AssignExpr &&
                                    (*it)->children[0]
                                            ->children.size() >= 2) {
                                    auto& t = (*it)->children[0]
                                                  ->children[0];
                                    if (t->kind ==
                                            NodeKind::Identifier &&
                                        ((*it)->children[0]->value ==
                                             "=" ||
                                         (*it)->children[0]->value
                                             .empty())) {
                                        auto rit =
                                            resolved.find(t.get());
                                        if (rit != resolved.end() &&
                                            rit->second.root_loan >= 0)
                                            live.erase(
                                                rit->second.root_loan);
                                    }
                                }
                                uses_of(*it, live, body_depth,
                                        body_depth);
                                if ((*it)->kind ==
                                        NodeKind::ExprStmt &&
                                    !(*it)->children.empty()) {
                                    auto al = assign_loan.find(
                                        (*it)->children[0].get());
                                    if (al != assign_loan.end())
                                        live.erase(al->second);
                                }
                            }
                        } else if (body) {
                            check_mutations(body, {}, body_depth);
                        }
                    }
                    return;
                }
                auto check_place = [&](const ASTNodePtr& node,
                                       const Span& span,
                                       const char* how) {
                    auto rit = resolved.find(node.get());
                    if (rit == resolved.end() || !rit->second.ok)
                        return;
                    const ResolvedPlace& rp = rit->second;
                    for (size_t li = 0; li < loans.size(); li++) {
                        const Loan& loan = loans[li];
                        if (loan.lambda_depth != depth) continue;
                        if (rp.root_loan == (int)li) {
                            if (loan.mut && !loan.places.empty()) {
                                const std::string& origin =
                                    origins[*loan.places.begin()].display;
                                report((int)li, span,
                                    "mutating through local `mut_ref` "
                                    "loan `" + loan.name +
                                    "` would be a lost write: a local "
                                    "borrow binding is a snapshot, "
                                    "not an alias of `" + origin + "`",
                                    "mutate `" + origin +
                                    "` directly, pass it as "
                                    "`mut_ref` to a pulse, or bind a "
                                    "plain copy (`shadow copy = " +
                                    origin + "`) when a local copy is "
                                    "what you want");
                            }
                            continue;
                        }
                        if (!live_after.count((int)li)) continue;
                        for (int pid : loan.places) {
                            const Origin& o = origins[pid];
                            if (o.binding == rp.binding &&
                                suffixes_overlap(o.suffix, rp.suffix))
                                report((int)li, span,
                                    std::string(how) + " `" +
                                    rp.display + "` while loan `" +
                                    loan.name + "` of `" + o.display +
                                    "` is still live: the loan "
                                    "would observe stale storage",
                                    "use `" + loan.name +
                                    "` before this mutation, "
                                    "re-borrow after it, or bind a "
                                    "plain copy before mutating");
                        }
                    }
                };
                if (m->kind == NodeKind::AssignExpr &&
                    m->children.size() >= 2) {
                    auto& t = m->children[0];
                    bool plain_ident =
                        t->kind == NodeKind::Identifier &&
                        (m->value == "=" || m->value.empty());
                    if (!plain_ident)
                        check_place(t, t->span, "mutating");
                    else {
                        auto rit = resolved.find(t.get());
                        if (rit == resolved.end() ||
                            rit->second.root_loan < 0)
                            check_place(t, t->span, "assigning");
                    }
                    // The fresh loan a reassignment issues
                    // is not live during its own right-hand
                    // side.
                    auto live_rhs = live_after;
                    auto al = assign_loan.find(m.get());
                    if (al != assign_loan.end())
                        live_rhs.erase(al->second);
                    check_mutations(m->children[1], live_rhs, depth);
                    return;
                }
                if (m->kind == NodeKind::CallExpr &&
                    !m->children.empty() && m->children[0]) {
                    auto& callee = m->children[0];
                    CallInfo info = call_info_of(m);
                    if (callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty()) {
                        bool mutating =
                            lys_mutating_methods().count(
                                callee->value) > 0;
                        if (!mutating) {
                            const PulseSummary* found = nullptr;
                            bool ambiguous = false;
                            for (auto& kv : method_sigs_) {
                                size_t cc = kv.first.rfind("::");
                                if (cc != std::string::npos &&
                                    kv.first.substr(cc + 2) ==
                                        callee->value) {
                                    if (found) ambiguous = true;
                                    found = &kv.second.summary;
                                }
                            }
                            if (found && !ambiguous && found->known &&
                                found->mutates_self)
                                mutating = true;
                            if (info.summary && info.summary->known &&
                                info.summary->mutates_self)
                                mutating = true;
                        }
                        if (mutating)
                            check_place(callee->children[0],
                                        callee->span, "mutating");
                    }
                    for (size_t i = 1; i < m->children.size(); i++) {
                        size_t pi = i - 1;
                        if (pi >= info.param_types.size()) continue;
                        std::string q =
                            qualifier_of(info.param_types[pi]);
                        if (q == "mut_ref")
                            check_place(m->children[i],
                                        m->children[i]->span,
                                        "mutating through a call");
                    }
                }
                // Per-point ordering inside one statement:
                // children evaluate left to right, so a
                // mutation is checked against the loans used
                // after its own program point — uses in later
                // siblings plus live_after — not merely the
                // loans live after the whole statement. A use
                // before the mutation in the same statement
                // does not make the loan live at the mutation.
                // Branch nodes are the exception: arms do not
                // evaluate in sequence, so an arm's mutation
                // is checked against live_after only, and the
                // condition against every arm's uses.
                if (m->kind == NodeKind::IfStmt ||
                    m->kind == NodeKind::ElifStmt ||
                    m->kind == NodeKind::ProbeStmt) {
                    std::set<int> live = live_after;
                    for (size_t i = 1; i < m->children.size();
                         i++) {
                        check_mutations(m->children[i],
                                        live_after, depth);
                        uses_of(m->children[i], live, depth, depth);
                    }
                    // A join loan is issued at the join, after
                    // the condition: not live in it.
                    auto jl = join_loans.find(m.get());
                    if (jl != join_loans.end())
                        for (int id : jl->second) live.erase(id);
                    if (!m->children.empty())
                        check_mutations(m->children[0], live, depth);
                    return;
                }
                if (m->kind == NodeKind::WhileStmt ||
                    m->kind == NodeKind::ForStmt) {
                    std::set<int> live = live_after;
                    // A loop-join loan is issued at the
                    // join, after the loop: not live in
                    // the iterable or the body (the body
                    // is judged against the pre-loop loan's
                    // union of origins).
                    auto jl = join_loans.find(m.get());
                    if (jl != join_loans.end())
                        for (int id : jl->second)
                            live.erase(id);
                    for (auto& c : m->children)
                        uses_of(c, live, depth, depth);
                    for (auto& c : m->children)
                        check_mutations(c, live, depth);
                    return;
                }
                auto live = live_after;
                // A block-join loan is issued at the
                // capsule/unsafe block exit: not live
                // inside the block (its body is judged
                // against the pre-block loan).
                if (m->kind == NodeKind::CapsuleBlock ||
                    m->kind == NodeKind::UnsafeBlock) {
                    auto jl = join_loans.find(m.get());
                    if (jl != join_loans.end())
                        for (int id : jl->second)
                            live.erase(id);
                }
                for (auto it = m->children.rbegin();
                     it != m->children.rend(); ++it) {
                    check_mutations(*it, live, depth);
                    uses_of(*it, live, depth, depth);
                }
            };
            // Backward liveness over the statement tree, by
            // loan identity.
            std::function<std::set<int>(const ASTNodePtr&,
                                        std::set<int>)>
                process = [&](const ASTNodePtr& m,
                              std::set<int> live_after)
                -> std::set<int> {
                if (!m) return live_after;
                switch (m->kind) {
                    case NodeKind::Block: {
                        auto live = live_after;
                        for (auto it = m->children.rbegin();
                             it != m->children.rend(); ++it)
                            live = process(*it, live);
                        return live;
                    }
                    case NodeKind::IfStmt:
                    case NodeKind::ElifStmt: {
                        std::set<int> live = live_after;
                        for (size_t i = 1; i < m->children.size(); i++) {
                            auto branch = process(m->children[i],
                                                  live_after);
                            live.insert(branch.begin(), branch.end());
                        }
                        // A join loan (every branch reassigns)
                        // is issued at the join: not live
                        // before the if or in its condition.
                        // The old loan stays live before the
                        // if exactly when a branch uses it
                        // before reassigning.
                        auto jl = join_loans.find(m.get());
                        if (jl != join_loans.end())
                            for (int id : jl->second)
                                live.erase(id);
                        if (!m->children.empty()) {
                            check_mutations(m->children[0], live, 0);
                            uses_of(m->children[0], live, 0, 0);
                        }
                        return live;
                    }
                    case NodeKind::ElseStmt:
                    case NodeKind::QuantumStmt:
                    case NodeKind::VortexStmt: {
                        auto live = live_after;
                        for (auto it = m->children.rbegin();
                             it != m->children.rend(); ++it)
                            live = process(*it, live);
                        return live;
                    }
                    case NodeKind::CapsuleBlock:
                    case NodeKind::UnsafeBlock: {
                        // A block-join loan is issued at
                        // the block exit: not live before
                        // or inside the block. The old
                        // loan stays live before the block
                        // exactly when the body uses it
                        // before reassigning.
                        auto live = live_after;
                        auto jl = join_loans.find(m.get());
                        if (jl != join_loans.end())
                            for (int id : jl->second)
                                live.erase(id);
                        for (auto it = m->children.rbegin();
                             it != m->children.rend(); ++it)
                            live = process(*it, live);
                        return live;
                    }
                    case NodeKind::WhileStmt:
                    case NodeKind::ForStmt: {
                        std::set<int> live = live_after;
                        // A loop-join loan (guaranteed loop,
                        // definite reassign) is issued at
                        // the join: not live before the loop
                        // or inside it. The pre-loop loan
                        // stays live exactly when the body
                        // uses it.
                        auto jl = join_loans.find(m.get());
                        if (jl != join_loans.end())
                            for (int id : jl->second)
                                live.erase(id);
                        if (!m->children.empty())
                            uses_of(m->children[0], live, 0, 0);
                        for (int iter = 0; iter < 8; iter++) {
                            std::set<int> body_live = live;
                            for (size_t i = m->children.size();
                                 i-- > 1;)
                                body_live = process(m->children[i],
                                                    body_live);
                            std::set<int> next = live;
                            next.insert(body_live.begin(),
                                        body_live.end());
                            if (next == live) break;
                            live = next;
                        }
                        if (!m->children.empty())
                            check_mutations(m->children[0], live, 0);
                        return live;
                    }
                    case NodeKind::ProbeStmt: {
                        std::set<int> live = live_after;
                        for (size_t i = 1; i < m->children.size(); i++) {
                            auto arm = process(m->children[i],
                                               live_after);
                            live.insert(arm.begin(), arm.end());
                        }
                        // A probe join loan (every arm
                        // reassigns, wildcard present) is
                        // issued at the join: not live
                        // before the probe or in its
                        // subject. The old loan stays live
                        // before the probe exactly when an
                        // arm uses it before reassigning.
                        auto jl = join_loans.find(m.get());
                        if (jl != join_loans.end())
                            for (int id : jl->second)
                                live.erase(id);
                        if (!m->children.empty()) {
                            check_mutations(m->children[0], live, 0);
                            uses_of(m->children[0], live, 0, 0);
                        }
                        return live;
                    }
                    case NodeKind::ProbeArm: {
                        auto live = live_after;
                        for (auto it = m->children.rbegin();
                             it != m->children.rend(); ++it)
                            live = process(*it, live);
                        return live;
                    }
                    case NodeKind::AtomDecl:
                    case NodeKind::ShadowDecl:
                    case NodeKind::ConstDecl:
                    case NodeKind::FluxDecl: {
                        auto live = live_after;
                        // The loan is issued here: uses before
                        // the declaration cannot refer to it,
                        // and its origin read is not a use of
                        // itself (a reborrow source is a use).
                        auto dit = decl_loan.find(m.get());
                        if (dit != decl_loan.end())
                            live.erase(dit->second);
                        if (!m->children.empty()) {
                            check_mutations(m->children[0], live, 0);
                            uses_of(m->children[0], live, 0, 0);
                        }
                        return live;
                    }
                    case NodeKind::ReturnStmt:
                    case NodeKind::YieldStmt: {
                        std::set<int> live;
                        check_mutations(m, live, 0);
                        uses_of(m, live, 0, 0);
                        return live;
                    }
                    case NodeKind::PulseDecl:
                    case NodeKind::AsyncPulseDecl:
                    case NodeKind::MethodDecl:
                        return live_after;
                    default: {
                        check_mutations(m, live_after, 0);
                        auto live = live_after;
                        // Plain reassignment kills the loan.
                        if (m->kind == NodeKind::ExprStmt &&
                            !m->children.empty() &&
                            m->children[0]->kind ==
                                NodeKind::AssignExpr &&
                            m->children[0]->children.size() >= 2) {
                            auto& t = m->children[0]->children[0];
                            if (t->kind == NodeKind::Identifier &&
                                (m->children[0]->value == "=" ||
                                 m->children[0]->value.empty())) {
                                auto rit = resolved.find(t.get());
                                if (rit != resolved.end() &&
                                    rit->second.root_loan >= 0)
                                    live.erase(rit->second.root_loan);
                            }
                        }
                        uses_of(m, live, 0, 0);
                        // The fresh loan issued by a
                        // straight-line reassignment is not
                        // live before that point.
                        if (m->kind == NodeKind::ExprStmt &&
                            !m->children.empty()) {
                            auto al = assign_loan.find(
                                m->children[0].get());
                            if (al != assign_loan.end())
                                live.erase(al->second);
                        }
                        return live;
                    }
                }
            };
            for (auto& c : n->children)
                if (c && c->kind == NodeKind::Block)
                    process(c, {});
            return; // nested pulses visited via outer walk below
        }
        for (auto& c : n->children) visit_decl(c);
    };
    for (auto& n : prog) visit_decl(n);
}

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
                        check_assignable(want, got, n->children[i]->span, "argument");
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
                    check_assignable(want, got, n->children[i]->span, "argument");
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
            std::vector<std::string> subst_params;
            for (size_t i = 1; i < n->children.size(); i++) {
                std::string want = i - 1 < sig.param_types.size()
                    ? substitute_type_words(sig.param_types[i - 1],
                                            mit->second.type_params, targs)
                    : "";
                if (i - 1 < sig.param_types.size())
                    subst_params.push_back(want);
                std::string got = check_expr(n->children[i], want);
                if (!want.empty())
                    check_assignable(want, got, n->children[i]->span, "argument");
            }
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
                        if (!want.empty()) {
                            check_assignable(want, got, n->children[i]->span,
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
        check_assignable(target_type, got, n->children[1]->span, "assignment");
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
            check_assignable(ret, body_type, body->span, "closure return value");
        }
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
