#pragma once
// xphage_sema internal helpers shared across the split TUs
// (semantic_analyzer/summaries/declarations/typecheck/capsule/
// loan_liveness/lambda_summaries). Internal to the module:
// not part of the public sema interface.
#include "semantic_analyzer.hpp"
#include "trait_expand.hpp"
#include "xphage/fn_type.hpp"
#include <algorithm>
#include <cctype>
#include <fstream>
#include <sstream>
#include <unordered_set>

namespace xphage::sema::detail {

// The declaration's span extended to the last token of its
// subtree: AST nodes carry only a start point, so the extent
// of a construct that truly spans lines (a pulse body, a
// forge/enum written over several lines) is recovered from
// the furthest descendant.  `end_col` is exclusive (just past
// that token's text).  A single-line declaration keeps
// end == its own line, which renders exactly as before.
// Honest limit: a closing brace has no node, so the end is
// the last inner token, not the brace line.
inline Span span_with_extent(const ASTNodePtr& n) {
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

inline RecvPat parse_recv_pat(const std::string& s,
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

inline bool recv_pats_overlap(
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
inline std::string manifest_identity(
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

// Normal form for signature comparison: whitespace and canonical
// aliases (int/i64, float/f64, byte/u8, string/str) do not differ.
inline std::string sig_norm_type(const std::string& t) {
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

inline bool mentions_word(const std::string& hay, const std::string& word) {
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


// `Zoo::Lion` -> `Lion`, `Box<int>` -> `Box`, `pulse(int) -> int` -> itself-ish.
inline std::string bare_type_name(std::string t) {
    t = fntype::strip_qualifiers(t);
    if (fntype::is_fn_type(t)) return t;
    size_t lt = t.find('<');
    if (lt != std::string::npos) t = t.substr(0, lt);
    size_t cc = t.rfind("::");
    if (cc != std::string::npos) t = t.substr(cc + 2);
    return fntype::trim(t);
}

inline bool is_extended_numeric_type_name(const std::string& t) {
    return t == "decimal" || t == "bigint" || t == "f32x4" || t == "f64x2" ||
           t == "i32x4" || t == "i64x2";
}

inline bool is_numeric_type_name(const std::string& t) {
    return t == "int" || t == "float" || t == "i8" || t == "i16" || t == "i32" ||
           t == "isize" || t == "u8" || t == "u16" || t == "u32" || t == "u64" ||
           t == "usize" || t == "f32" || is_extended_numeric_type_name(t);
}

inline bool is_pulse_decl(const ASTNodePtr& n) {
    return n && (n->kind == NodeKind::PulseDecl ||
                 n->kind == NodeKind::AsyncPulseDecl) && !n->value.empty();
}

// A top-level atom with a pure-literal initializer is a file-scope
// constant on every backend (the stdlib's `atom PI: float = ...`).
inline bool is_pure_literal_expr(const ASTNodePtr& e) {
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

// True for .../library/<mod>/<mod>.xh — the trusted stdlib
// modules, the one foreign origin the merged AST can see
// (span.file). The trust-zone analysis keys on the same mark.
inline bool is_stdlib_module_path(const std::string& p) {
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

// The concrete type of a literal initializer, or "" for anything else.
// A literal's type is not a guess, so an un-annotated declaration
// (`atom s = "abc"`) can be given the real type instead of "auto" —
// downstream checks that key off a known type (e.g. the IndexExpr
// receiver check, XP2059) otherwise never see it.
inline std::string literal_type_of(const ASTNode& e) {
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

// Erase a field path and everything under it from a
// field-lambda map: reassigning `o.inner` kills
// `inner.score` too, reassigning `o.inner.score` kills
// only that path.
inline void lys_erase_field_path(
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

inline bool lys_is_scalar(const std::string& t) {
    std::string b = fntype::strip_qualifiers(t);
    // decimal/bigint own heap storage and SIMD lanes are aggregates
    // for capsule-escape purposes, not machine scalars.
    return b == "bool" || b == "char" || b == "void" ||
           (is_numeric_type_name(b) && !is_extended_numeric_type_name(b)) ||
           b == "i64" || b == "f64" || b == "double" || b == "byte";
}

// Field path of a member chain rooted at an identifier,
// any number of segments (`h.score`, `o.inner.score`,
// `w.outer.inner.handler.score`): {root name, dotted
// path}, {"", ""} for any other shape. Field summaries
// key on this path, so a closure field at any depth
// carries its summary exactly like a direct field.
inline std::pair<std::string, std::string>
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

inline const std::unordered_set<std::string>& lys_mutating_methods() {
    static const std::unordered_set<std::string> mutating = {
        "push", "pop", "set", "clear", "remove", "remove_at", "reserve",
        "add", "insert", "sort", "reverse",
    };
    return mutating;
}

inline bool lys_paths_alias(const std::string& a, const std::string& b) {
    if (a.empty() || b.empty()) return false;
    if (a == b) return true;
    auto is_prefix = [](const std::string& pre, const std::string& full) {
        return full.size() > pre.size() &&
               full.compare(0, pre.size(), pre) == 0 &&
               (full[pre.size()] == '.' || full[pre.size()] == '[');
    };
    return is_prefix(a, b) || is_prefix(b, a);
}

inline std::string lys_place_root(const std::string& place) {
    size_t cut = place.find_first_of(".[");
    return cut == std::string::npos ? place : place.substr(0, cut);
}

inline bool mentions_any(const std::string& hay, const std::vector<std::string>& words) {
    for (auto& w : words) if (mentions_word(hay, w)) return true;
    return false;
}

// Comparison normal form: qualifiers and realm prefixes are not
// part of a type's identity here, and spacing never is.
inline std::string normalize_type(const std::string& t) {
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
inline std::string package_origin(const std::string& p) {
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

inline bool pulse_has_body(const ASTNode& n) {
    for (auto& c : n.children)
        if (c && c->kind == NodeKind::Block) return true;
    return false;
}

// "" when signature and body agree, else a human-readable mismatch.
inline std::string signature_mismatch(const ASTNode& sig, const ASTNode& body) {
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

// Splits "Result<Vec<int>, str>" into base "Result" and top-level
// arguments {"Vec<int>", "str"}, honouring nested angle brackets. A type
// with no <...> yields an empty argument list and base == the whole type.
// The split itself is fntype::split_top_level so a function-type
// argument ("Map<pulse(int) -> int, str>") does not mis-split on the
// `>` of its arrow.
inline std::vector<std::string> split_type_args(const std::string& s, std::string& base) {
    size_t lt = s.find('<');
    if (lt == std::string::npos || s.empty() || s.back() != '>') { base = s; return {}; }
    base = s.substr(0, lt);
    return fntype::split_top_level(s.substr(lt + 1, s.size() - lt - 2));
}

// Which stdlib module provides a name, by the module's own naming
// convention (json_*, io_*, ... and its public types). Used only to
// make an undefined-name diagnostic actionable: "add ~link \"json\""
// instead of a generic hint. Returns "" when unknown.
inline std::string stdlib_module_for(const std::string& name) {
    static const std::pair<const char*, const char*> types[] = {
        {"Json", "json"}, {"JsonError", "json"},
        {"Option", "core"}, {"Result", "core"}, {"Ordering", "core"},
        {"IoError", "io"}, {"Rng", "math"}, {"Tensor", "ai"},
        {"TcpStream", "net"}, {"TcpListener", "net"},
        {"UdpSocket", "net"}, {"UdpPacket", "net"},
        {"HttpResponse", "net"}, {"HttpRequest", "net"},
        {"SolveResult", "solver"},
        {"Diagnostic", "diagnostics"}, {"SourceSpan", "diagnostics"},
        {"SourcePos", "diagnostics"}, {"SourceMap", "diagnostics"},
        {"Severity", "diagnostics"},
        {"GlobError", "glob"}, {"GlobOptions", "glob"},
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
        {"diagnostic_", "diagnostics"}, {"diagx_", "diagnostics"},
        {"severity_", "diagnostics"},
        {"glob_", "glob"}, {"globx_", "glob"},
    };
    for (auto& p : prefixes)
        if (name.rfind(p.first, 0) == 0) return p.second;
    return "";
}

// Replaces each whole-word occurrence of a type parameter with its argument.
inline std::string substitute_type_words(std::string t, const std::vector<std::string>& params,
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

// "(int, str)" -> {"int", "str"}; anything else -> {}.
inline std::vector<std::string> tuple_elem_types(const std::string& t) {
    std::string s = fntype::strip_qualifiers(t);
    if (s.size() < 2 || s.front() != '(' || s.back() != ')') return {};
    return fntype::split_top_level(s.substr(1, s.size() - 2));
}

// Unify a generic parameter pattern against a concrete argument
// type, binding type parameters: T vs int, Vec<T> vs Vec<int>,
// pulse(T) -> T vs pulse(int) -> int, (T, str) vs (int, str).
inline bool unify_pattern(const std::string& pattern_in, const std::string& concrete_in,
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

} // namespace xphage::sema::detail
