// ============================================================
// XPhage numeric typing — see numeric_types.hpp for the rules.
// ============================================================
#include "numeric_types.hpp"
#include "xphage/fn_type.hpp"
#include <cctype>
#include <cstring>
#include <functional>
#include <string>
#include <unordered_map>
#include <unordered_set>

namespace xphage::sema {
namespace {

using xphage::diag::Diagnostic;
using xphage::diag::Severity;

// ── type names ───────────────────────────────────────────────

std::string canon_ident(const std::string& t) {
    if (t == "i64")  return "int";
    if (t == "f64")  return "float";
    if (t == "byte") return "u8";
    return t;
}

// Token-aware: "Vec<byte>" -> "Vec<u8>", "Map<str, i64>" -> "Map<str, int>".
std::string canon_in_string(const std::string& s) {
    std::string out;
    size_t i = 0;
    while (i < s.size()) {
        unsigned char c = (unsigned char)s[i];
        if (std::isalpha(c) || c == '_') {
            size_t j = i;
            while (j < s.size() && (std::isalnum((unsigned char)s[j]) || s[j] == '_')) j++;
            out += canon_ident(s.substr(i, j - i));
            i = j;
        } else {
            out += s[i++];
        }
    }
    return out;
}

std::string canon(std::string t) {
    for (const char* pre : {"own ", "ref ", "mut_ref "})
        if (t.rfind(pre, 0) == 0) t = t.substr(std::strlen(pre));
    while (!t.empty() && t.front() == ' ') t.erase(0, 1);
    return canon_in_string(t);
}

bool is_sint(const std::string& t) { return t == "i8" || t == "i16" || t == "i32" || t == "isize"; }
bool is_uint(const std::string& t) { return t == "u8" || t == "u16" || t == "u32" || t == "u64" || t == "usize"; }
bool is_strict_int(const std::string& t) { return is_sint(t) || is_uint(t); }
bool is_int(const std::string& t)   { return is_strict_int(t) || t == "int"; }
bool is_fl(const std::string& t)    { return t == "f32" || t == "float"; }
bool is_char(const std::string& t)  { return t == "char"; }
// Extended numeric types: exact decimal, arbitrary-precision integer,
// and the 128-bit SIMD lane vectors. They are strict like the sized
// types: no implicit conversion to or from any other numeric type
// (an unsuffixed literal still takes their type from context).
bool is_simd(const std::string& t) {
    return t == "f32x4" || t == "f64x2" || t == "i32x4" || t == "i64x2";
}
bool is_extended(const std::string& t) {
    return t == "decimal" || t == "bigint" || is_simd(t);
}
std::string simd_elem(const std::string& t) {
    if (t == "f32x4") return "f32";
    if (t == "f64x2") return "float";
    if (t == "i32x4") return "i32";
    if (t == "i64x2") return "int";
    return "";
}
int simd_lanes(const std::string& t) {
    return (t == "f32x4" || t == "i32x4") ? 4 : 2;
}
bool is_strict(const std::string& t){
    return is_strict_int(t) || t == "f32" || t == "char" || is_extended(t);
}
bool is_numeric(const std::string& t){ return is_int(t) || is_fl(t) || is_extended(t); }

int bits_of(const std::string& t) {
    if (t == "i8" || t == "u8") return 8;
    if (t == "i16" || t == "u16") return 16;
    if (t == "i32" || t == "u32" || t == "f32") return 32;
    return 64;
}

// Does the decimal literal `digits` fit integer type `t`? (`int` keeps the
// legacy behaviour: anything up to 2^64-1 is accepted and wraps.)
bool fits_int(const std::string& digits, const std::string& t, bool negated) {
    if (digits.empty()) return false;
    unsigned __int128 v = 0;
    const unsigned __int128 u64max = ~(unsigned long long)0;
    for (char c : digits) {
        if (!std::isdigit((unsigned char)c)) return false;
        v = v * 10 + (unsigned)(c - '0');
        if (v > u64max) return false;
    }
    if (t == "int") return true;
    int b = bits_of(t);
    if (is_uint(t)) {
        if (negated) return v == 0;
        unsigned __int128 mx = (b == 64) ? u64max : (((unsigned __int128)1 << b) - 1);
        return v <= mx;
    }
    unsigned __int128 maxpos = ((unsigned __int128)1 << (b - 1)) - 1;
    return negated ? v <= maxpos + 1 : v <= maxpos;
}

std::string bare_name(const std::string& t) {
    std::string r = t.substr(0, t.find('<'));
    size_t cc = r.rfind("::");
    return cc == std::string::npos ? r : r.substr(cc + 2);
}

std::vector<std::string> generic_args(const std::string& t) {
    size_t lt = t.find('<');
    if (lt == std::string::npos || t.empty() || t.back() != '>') return {};
    auto out = fntype::split_top_level(t.substr(lt + 1, t.size() - lt - 2));
    for (auto& a : out) a = canon(a);
    return out;
}

// ── 1. canonicalise every type name written in the program ───

void canon_walk(const ASTNodePtr& n) {
    if (!n) return;
    switch (n->kind) {
        case NodeKind::FieldDecl:
        case NodeKind::AtomDecl:
        case NodeKind::ShadowDecl:
        case NodeKind::ConstDecl:
        case NodeKind::FluxDecl:
        case NodeKind::CastExpr:
        case NodeKind::ImplDecl:
            n->extra = canon_in_string(n->extra);
            break;
        case NodeKind::PulseDecl:
        case NodeKind::AsyncPulseDecl:
        case NodeKind::MethodDecl:
            n->extra2 = canon_in_string(n->extra2);
            break;
        case NodeKind::ExternDecl:
            n->extra2 = canon_in_string(n->extra2);
            for (auto& kv : n->attrs)
                if (kv.first.rfind("param_type_", 0) == 0) kv.second = canon_in_string(kv.second);
            break;
        case NodeKind::SpawnExpr:
            n->value = canon_in_string(n->value);
            break;
        case NodeKind::LambdaExpr:
            n->extra2 = canon_in_string(n->extra2);
            break;
        case NodeKind::GlobalDecl:
            n->extra = canon_in_string(n->extra);
            break;
        default: break;
    }
    for (const char* key : {"fn_type", "pulse_value"}) {
        auto it = n->attrs.find(key);
        if (it != n->attrs.end()) it->second = canon_in_string(it->second);
    }
    if (auto it = n->attrs.find("captures"); it != n->attrs.end()) {
        auto caps = fntype::parse_captures(it->second);
        for (auto& c : caps) c.second = canon_in_string(c.second);
        it->second = fntype::encode_captures(caps);
    }
    for (auto& c : n->children) canon_walk(c);
}

// ── 2. the typer ─────────────────────────────────────────────

struct Sig { std::vector<std::string> params; std::string ret; };

class Typer {
public:
    std::vector<Diagnostic> diags;

    void run(Program& prog) {
        std::vector<std::string> rp;
        collect(prog, rp);
        scopes_.emplace_back();                 // global scope
        for (auto& n : prog) ty(n, "");
    }

private:
    std::unordered_map<std::string, Sig> fns_;       // function (bare and qualified)
    std::unordered_map<std::string, Sig> methods_;   // "Type::method" (without self)
    std::unordered_map<std::string, std::unordered_map<std::string, std::string>> fields_;
    // "Enum::Variant" -> payload types (probe binding types; see below)
    std::unordered_map<std::string, std::vector<std::string>> enum_variants_;
    std::vector<std::unordered_map<std::string, std::string>> scopes_;
    std::string cur_ret_;
    std::string self_type_;

    // ---- diagnostics ----
    void error(const char* code, const ASTNode& at, const std::string& msg,
               const std::string& help = "") {
        Diagnostic d;
        d.code = code;
        d.severity = Severity::Error;
        d.message = msg;
        d.span = at.span;
        d.underline_len = 1;
        if (!help.empty()) d.help = help;
        diags.push_back(std::move(d));
    }

    void mismatch(const ASTNode& at, const std::string& expected, const std::string& found,
                  const char* what) {
        error("XP2050", at,
              std::string("mismatched types in ") + what + ": expected `" + expected + "`, found `" + found + "`",
              "there is no implicit conversion between sized numeric types; use `cast(x, " + expected + ")`");
    }

    // Both known and different while a sized type is involved -> error.
    void compat(const std::string& expected, const std::string& actual, const ASTNode& at,
                const char* what) {
        if (expected.empty() || actual.empty() || expected == actual) return;
        auto kind = [](const std::string& t) { return is_numeric(t) || is_char(t); };
        if (!(kind(expected) && kind(actual))) return;                  // not this pass's business
        if (is_strict(expected) || is_strict(actual)) mismatch(at, expected, actual, what);
    }

    void annotate(const ASTNodePtr& e, const std::string& t) {
        if (e && is_strict(t)) e->attrs["ty"] = t;
    }

    // ---- scopes ----
    void declare(const std::string& name, const std::string& t) {
        if (!scopes_.empty() && !name.empty()) scopes_.back()[name] = t;
    }
    std::string lookup(const std::string& name) const {
        for (size_t i = scopes_.size(); i-- > 0;) {
            auto it = scopes_[i].find(name);
            if (it != scopes_[i].end()) return it->second;
        }
        return "";
    }

    // ---- signature collection ----
    void collect(const Program& nodes, std::vector<std::string>& rp) {
        for (auto& n : nodes) {
            if (!n) continue;
            switch (n->kind) {
                case NodeKind::RealmDecl:
                    rp.push_back(n->value);
                    collect(n->children, rp);
                    rp.pop_back();
                    break;
                case NodeKind::Block:
                    collect(n->children, rp);
                    break;
                case NodeKind::PulseDecl:
                case NodeKind::AsyncPulseDecl:
                case NodeKind::ExternDecl: {
                    if (n->value.empty()) break;
                    Sig sg = sig_of(*n);
                    fns_[n->value] = sg;
                    if (!rp.empty()) {
                        std::string q;
                        for (auto& r : rp) q += r + "::";
                        fns_[q + n->value] = sg;
                    }
                    break;
                }
                case NodeKind::ForgeDecl:
                    for (auto& f : n->children)
                        if (f && f->kind == NodeKind::FieldDecl && !f->extra.empty())
                            fields_[bare_name(n->value)][f->value] = canon(f->extra);
                    break;
                case NodeKind::ImplDecl:
                    for (auto& m : n->children)
                        if (m && (m->kind == NodeKind::MethodDecl || m->kind == NodeKind::PulseDecl) &&
                            !m->value.empty())
                            methods_[bare_name(n->extra) + "::" + m->value] = sig_of(*m);
                    break;
                case NodeKind::EnumDecl:
                    for (auto& v : n->children) {
                        if (!v || v->kind != NodeKind::EnumVariant) continue;
                        std::vector<std::string> pts;
                        for (auto& f : v->children)
                            pts.push_back(f ? canon(f->extra) : std::string());
                        enum_variants_[bare_name(n->value) + "::" + v->value] = pts;
                    }
                    break;
                default: break;
            }
        }
    }

    Sig sig_of(const ASTNode& n) const {
        Sig s;
        for (auto& c : n.children)
            if (c && c->kind == NodeKind::FieldDecl && c->value != "self" && c->value != "__self")
                s.params.push_back(canon(c->extra));
        s.ret = canon(n.extra2);
        if (s.ret == "void") s.ret.clear();
        return s;
    }

    // ---- literal handling ----
    static bool is_flex(const ASTNodePtr& e) {
        if (!e) return false;
        if (e->kind == NodeKind::IntLit || e->kind == NodeKind::FloatLit)
            return !e->attrs.count("suffix");
        if (e->kind == NodeKind::UnaryOp && (e->value == "-" || e->value == "+") && !e->children.empty())
            return is_flex(e->children[0]);
        if (e->kind == NodeKind::BinaryOp && e->children.size() == 2) {
            const std::string& op = e->value;
            if (op == "+" || op == "-" || op == "*" || op == "/" || op == "%" ||
                op == "&" || op == "|" || op == "^")
                return is_flex(e->children[0]) && is_flex(e->children[1]);
        }
        return false;
    }

    std::string lit_int(const ASTNodePtr& e, const std::string& expect, bool negated) {
        std::string t;
        auto sit = e->attrs.find("suffix");
        if (sit != e->attrs.end()) t = canon(sit->second);
        else if (is_numeric(expect)) t = expect;
        else t = "int";
        if (is_fl(t)) { annotate(e, t); return t; }          // integer literal used as a float
        if (t == "bigint" || t == "decimal") {
            // Exact at any magnitude; a hex/binary literal past u64
            // reaches here still spelled with its radix prefix.
            if (e->value.size() > 2 && e->value[0] == '0' &&
                (e->value[1] == 'x' || e->value[1] == 'X' ||
                 e->value[1] == 'b' || e->value[1] == 'B'))
                error("XP2051", *e,
                      "hex/binary literal `" + e->value + "` is out of range for type `" + t + "`",
                      "write it in decimal, or construct it with `" + t + "(\"0x...\")` text");
            annotate(e, t);
            return t;
        }
        if (is_simd(t)) { annotate(e, t); return t; }  // splat literal
        if (!fits_int(e->value, t, negated)) {
            error("XP2051", *e,
                  "literal `" + std::string(negated ? "-" : "") + e->value + "` is out of range for type `" + t + "`");
        }
        annotate(e, t);
        return t;
    }

    std::string lit_float(const ASTNodePtr& e, const std::string& expect) {
        std::string t;
        auto sit = e->attrs.find("suffix");
        if (sit != e->attrs.end()) {
            t = canon(sit->second);
            if (!is_fl(t) && t != "decimal") {
                error("XP2054", *e, "a float literal cannot have the integer suffix `" + t + "`");
                return t;
            }
        } else {
            t = (is_fl(expect) || expect == "decimal") ? expect : "float";
        }
        annotate(e, t);
        return t;
    }

    // ---- the typer proper: returns the expression's type ("" = unknown) ----
    std::string ty(const ASTNodePtr& e, const std::string& expect) {
        if (!e) return "";
        switch (e->kind) {
            case NodeKind::IntLit:   return lit_int(e, expect, false);
            case NodeKind::FloatLit: return lit_float(e, expect);
            case NodeKind::BoolLit:  return "bool";
            case NodeKind::CharLit:  return "char";
            case NodeKind::StringLit: return "str";
            case NodeKind::FStringLit:
                for (auto& c : e->children) ty(c, "");
                return "str";
            case NodeKind::Identifier: {
                if (auto it = e->attrs.find("pulse_value"); it != e->attrs.end())
                    return canon(it->second);
                std::string t = lookup(e->value);
                annotate(e, t);
                return t;
            }
            case NodeKind::LambdaExpr: {
                scopes_.emplace_back();
                for (auto& c : e->children)
                    if (c && c->kind == NodeKind::FieldDecl)
                        declare(c->value, canon(c->extra));
                if (auto it = e->attrs.find("captures"); it != e->attrs.end())
                    for (auto& cap : fntype::parse_captures(it->second))
                        declare(cap.first, canon(cap.second));
                std::string saved_ret = cur_ret_;
                cur_ret_ = canon(e->extra2);
                if (cur_ret_ == "void") cur_ret_.clear();
                if (!e->children.empty() && e->children.back()) {
                    auto& body = e->children.back();
                    if (body->kind == NodeKind::Block) ty(body, "");
                    else {
                        std::string got = ty(body, cur_ret_);
                        compat(cur_ret_, got, *body, "closure return value");
                    }
                }
                cur_ret_ = saved_ret;
                scopes_.pop_back();
                auto it = e->attrs.find("fn_type");
                return it == e->attrs.end() ? std::string() : canon(it->second);
            }
            case NodeKind::UnaryOp:      return unary(e, expect);
            case NodeKind::BinaryOp:     return binary(e, expect);
            case NodeKind::CastExpr: {
                std::string from = e->children.empty() ? "" : ty(e->children[0], "");
                if (!from.empty()) e->attrs["from"] = from;   // backends pick sign/zero-extend, f2i from it
                std::string t = canon(e->extra);
                e->extra = t;
                if (!from.empty() && t == "char" && !(is_int(from) || is_char(from)))
                    error("XP2056", *e, "cannot cast `" + from + "` to `char`",
                          "only integers cast to `char` (an invalid Unicode scalar value becomes U+FFFD)");
                if (!from.empty() && is_char(from) && !is_int(t) && !is_char(t) && !t.empty() &&
                    (is_fl(t) || t == "bool" || t == "str"))
                    error("XP2056", *e, "cannot cast `char` to `" + t + "`",
                          "cast to an integer type: `cast(c, u32)`");
                if (!from.empty() && !t.empty() && from != t &&
                    (is_extended(from) || is_extended(t))) {
                    bool ok = false;
                    if (t == "decimal")
                        ok = is_numeric(from) && !is_simd(from) || from == "str";
                    else if (t == "bigint")
                        ok = (is_int(from) || from == "decimal" || from == "str");
                    else if (is_simd(t))
                        ok = false;  // construct lanes: f32x4(a, b, c, d)
                    else if (from == "decimal" || from == "bigint")
                        ok = is_int(t) || is_fl(t) || t == "str" ||
                             t == "decimal" || t == "bigint";
                    else if (is_simd(from))
                        ok = t == "str";
                    if (!ok)
                        error("XP2056", *e, "cannot cast `" + from + "` to `" + t + "`",
                              is_simd(t) ? "construct a lane vector with its lanes: `f32x4(a, b, c, d)`"
                                         : "cast through a numeric type or str");
                }
                annotate(e, t);
                return t;
            }
            case NodeKind::CallExpr:     return call(e);
            case NodeKind::MemberExpr: {
                if (!e->children.empty() && e->children[0] &&
                    e->children[0]->kind == NodeKind::Identifier &&
                    enum_variants_.count(e->children[0]->value + "::" + e->value))
                    return e->children[0]->value;
                std::string ot = e->children.empty() ? "" : ty(e->children[0], "");
                auto ff = fields_.find(bare_name(ot));
                if (ff == fields_.end()) return "";
                auto fit = ff->second.find(e->value);
                if (fit == ff->second.end()) return "";
                annotate(e, fit->second);
                return fit->second;
            }
            case NodeKind::IndexExpr: {
                std::string bt = e->children.size() > 0 ? ty(e->children[0], "") : "";
                if (e->children.size() > 1) ty(e->children[1], "");
                if (bt.rfind("Vec<", 0) == 0) {
                    auto ga = generic_args(bt);
                    if (ga.size() == 1) { annotate(e, ga[0]); return ga[0]; }
                }
                if (is_simd(bt)) { annotate(e, simd_elem(bt)); return simd_elem(bt); }
                return "";
            }
            case NodeKind::SpawnExpr: {
                auto ff = fields_.find(bare_name(e->value));
                for (auto& c : e->children) {
                    if (!c) continue;
                    std::string want;
                    auto fa = c->attrs.find("field");
                    if (fa != c->attrs.end() && ff != fields_.end()) {
                        auto fit = ff->second.find(fa->second);
                        if (fit != ff->second.end()) want = fit->second;
                    }
                    std::string got = ty(c, want);
                    compat(want, got, *c, "field initializer");
                }
                return e->value;
            }
            case NodeKind::AssignExpr:   return assign(e);
            case NodeKind::RangeExpr:    return range(e);
            case NodeKind::ReturnStmt: {
                if (!e->children.empty()) {
                    std::string got = ty(e->children[0], cur_ret_);
                    compat(cur_ret_, got, *e->children[0], "return value");
                }
                return "";
            }
            case NodeKind::AtomDecl:
            case NodeKind::ShadowDecl:
            case NodeKind::ConstDecl:
            case NodeKind::FluxDecl:
            case NodeKind::GlobalDecl:   return decl(e);
            case NodeKind::Block: {
                scopes_.emplace_back();
                for (auto& c : e->children) ty(c, "");
                scopes_.pop_back();
                return "";
            }
            case NodeKind::ForStmt:      return for_stmt(e);
            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl:
            case NodeKind::MethodDecl:   return function(e);
            case NodeKind::ImplDecl: {
                std::string saved = self_type_;
                self_type_ = bare_name(e->extra);
                for (auto& c : e->children)
                    if (c && c->kind != NodeKind::TypeParamDecl) ty(c, "");
                self_type_ = saved;
                return "";
            }
            case NodeKind::ForgeDecl: {
                for (auto& f : e->children) {
                    if (!f || f->kind != NodeKind::FieldDecl || f->children.empty()) continue;
                    std::string want = canon(f->extra);
                    std::string got = ty(f->children[0], want);
                    compat(want, got, *f->children[0], "field default");
                }
                return "";
            }
            case NodeKind::ProbeStmt: {
                // Bindings take the variant payload's real type. They
                // used to be declared with type "" (unknown), so a
                // str binding's `.len()`/`.slice()` never rewrote to
                // the xp_str_* intrinsics and failed in every backend,
                // while a Vec binding worked by name dispatch.
                std::string subj = e->children.empty() ? "" : ty(e->children[0], "");
                for (size_t i = 1; i < e->children.size(); i++) {
                    auto& arm = e->children[i];
                    if (!arm) continue;
                    scopes_.emplace_back();
                    auto b = arm->attrs.find("bindings");
                    size_t dot = arm->value.find('.');
                    if (b != arm->attrs.end() && dot != std::string::npos) {
                        auto vit = enum_variants_.find(
                            bare_name(subj) + "::" + arm->value.substr(dot + 1));
                        if (vit == enum_variants_.end())
                            vit = enum_variants_.find(
                                bare_name(arm->value.substr(0, dot)) + "::" +
                                arm->value.substr(dot + 1));
                        size_t start = 0, idx = 0;
                        const std::string& joined = b->second;
                        while (start <= joined.size() && !joined.empty()) {
                            size_t comma = joined.find(',', start);
                            std::string name = joined.substr(
                                start, comma == std::string::npos
                                           ? std::string::npos : comma - start);
                            if (!name.empty())
                                declare(name, vit != enum_variants_.end() &&
                                                      idx < vit->second.size()
                                                  ? vit->second[idx] : "");
                            idx++;
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
                    for (auto& c : arm->children) ty(c, "");
                    scopes_.pop_back();
                }
                return "";
            }
            case NodeKind::ProbeArm: {
                scopes_.emplace_back();
                auto b = e->attrs.find("bindings");
                if (b != e->attrs.end()) {
                    std::string cur;
                    for (char c : b->second + ",") {
                        if (c == ',') { declare(cur, ""); cur.clear(); } else cur += c;
                    }
                }
                for (auto& c : e->children) ty(c, "");
                scopes_.pop_back();
                return "";
            }
            case NodeKind::NexusDecl:
            case NodeKind::EnumDecl:
            case NodeKind::UseDecl:
            case NodeKind::TypeParamDecl:
            case NodeKind::FieldDecl:
            case NodeKind::PathExpr:
                return "";
            default:
                for (auto& c : e->children) ty(c, "");
                return "";
        }
    }

    std::string unary(const ASTNodePtr& e, const std::string& expect) {
        if (e->children.empty()) return "";
        const std::string& op = e->value;
        const ASTNodePtr& c = e->children[0];
        if (op == "!" || op == "not") { ty(c, ""); return "bool"; }
        if (op == "-" || op == "+" || op == "~") {
            std::string t = (c && c->kind == NodeKind::IntLit) ? lit_int(c, expect, op == "-")
                                                              : ty(c, expect);
            if (op == "-" && is_uint(t))
                error("XP2052", *e, "cannot apply unary `-` to the unsigned type `" + t + "`",
                      "negate a signed type, or use `cast(0, " + t + ")` arithmetic explicitly");
            if (op == "~" && (is_fl(t) || t == "decimal" || is_simd(t)))
                error("XP2053", *e, "bitwise `~` is not defined for the type `" + t + "`");
            if (is_char(t) && (op == "-" || op == "~"))
                error("XP2055", *e, "`" + op + "` is not defined for `char`",
                      "convert with `cast(c, u32)` to compute on the code point");
            annotate(e, t);
            return t;
        }
        return ty(c, expect);
    }

    std::string binary(const ASTNodePtr& e, const std::string& expect) {
        if (e->children.size() < 2) return "";
        const std::string& op = e->value;
        const ASTNodePtr& l = e->children[0];
        const ASTNodePtr& r = e->children[1];
        if (op == "&&" || op == "||" || op == "and" || op == "or") {
            ty(l, ""); ty(r, "");
            return "bool";
        }
        const bool cmp   = op == "==" || op == "!=" || op == "<" || op == ">" || op == "<=" || op == ">=";
        const bool shift = op == "<<" || op == ">>";
        const bool bitw  = op == "&" || op == "|" || op == "^";
        const std::string hint = cmp ? "" : expect;

        if (shift) {
            std::string tl = ty(l, hint);
            std::string tr = ty(r, "");
            if (is_fl(tl) || tl == "decimal" || is_simd(tl))
                error("XP2053", *e, "shift is not defined for the type `" + tl + "`");
            if (!tr.empty() && !is_int(tr))
                error("XP2053", *r, "a shift count must be an integer, found `" + tr + "`");
            annotate(e, tl);
            if (is_strict(tl)) e->attrs["opty"] = tl;
            return tl;
        }

        std::string tl, tr;
        const bool fl = is_flex(l), fr = is_flex(r);
        if (fl && !fr)      { tr = ty(r, hint); tl = ty(l, is_numeric(tr) ? tr : hint); }
        else if (!fl && fr) { tl = ty(l, hint); tr = ty(r, is_numeric(tl) ? tl : hint); }
        else                { tl = ty(l, hint); tr = ty(r, hint); }

        if ((is_char(tl) || is_char(tr)) && !cmp)
            error("XP2055", *e, "operator `" + op + "` is not defined for `char`",
                  "convert with `cast(c, u32)` to compute on the code point, and `cast(n, char)` back");
        else
            compat(tl, tr, *r, cmp ? "comparison" : "operands");
        if (bitw && (is_fl(tl) || is_fl(tr) || tl == "decimal" || tr == "decimal" ||
                     is_simd(tl) || is_simd(tr)))
            error("XP2053", *e, "bitwise `" + op + "` is not defined for decimal, float or SIMD types");

        std::string t;
        if (is_strict(tl)) t = tl;
        else if (is_strict(tr)) t = tr;
        else if (is_fl(tl) || is_fl(tr)) t = "float";
        else t = tl.empty() ? tr : tl;

        if (cmp) {
            if (is_strict(t)) e->attrs["opty"] = t;
            return "bool";
        }
        annotate(e, t);
        if (is_strict(t)) e->attrs["opty"] = t;
        return t;
    }

    std::string assign(const ASTNodePtr& e) {
        if (e->children.size() < 2) return "";
        const std::string& op = e->value;
        std::string tt = ty(e->children[0], "");
        const bool shift = op == "<<=" || op == ">>=";
        std::string want = shift ? std::string() : tt;
        std::string got = ty(e->children[1], want);
        if (shift) {
            if (!got.empty() && !is_int(got))
                error("XP2053", *e->children[1], "a shift count must be an integer, found `" + got + "`");
        } else {
            compat(tt, got, *e->children[1], "assignment");
        }
        annotate(e, tt);
        if (is_strict(tt)) e->attrs["opty"] = tt;
        return tt;
    }

    std::string range(const ASTNodePtr& e) {
        if (e->children.size() < 2) return "";
        const ASTNodePtr& l = e->children[0];
        const ASTNodePtr& r = e->children[1];
        std::string tl, tr;
        const bool fl = is_flex(l), fr = is_flex(r);
        if (fl && !fr)      { tr = ty(r, ""); tl = ty(l, is_numeric(tr) ? tr : ""); }
        else if (!fl && fr) { tl = ty(l, ""); tr = ty(r, is_numeric(tl) ? tl : ""); }
        else                { tl = ty(l, ""); tr = ty(r, ""); }
        compat(tl, tr, *r, "range bounds");
        if (is_extended(tl) || is_extended(tr))
            error("XP2053", *e, "a range bound must be an integer, found `" +
                  (is_extended(tl) ? tl : tr) + "`");
        std::string t = is_strict(tl) ? tl : (is_strict(tr) ? tr : (tl.empty() ? tr : tl));
        if (is_strict(t)) e->attrs["opty"] = t;
        return "range:" + t;
    }

    std::string decl(const ASTNodePtr& e) {
        std::string declared = canon(e->extra);
        e->extra = declared;
        std::string t = declared;
        if (!e->children.empty() && e->children[0]) {
            std::string got = ty(e->children[0], declared);
            compat(declared, got, *e->children[0], "initializer");
            if (declared.empty()) {
                t = got;
                if (t.rfind("range:", 0) == 0) t.clear();
                if (is_strict(t) || fntype::is_fn_type(t)) e->extra = t;
            }
        }
        declare(e->value, t);
        return "";
    }

    std::string for_stmt(const ASTNodePtr& e) {
        if (e->children.size() < 2) return "";
        std::string it = ty(e->children[0], "");
        std::string vt;
        if (it.rfind("range:", 0) == 0) vt = it.substr(6);
        else if (it.rfind("Vec<", 0) == 0) { auto ga = generic_args(it); if (ga.size() == 1) vt = ga[0]; }
        if (is_strict(vt)) e->attrs["var_ty"] = vt;
        scopes_.emplace_back();
        declare(e->value, vt);
        for (size_t i = 1; i < e->children.size(); i++) ty(e->children[i], "");
        scopes_.pop_back();
        return "";
    }

    std::string function(const ASTNodePtr& e) {
        std::string saved_ret = cur_ret_;
        cur_ret_ = canon(e->extra2);
        if (cur_ret_ == "void") cur_ret_.clear();
        scopes_.emplace_back();
        bool explicit_self = false;
        for (auto& c : e->children) {
            if (!c || c->kind != NodeKind::FieldDecl) continue;
            std::string t = canon(c->extra);
            if ((c->value == "self" || c->value == "__self") && t.empty()) t = self_type_;
            if (c->value == "self") explicit_self = true;
            declare(c->value, t);
        }
        if (!explicit_self && !self_type_.empty() && e->kind == NodeKind::MethodDecl)
            declare("self", self_type_);
        for (auto& c : e->children) {
            if (!c || c->kind == NodeKind::FieldDecl || c->kind == NodeKind::TypeParamDecl) continue;
            ty(c, "");
        }
        scopes_.pop_back();
        cur_ret_ = saved_ret;
        return "";
    }

    std::string call(const ASTNodePtr& e) {
        if (e->children.empty() || !e->children[0]) return "";
        const ASTNodePtr& callee = e->children[0];
        const Sig* sig = nullptr;
        std::string recv_t;
        Sig builtin;
        Sig closure_sig;
        auto closure_sig_of = [&](const std::string& t) -> bool {
            std::vector<std::string> ps;
            std::string r;
            if (!fntype::split_fn_type(t, ps, r)) return false;
            closure_sig.params.clear();
            for (auto& x : ps) closure_sig.params.push_back(canon(x));
            closure_sig.ret = r == "void" ? "" : canon(r);
            sig = &closure_sig;
            return true;
        };
        if (callee->kind == NodeKind::Identifier && is_extended(callee->value) &&
            lookup(callee->value).empty()) {
            // Extended numeric construction: decimal("1.20") /
            // decimal(5) / bigint("123...") / f32x4(a, b, c, d) /
            // f32x4(splat). Argument types are checked here so a
            // wrong shape is a diagnostic, not a C++ error.
            const std::string& tn = callee->value;
            size_t argc = e->children.size() - 1;
            if (tn == "decimal" || tn == "bigint") {
                if (argc != 1) {
                    error("XP2058", *callee, "`" + tn + "` construction takes 1 argument, found " +
                          std::to_string(argc));
                } else {
                    std::string got = ty(e->children[1], "");
                    bool ok = got.empty() || got == "auto" || got == "str" ||
                              is_int(got) || (tn == "decimal" && (is_fl(got) || got == "bigint"));
                    if (!ok)
                        error("XP2050", *e->children[1],
                              "mismatched types in `" + tn + "` construction: found `" + got + "`",
                              tn == "decimal" ? "construct from str, int, float or bigint"
                                              : "construct from str or int");
                }
            } else {
                int lanes = simd_lanes(tn);
                if (argc != 1 && argc != (size_t)lanes) {
                    error("XP2058", *callee, "`" + tn + "` construction takes 1 (splat) or " +
                          std::to_string(lanes) + " lane arguments, found " +
                          std::to_string(argc));
                    for (size_t i = 1; i < e->children.size(); i++) ty(e->children[i], "");
                } else {
                    for (size_t i = 1; i < e->children.size(); i++) {
                        std::string got = ty(e->children[i], simd_elem(tn));
                        compat(simd_elem(tn), got, *e->children[i], "lane argument");
                    }
                }
            }
            annotate(e, tn);
            return tn;
        }
        if (callee->kind == NodeKind::Identifier || callee->kind == NodeKind::PathExpr) {
            std::string vt = callee->kind == NodeKind::Identifier ? lookup(callee->value) : "";
            if (!closure_sig_of(vt)) {
                auto it = fns_.find(callee->value);
                if (it != fns_.end()) sig = &it->second;
            }
        } else if (callee->kind == NodeKind::MemberExpr && !callee->children.empty()) {
            // Enum variant construction `Option__str.Some("x")`: the
            // receiver is a type name, not a value; its type is the enum.
            if (callee->children[0] && callee->children[0]->kind == NodeKind::Identifier &&
                enum_variants_.count(callee->children[0]->value + "::" + callee->value)) {
                for (size_t i = 1; i < e->children.size(); i++) ty(e->children[i], "");
                return callee->children[0]->value;
            }
            recv_t = ty(callee->children[0], "");
            if (recv_t == "str") return str_method(e, callee);
            auto it = methods_.find(bare_name(recv_t) + "::" + callee->value);
            if (it != methods_.end()) sig = &it->second;
            else {
                auto ff = fields_.find(bare_name(recv_t));
                std::string ft;
                if (ff != fields_.end()) {
                    auto fit = ff->second.find(callee->value);
                    if (fit != ff->second.end()) ft = fit->second;
                }
                if (!closure_sig_of(ft) && builtin_method(recv_t, callee->value, builtin))
                    sig = &builtin;
                else if (is_extended(recv_t))
                    error("XP2057", *callee, "`" + recv_t + "` has no method `" +
                          callee->value + "`",
                          recv_t == "decimal"
                              ? "available: to_str, scale, quantize, set_scale, abs, sign, is_zero, to_float, to_bigint"
                              : recv_t == "bigint"
                              ? "available: to_str, abs, sign, is_zero, bit_len, pow, gcd"
                              : "available: lane, with_lane, sum, reduce_sum, dot, lane_min, lane_max, abs, to_str");
            }
        } else {
            closure_sig_of(ty(callee, ""));
        }
        if (sig == &builtin && e->children.size() - 1 != sig->params.size())
            error("XP2058", *callee, "this method takes " +
                  std::to_string(sig->params.size()) + " argument(s), found " +
                  std::to_string(e->children.size() - 1));
        for (size_t i = 1; i < e->children.size(); i++) {
            std::string want = (sig && i - 1 < sig->params.size()) ? sig->params[i - 1] : "";
            std::string got = ty(e->children[i], want);
            if (e->children[i]) compat(want, got, *e->children[i], "argument");
        }
        std::string ret = sig ? sig->ret : "";
        annotate(e, ret);
        return ret;
    }

    // `str` has a small fixed set of byte/char primitives (UTF-8 text); everything
    // richer is library code written on top of them. Each is rewritten here into a
    // call of the intrinsic `xp_str_<name>(s, args...)` that every backend provides.
    //   len() -> int                    byte length
    //   byte_at(i) -> u8                the byte at index i
    //   char_at(i) -> char              the UTF-8 sequence starting at byte i, decoded
    //                                   (a bad sequence decodes to U+FFFD)
    //   char_len_at(i) -> int           how many bytes that sequence occupies (1..4)
    //   slice(a, b) -> str              bytes [a, b)
    // Out-of-range indices panic.
    std::string str_method(const ASTNodePtr& e, const ASTNodePtr& callee) {
        struct M { const char* name; size_t arity; const char* ret; };
        static const M kMethods[] = {
            {"len", 0, "int"}, {"byte_at", 1, "u8"}, {"char_at", 1, "char"},
            {"char_len_at", 1, "int"}, {"slice", 2, "str"}};
        const M* m = nullptr;
        for (auto& k : kMethods) if (callee->value == k.name) m = &k;
        for (size_t i = 1; i < e->children.size(); i++) ty(e->children[i], "");
        if (!m) {
            error("XP2057", *callee, "`str` has no method `" + callee->value + "`",
                  "available: len, byte_at, char_at, char_len_at, slice (richer string "
                  "operations are library functions built on these)");
            return "";
        }
        if (e->children.size() - 1 != m->arity) {
            error("XP2058", *callee, "`str." + callee->value + "` takes " + std::to_string(m->arity) +
                                       " argument(s), found " + std::to_string(e->children.size() - 1));
            return m->ret;
        }
        ASTNodePtr recv = callee->children[0];
        auto id = std::make_shared<ASTNode>(NodeKind::Identifier, "xp_str_" + callee->value, callee->span.line);
        id->span = callee->span;
        std::vector<ASTNodePtr> nc;
        nc.push_back(id);
        nc.push_back(recv);
        for (size_t i = 1; i < e->children.size(); i++) nc.push_back(e->children[i]);
        e->children = std::move(nc);
        annotate(e, m->ret);
        return m->ret;
    }

    // Vec / Map / Set methods the backends implement natively. An empty
    // parameter type means "no constraint here" (indices are ordinary ints).
    static bool builtin_method(const std::string& recv, const std::string& m, Sig& out) {
        auto ga = generic_args(recv);
        if (recv.rfind("Vec<", 0) == 0 && ga.size() == 1) {
            const std::string& T = ga[0];
            if (m == "push") { out = {{T}, ""}; return true; }
            if (m == "reserve") { out = {{"int"}, ""}; return true; }
            if (m == "get")  { out = {{""}, T}; return true; }
            if (m == "set")  { out = {{"", T}, ""}; return true; }
            if (m == "pop")  { out = {{}, T}; return true; }
            if (m == "len")  { out = {{}, "int"}; return true; }
        } else if (recv.rfind("Map<", 0) == 0 && ga.size() == 2) {
            if (m == "set")    { out = {{ga[0], ga[1]}, ""}; return true; }
            if (m == "get")    { out = {{ga[0]}, ga[1]}; return true; }
            if (m == "has")    { out = {{ga[0]}, "bool"}; return true; }
            if (m == "remove") { out = {{ga[0]}, ""}; return true; }
            if (m == "len")    { out = {{}, "int"}; return true; }
        } else if (recv.rfind("Set<", 0) == 0 && ga.size() == 1) {
            if (m == "add")    { out = {{ga[0]}, "bool"}; return true; }
            if (m == "has")    { out = {{ga[0]}, "bool"}; return true; }
            if (m == "remove") { out = {{ga[0]}, ""}; return true; }
            if (m == "len")    { out = {{}, "int"}; return true; }
        } else if (recv == "decimal") {
            if (m == "to_str")    { out = {{}, "str"}; return true; }
            if (m == "scale")     { out = {{}, "int"}; return true; }
            if (m == "quantize" || m == "set_scale") { out = {{"int"}, "decimal"}; return true; }
            if (m == "abs")       { out = {{}, "decimal"}; return true; }
            if (m == "sign")      { out = {{}, "int"}; return true; }
            if (m == "is_zero")   { out = {{}, "bool"}; return true; }
            if (m == "to_float")  { out = {{}, "float"}; return true; }
            if (m == "to_bigint") { out = {{}, "bigint"}; return true; }
        } else if (recv == "bigint") {
            if (m == "to_str")  { out = {{}, "str"}; return true; }
            if (m == "abs")     { out = {{}, "bigint"}; return true; }
            if (m == "sign")    { out = {{}, "int"}; return true; }
            if (m == "is_zero") { out = {{}, "bool"}; return true; }
            if (m == "bit_len") { out = {{}, "int"}; return true; }
            if (m == "pow")     { out = {{"int"}, "bigint"}; return true; }
            if (m == "gcd")     { out = {{"bigint"}, "bigint"}; return true; }
        } else if (is_simd(recv)) {
            const std::string el = simd_elem(recv);
            if (m == "lane")      { out = {{"int"}, el}; return true; }
            if (m == "with_lane") { out = {{"int", el}, recv}; return true; }
            if (m == "sum" || m == "reduce_sum") { out = {{}, el}; return true; }
            if (m == "dot")       { out = {{recv}, el}; return true; }
            if (m == "lane_min" || m == "lane_max") { out = {{recv}, recv}; return true; }
            if (m == "abs")       { out = {{}, recv}; return true; }
            if (m == "to_str")    { out = {{}, "str"}; return true; }
        }
        return false;
    }
};

} // namespace

void canonicalize_type_names(Program& prog) {
    for (auto& n : prog) canon_walk(n);
}

std::vector<xphage::diag::Diagnostic> annotate_numeric_types(Program& prog) {
    for (auto& n : prog) canon_walk(n);
    Typer t;
    t.run(prog);
    return std::move(t.diags);
}

} // namespace xphage::sema
