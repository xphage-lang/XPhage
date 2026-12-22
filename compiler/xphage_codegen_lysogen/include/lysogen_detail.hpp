#pragma once
// xphage_codegen_lysogen internal: shared types/emitter/codegen state + FnGen declarations.
// ============================================================
// Lysogen backend (formerly xil-native).
// IR -> machine code -> XCU relocatable object (ELF on request).
// Correctness first: every IR register/parameter/global gets an
// 8-byte stack (or .bss/.data) slot; no register allocation.
// Values: int/bool/char/sized ints in the slot as i64 (sized
// values kept sign/zero-extended to 64 bits, wrapped on write),
// float as f64 bits (f32 kept rounded to single precision),
// str as XpStr* (xprt runtime). SysV AMD64 calling convention.
// ============================================================
#include "codegen_lysogen.hpp"
#include "lysogen.hpp"
#include "xphage/fn_type.hpp"
#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace xphage::codegen_lysogen {
using namespace xphage::ir;

namespace detail {

// ── Value types ───────────────────────────────────────────────
enum class Kind { Unknown, Int, Float, Bool, Str, Char, Void, Closure, Ptr, Agg, Unsupported };
struct VType {
    Kind kind = Kind::Unknown;
    int  width = 64;      // Int: 8/16/32/64
    bool uns = false;     // Int: unsigned
    bool f32 = false;     // Float: single precision
    std::string name;     // Unsupported: construct name for diagnostics
    bool known() const { return kind != Kind::Unknown; }
    bool is_int_like() const {
        return kind == Kind::Int || kind == Kind::Bool || kind == Kind::Char;
    }
};
inline VType vt_int(int w = 64, bool u = false) { VType t; t.kind = Kind::Int; t.width = w; t.uns = u; return t; }
inline VType vt_float(bool f32 = false) { VType t; t.kind = Kind::Float; t.f32 = f32; return t; }
inline VType vt_simple(Kind k) { VType t; t.kind = k; return t; }
inline VType vt_unsupported(const std::string& n) { VType t; t.kind = Kind::Unsupported; t.name = n; return t; }
inline VType vt_closure(const std::string& fn_type) { VType t; t.kind = Kind::Closure; t.name = fn_type; return t; }
inline VType vt_agg(const std::string& n) { VType t; t.kind = Kind::Agg; t.name = n; return t; }
inline bool scalar_kind(Kind k) {
    // Agg is one machine word too (pointer to the heap block /
    // XpVec / XpHMap / XpHSet), so it crosses registers, closure
    // environments and call boundaries exactly like Ptr.
    return k == Kind::Int || k == Kind::Float || k == Kind::Bool ||
           k == Kind::Str || k == Kind::Char || k == Kind::Closure ||
           k == Kind::Ptr || k == Kind::Agg;
}

inline std::string strip_ownership(std::string t) {
    for (;;) {
        if (t.compare(0, 4, "own ") == 0) t = t.substr(4);
        else if (t.compare(0, 4, "ref ") == 0) t = t.substr(4);
        else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
        else break;
    }
    return t;
}

// XPhage type name -> VType. Unknown names are Unsupported (named),
// never silently treated as int.
inline VType type_from_name(const std::string& raw) {
    std::string t = strip_ownership(raw);
    if (t.empty()) return VType{};
    if (t == "int" || t == "i64" || t == "isize") return vt_int(64);
    if (t == "i8") return vt_int(8);
    if (t == "i16") return vt_int(16);
    if (t == "i32") return vt_int(32);
    if (t == "u8") return vt_int(8, true);
    if (t == "u16") return vt_int(16, true);
    if (t == "u32") return vt_int(32, true);
    if (t == "u64" || t == "usize") return vt_int(64, true);
    if (t == "float" || t == "f64" || t == "double") return vt_float();
    if (t == "f32") return vt_float(true);
    if (t == "bool") return vt_simple(Kind::Bool);
    if (t == "str" || t == "string") return vt_simple(Kind::Str);
    if (t == "char") return vt_simple(Kind::Char);
    if (t == "void") return vt_simple(Kind::Void);
    if (xphage::fntype::is_fn_type(t)) return vt_closure(t);
    if (t.rfind("$env:", 0) == 0) return vt_simple(Kind::Ptr);
    // Raw pointer (FFI): one machine word, passed in a general
    // register exactly like int -- the extern ABI needs nothing more.
    if (t.compare(0, 5, "*mut ") == 0 || t.compare(0, 7, "*const ") == 0)
        return vt_simple(Kind::Ptr);
    // Aggregate values (v0.1.2 native parity): Vec/Map/Set, tuple,
    // forge and enum types (incl. monomorphised Name__args and
    // generic Name<args>) are heap-block pointers. Sema has
    // already validated the name; layout comes from the module's
    // type/enum declarations at descriptor-build time.
    if (!t.empty() && (t[0] == '(' ||
        std::isalpha((unsigned char)t[0]) || t[0] == '_'))
        return vt_agg(t);
    return vt_unsupported(t);
}

inline VType type_from_ir(IRType t, const std::string& type_name) {
    switch (t) {
        case IRType::Void: return vt_simple(Kind::Void);
        case IRType::I64: return vt_int(64);
        case IRType::F64: return vt_float();
        case IRType::Bool: return vt_simple(Kind::Bool);
        case IRType::String: return vt_simple(Kind::Str);
        case IRType::Struct: return type_from_name(type_name);
        case IRType::Ptr:
            if (type_name.rfind("$env:", 0) == 0) return vt_simple(Kind::Ptr);
            // Implicit method self: Ptr to the receiver aggregate.
            // The word is the aggregate pointer itself (mutation
            // through self must be visible to the caller).
            if (!type_name.empty()) return vt_agg(strip_ownership(type_name));
            return vt_unsupported("pointer with no pointee type");
        case IRType::Array: return vt_unsupported("array");
        case IRType::Func: return vt_closure(type_name);
        case IRType::Auto:
            return type_name.empty() ? VType{} : type_from_name(type_name);
    }
    return VType{};
}

inline std::string type_desc(const VType& t) {
    switch (t.kind) {
        case Kind::Int: return (t.uns ? "u" : "i") + std::to_string(t.width);
        case Kind::Float: return t.f32 ? "f32" : "float";
        case Kind::Bool: return "bool";
        case Kind::Str: return "str";
        case Kind::Char: return "char";
        case Kind::Void: return "void";
        case Kind::Closure: return t.name.empty() ? "closure" : t.name;
        case Kind::Ptr: return "pointer";
        case Kind::Agg: return t.name;
        case Kind::Unsupported: return t.name;
        default: return "unknown";
    }
}

// ── Operand literals ──────────────────────────────────────────
// IR operands are strings: %reg, or a literal in one of the forms
// ir_lower emits: 42, -7, 3.5, 1e3, true, 200@u8, 1.5@f32,
// 65@char, std::string("hi", 2), std::string(""), "hi", void.
struct Literal {
    bool is_literal = false;
    VType type;
    int64_t i = 0;
    double f = 0.0;
    std::string s; // decoded bytes for Str
};

inline bool decode_c_string(const std::string& body, std::string& out) {
    out.clear();
    for (size_t k = 0; k < body.size(); k++) {
        char c = body[k];
        if (c != '\\') { out += c; continue; }
        if (++k >= body.size()) return false;
        char e = body[k];
        switch (e) {
            case 'n': out += '\n'; break;
            case 't': out += '\t'; break;
            case 'r': out += '\r'; break;
            case '0': case '1': case '2': case '3':
            case '4': case '5': case '6': case '7': {
                int v = e - '0';
                for (int n = 0; n < 2 && k + 1 < body.size() &&
                     body[k+1] >= '0' && body[k+1] <= '7'; n++)
                    v = v * 8 + (body[++k] - '0');
                out += (char)v;
                break;
            }
            case 'x': {
                int v = 0; bool any = false;
                while (k + 1 < body.size() && std::isxdigit((unsigned char)body[k+1])) {
                    char h = body[++k];
                    v = v * 16 + (std::isdigit((unsigned char)h) ? h - '0'
                                  : (std::tolower((unsigned char)h) - 'a' + 10));
                    any = true;
                }
                if (!any) return false;
                out += (char)v;
                break;
            }
            default: out += e; break; // \" \\ \' etc.
        }
    }
    return true;
}

// Extract the quoted body of std::string("...", N) / "..." forms.
inline bool parse_string_literal(const std::string& v, std::string& decoded) {
    size_t q1 = v.find('"');
    if (q1 == std::string::npos) return false;
    std::string body;
    for (size_t k = q1 + 1; k < v.size(); k++) {
        if (v[k] == '\\' && k + 1 < v.size()) { body += v[k]; body += v[k+1]; k++; continue; }
        if (v[k] == '"') return decode_c_string(body, decoded);
        body += v[k];
    }
    return false;
}

inline bool looks_string_literal(const std::string& v) {
    if (v.size() >= 2 && v.front() == '"' && v.back() == '"') return true;
    return v.compare(0, 12, "std::string(") == 0;
}

inline Literal parse_literal(const std::string& v) {
    Literal lit;
    if (v.empty() || v[0] == '%') return lit;
    if (v == "true" || v == "false") {
        lit.is_literal = true; lit.type = vt_simple(Kind::Bool);
        lit.i = v == "true" ? 1 : 0; return lit;
    }
    if (v == "void") { lit.is_literal = true; lit.type = vt_simple(Kind::Void); return lit; }
    if (looks_string_literal(v)) {
        std::string dec;
        if (parse_string_literal(v, dec)) {
            lit.is_literal = true; lit.type = vt_simple(Kind::Str); lit.s = dec;
        }
        return lit;
    }
    // typed literal <value>@<type>
    std::string core = v;
    VType typed;
    size_t at = v.rfind('@');
    if (at != std::string::npos && at > 0) {
        VType tt = type_from_name(v.substr(at + 1));
        if (tt.known() && tt.kind != Kind::Unsupported) { core = v.substr(0, at); typed = tt; }
    }
    // numeric?
    std::string num;
    for (char c : core) if (c != '_') num += c;
    if (num.empty()) return lit;
    char* end = nullptr;
    bool is_float = num.find('.') != std::string::npos ||
                    ((num.find('e') != std::string::npos || num.find('E') != std::string::npos) &&
                     num.compare(0, 2, "0x") != 0 && num.compare(0, 2, "-0x") != 0);
    if (typed.kind == Kind::Float) is_float = true;
    if (is_float) {
        double d = std::strtod(num.c_str(), &end);
        if (end && *end == '\0') {
            lit.is_literal = true;
            lit.type = typed.known() ? typed : vt_float();
            lit.f = d;
        }
        return lit;
    }
    // integer (decimal / 0x / 0b), possibly > i64 max for u64
    {
        const char* p = num.c_str();
        bool neg = false;
        if (*p == '-' || *p == '+') { neg = *p == '-'; p++; }
        int base = 10;
        if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) base = 16;
        else if (p[0] == '0' && (p[1] == 'b' || p[1] == 'B')) base = 2;
        char* e2 = nullptr;
        unsigned long long u = std::strtoull(p, &e2, base);
        if (e2 && *e2 == '\0' && e2 != p) {
            lit.is_literal = true;
            lit.type = typed.known() ? typed : vt_int(64);
            lit.i = neg ? (int64_t)(0ull - u) : (int64_t)u;
            return lit;
        }
    }
    // Constant expression: ir_lower renders a pure-literal
    // binary/unary global initializer as text, e.g. `(40 + 2)`
    // or `-(1.5 * 2)`. Fold it here (C++ constant-initialization
    // shape) instead of rejecting the global as non-constant.
    // Integer arithmetic wraps in int64 like the runtime;
    // division/modulo by zero is not a constant.
    {
        struct Folder {
            const char* p;
            bool ok = true;
            bool is_float = false;
            void ws() { while (*p == ' ' || *p == '\t') p++; }
            double expr() {
                double v = term();
                for (;;) {
                    ws();
                    if (*p == '+') { p++; v += term(); }
                    else if (*p == '-') { p++; v -= term(); }
                    else return v;
                }
            }
            double term() {
                double v = factor();
                for (;;) {
                    ws();
                    if (*p == '*') { p++; v *= factor(); }
                    else if (*p == '/') {
                        p++; double d = factor();
                        if (d == 0) { ok = false; return 0; }
                        v = is_float ? v / d
                                     : (double)((int64_t)v / (int64_t)d);
                    } else if (*p == '%') {
                        p++; double d = factor();
                        if (d == 0 || is_float) { ok = false; return 0; }
                        v = (double)((int64_t)v % (int64_t)d);
                    } else return v;
                }
            }
            double factor() {
                ws();
                if (*p == '-') { p++; return -factor(); }
                if (*p == '+') { p++; return factor(); }
                if (*p == '(') {
                    p++; double v = expr(); ws();
                    if (*p != ')') { ok = false; return 0; }
                    p++; return v;
                }
                char* end = nullptr;
                double v = std::strtod(p, &end);
                if (end == p) { ok = false; return 0; }
                for (const char* q = p; q < end; q++)
                    if (*q == '.' || *q == 'e' || *q == 'E')
                        is_float = true;
                p = end;
                return v;
            }
        };
        Folder f{core.c_str()};
        double v = f.expr();
        f.ws();
        if (f.ok && *f.p == '\0' &&
            (core.find('(') != std::string::npos ||
             core.find('+') != std::string::npos ||
             core.find('*') != std::string::npos)) {
            lit.is_literal = true;
            if (f.is_float || typed.kind == Kind::Float) {
                lit.type = typed.known() ? typed : vt_float();
                lit.f = v;
            } else {
                lit.type = typed.known() ? typed : vt_int(64);
                lit.i = (int64_t)v;
            }
        }
    }
    return lit;
}

inline bool is_reg(const std::string& v) { return !v.empty() && v[0] == '%'; }
inline std::string reg_name(const std::string& v) { return is_reg(v) ? v.substr(1) : v; }

inline bool is_terminator(IROpcode op) {
    return op == IROpcode::Br || op == IROpcode::BrCond ||
           op == IROpcode::Ret || op == IROpcode::Unreachable;
}
inline bool known_opcode(IROpcode op) {
    return (int)op >= (int)IROpcode::Add && (int)op <= (int)IROpcode::Nop;
}


// ── Canonicalization ──────────────────────────────────────────
inline IRModule canonicalize_ir(IRModule mod) {
    for (auto& fn : mod.functions) {
        if (fn.blocks.empty()) continue; // declaration (extern/signature-only)
        for (size_t bi = 0; bi < fn.blocks.size(); bi++) {
            auto& blk = fn.blocks[bi];
            // truncate after first terminator (unreachable tail)
            for (size_t ii = 0; ii < blk.instrs.size(); ii++) {
                if (is_terminator(blk.instrs[ii].op)) {
                    blk.instrs.resize(ii + 1);
                    break;
                }
            }
            if (!blk.instrs.empty() && is_terminator(blk.instrs.back().op))
                continue;
            IRInstr term;
            if (bi + 1 < fn.blocks.size()) {
                term.op = IROpcode::Br;
                term.operands = {fn.blocks[bi + 1].label};
            } else {
                term.op = IROpcode::Ret;
                bool value_fn = fn.name == "main" ||
                    (fn.ret_type != IRType::Void && fn.ret_type != IRType::Auto);
                term.operands = {value_fn ? "0" : "void"};
            }
            blk.instrs.push_back(std::move(term));
        }
    }
    return mod;
}

// ── Native optimizer, first pass ──────────────────────────────
// Bounded, semantics-preserving IR cleanup shared by the x86_64
// and AArch64 emitters (this is not an SSA rewrite):
//   * block-local integer constant propagation + folding
//     (arithmetic, bitwise, comparisons, and/or/not, brcond on a
//     constant), invalidated by any call and by redefinition;
//   * algebraic identities for plain int arithmetic
//     (x+0, x*1, x*0, x/1, x%1, x&-1, shifts by 0, ...);
//   * dead pure-instruction elimination (never Div/Mod: they can
//     panic; never calls/stores/loads: they can have effects).
// Sized-integer and float arithmetic are left untouched: their
// wrapping/rounding rules are the emitters' business, and a
// wrong fold is a silent wrong answer. Division/modulo by a
// constant is strength-reduced in the emitters (magic multiply),
// not here, so the panic contract stays in one place.
inline IRModule optimize_ir(IRModule mod) {
    auto int_lit = [](const std::string& o, int64_t& v) {
        Literal l = parse_literal(o);
        if (!l.is_literal || l.type.kind != Kind::Int) return false;
        // A literal above INT64_MAX is a u64 value whose bit
        // pattern parse_literal reports as negative: folding or
        // substituting it as a signed constant would change the
        // type the emitters infer (beam printed -1 for u64 max).
        std::string core = o.substr(0, o.find('@'));
        std::string digits;
        for (char c : core) if (c != '_') digits += c;
        if (!digits.empty() && digits[0] != '-' && digits[0] != '+') {
            __int128 acc = 0;
            int base = 10;
            size_t i = 0;
            if (digits.compare(0, 2, "0x") == 0 ||
                digits.compare(0, 2, "0X") == 0) { base = 16; i = 2; }
            else if (digits.compare(0, 2, "0b") == 0 ||
                     digits.compare(0, 2, "0B") == 0) { base = 2; i = 2; }
            for (; i < digits.size(); i++) {
                char c = digits[i];
                int d = c >= '0' && c <= '9' ? c - '0'
                      : c >= 'a' && c <= 'f' ? c - 'a' + 10
                      : c >= 'A' && c <= 'F' ? c - 'A' + 10 : -1;
                if (d < 0 || d >= base) break;
                acc = acc * base + d;
                if (acc > (__int128)INT64_MAX) return false;
            }
        }
        v = l.i;
        return true;
    };
    auto plain_int = [](const IRInstr& ins) {
        return ins.ty.empty() || ins.ty == "int" || ins.ty == "i64";
    };
    for (auto& fn : mod.functions) {
        if (fn.blocks.empty()) continue;
        for (auto& blk : fn.blocks) {
            std::unordered_map<std::string, int64_t> konst;
            std::vector<IRInstr> out;
            auto subst = [&](std::string& o) {
                if (!is_reg(o)) return;
                auto it = konst.find(reg_name(o));
                if (it != konst.end()) o = std::to_string(it->second);
            };
            for (auto ins : blk.instrs) {
                bool is_call = ins.op == IROpcode::Call ||
                               ins.op == IROpcode::TailCall ||
                               ins.op == IROpcode::CallClosure;
                // Substitute known constants into pure operands.
                // Call operands are excluded: a ref/mut_ref argument
                // must keep its slot address, not become a literal.
                if (!is_call && ins.op != IROpcode::Phi &&
                    ins.op != IROpcode::AddrOf &&
                    ins.op != IROpcode::GEP && ins.op != IROpcode::GEPAddr &&
                    ins.op != IROpcode::EnumMatch) {
                    size_t n_sub = ins.operands.size();
                    if (ins.op == IROpcode::Store && n_sub > 1)
                        n_sub = 1; // operand[1] is the destination
                    for (size_t i = 0; i < n_sub; i++) subst(ins.operands[i]);
                }
                bool folded = false;
                int64_t fold_val = 0;
                bool fold_bool = false;
                bool bool_val = false;
                if (plain_int(ins) && ins.operands.size() == 2 &&
                    !ins.dest.empty()) {
                    int64_t a, b;
                    bool a_lit = int_lit(ins.operands[0], a);
                    bool b_lit = int_lit(ins.operands[1], b);
                    const std::string& op = ins.extra;
                    bool bitwise = ins.op == IROpcode::Add &&
                        (op == "&" || op == "|" || op == "^" ||
                         op == "<<" || op == ">>");
                    if (a_lit && b_lit &&
                        (ins.op == IROpcode::Add || ins.op == IROpcode::Sub ||
                         ins.op == IROpcode::Mul || ins.op == IROpcode::Div ||
                         ins.op == IROpcode::Mod)) {
                        uint64_t ua = (uint64_t)a, ub = (uint64_t)b;
                        bool ok = true;
                        if (bitwise) {
                            if (op == "&") fold_val = (int64_t)(ua & ub);
                            else if (op == "|") fold_val = (int64_t)(ua | ub);
                            else if (op == "^") fold_val = (int64_t)(ua ^ ub);
                            else if (op == "<<")
                                fold_val = (int64_t)(ua << (b & 63));
                            else fold_val = a >> (b & 63);
                        } else if (ins.op == IROpcode::Add)
                            fold_val = (int64_t)(ua + ub);
                        else if (ins.op == IROpcode::Sub)
                            fold_val = (int64_t)(ua - ub);
                        else if (ins.op == IROpcode::Mul)
                            fold_val = (int64_t)(ua * ub);
                        else if (b == 0 || (a == INT64_MIN && b == -1))
                            ok = false; // panic stays a runtime panic
                        else if (ins.op == IROpcode::Div) fold_val = a / b;
                        else fold_val = a % b;
                        folded = ok;
                    } else if (a_lit && b_lit &&
                               (ins.op == IROpcode::Eq || ins.op == IROpcode::Ne ||
                                ins.op == IROpcode::Lt || ins.op == IROpcode::Le ||
                                ins.op == IROpcode::Gt || ins.op == IROpcode::Ge)) {
                        fold_bool = true;
                        bool_val = ins.op == IROpcode::Eq ? a == b
                                 : ins.op == IROpcode::Ne ? a != b
                                 : ins.op == IROpcode::Lt ? a < b
                                 : ins.op == IROpcode::Le ? a <= b
                                 : ins.op == IROpcode::Gt ? a > b : a >= b;
                    } else if ((ins.op == IROpcode::And ||
                                ins.op == IROpcode::Or) && a_lit && b_lit) {
                        fold_bool = true;
                        bool_val = ins.op == IROpcode::And
                            ? (a != 0 && b != 0) : (a != 0 || b != 0);
                    } else if (!bitwise && ins.op != IROpcode::Div &&
                               ins.op != IROpcode::Mod &&
                               (a_lit != b_lit)) {
                        // Algebraic identities: one constant side.
                        int64_t c = a_lit ? a : b;
                        const std::string& x =
                            a_lit ? ins.operands[1] : ins.operands[0];
                        const std::string* ident = nullptr;
                        bool zero_result = false;
                        if (ins.op == IROpcode::Add && c == 0) ident = &x;
                        else if (ins.op == IROpcode::Sub && b_lit && c == 0)
                            ident = &x;
                        else if (ins.op == IROpcode::Mul && c == 1) ident = &x;
                        else if (ins.op == IROpcode::Mul && c == 0)
                            zero_result = true;
                        if (ident || zero_result) {
                            IRInstr st;
                            st.op = IROpcode::Store;
                            st.dest = ins.dest;
                            st.operands = {zero_result ? std::string("0")
                                                       : *ident,
                                           ins.dest};
                            st.extra = "=";
                            st.line = ins.line;
                            ins = st;
                            if (zero_result) {
                                konst[reg_name(ins.operands[1])] = 0;
                            } else {
                                konst.erase(reg_name(ins.operands[1]));
                            }
                            out.push_back(ins);
                            continue;
                        }
                    } else if (bitwise && b_lit) {
                        const std::string& x = ins.operands[0];
                        const std::string* ident = nullptr;
                        bool zero_result = false;
                        if (op == "&" && b == -1) ident = &x;
                        else if (op == "&" && b == 0) zero_result = true;
                        else if ((op == "|" || op == "^") && b == 0)
                            ident = &x;
                        else if ((op == "<<" || op == ">>") && (b & 63) == 0)
                            ident = &x;
                        if (ident || zero_result) {
                            IRInstr st;
                            st.op = IROpcode::Store;
                            st.dest = ins.dest;
                            st.operands = {zero_result ? std::string("0")
                                                       : *ident,
                                           ins.dest};
                            st.extra = "=";
                            st.line = ins.line;
                            ins = st;
                            if (zero_result)
                                konst[reg_name(ins.operands[1])] = 0;
                            else
                                konst.erase(reg_name(ins.operands[1]));
                            out.push_back(ins);
                            continue;
                        }
                    } else if (ins.op == IROpcode::Div && b_lit && b == 1) {
                        IRInstr st;
                        st.op = IROpcode::Store;
                            st.dest = ins.dest;
                        st.operands = {ins.operands[0], ins.dest};
                        st.extra = "=";
                        st.line = ins.line;
                        konst.erase(reg_name(ins.dest));
                        out.push_back(st);
                        continue;
                    } else if (ins.op == IROpcode::Mod && b_lit &&
                               (b == 1 || b == -1)) {
                        // x % 1 == x % -1 == 0 for every x except
                        // INT64_MIN % -1, which panics in the
                        // language: only fold b == 1.
                        if (b == 1) {
                            IRInstr st;
                            st.op = IROpcode::Store;
                            st.dest = ins.dest;
                            st.operands = {"0", ins.dest};
                            st.extra = "=";
                            st.line = ins.line;
                            konst[reg_name(ins.dest)] = 0;
                            out.push_back(st);
                            continue;
                        }
                    }
                }
                if (folded || fold_bool) {
                    IRInstr st;
                    st.op = IROpcode::Store;
                            st.dest = ins.dest;
                    st.operands = {fold_bool
                                       ? std::string(bool_val ? "true"
                                                              : "false")
                                       : std::to_string(fold_val),
                                   ins.dest};
                    st.extra = "=";
                    st.line = ins.line;
                    if (folded) konst[reg_name(ins.dest)] = fold_val;
                    else konst.erase(reg_name(ins.dest));
                    out.push_back(st);
                    continue;
                }
                if (ins.op == IROpcode::BrCond &&
                    ins.operands.size() == 3) {
                    int64_t c;
                    Literal l = parse_literal(ins.operands[0]);
                    bool known = int_lit(ins.operands[0], c) ||
                        (l.is_literal && l.type.kind == Kind::Bool &&
                         (c = l.i, true));
                    if (known) {
                        IRInstr br;
                        br.op = IROpcode::Br;
                        br.operands = {ins.operands[c != 0 ? 1 : 2]};
                        br.line = ins.line;
                        out.push_back(br);
                        continue;
                    }
                }
                // Invalidation / constant definition tracking.
                if (is_call) konst.clear();
                if (!ins.dest.empty()) konst.erase(reg_name(ins.dest));
                if (ins.op == IROpcode::Store &&
                    ins.operands.size() == 2) {
                    bool plain = ins.extra == "=" || ins.extra.empty() ||
                        (ins.extra != "+=" && ins.extra != "-=" &&
                         ins.extra != "*=" && ins.extra != "/=" &&
                         ins.extra != "%=" && ins.extra != "&=" &&
                         ins.extra != "|=" && ins.extra != "^=" &&
                         ins.extra != "<<=" && ins.extra != ">>=" &&
                         ins.extra != "str_append");
                    int64_t v;
                    if (plain && int_lit(ins.operands[0], v))
                        konst[reg_name(ins.operands[1])] = v;
                    else
                        konst.erase(reg_name(ins.operands[1]));
                }
                if (ins.op == IROpcode::EnumMatch &&
                    ins.operands.size() >= 2)
                    konst.erase(reg_name(ins.operands[1]));
                out.push_back(ins);
            }
            blk.instrs = std::move(out);
        }
        // Temp-destination forwarding + dead pure-instruction
        // elimination to a fixpoint. An arithmetic/comparison
        // temp whose only use is a plain store into a variable
        // writes the variable directly (sum = sum + x paid a
        // temp store + reload per loop iteration).
        for (int round = 0; round < 8; round++) {
            {
                std::unordered_map<std::string, int> uses0;
                std::unordered_set<std::string> store_dsts0;
                for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (ins.op == IROpcode::Store && i == 1) {
                            store_dsts0.insert(reg_name(ins.operands[i]));
                            continue;
                        }
                        if (ins.op == IROpcode::EnumMatch && i == 1)
                            continue;
                        if (is_reg(ins.operands[i]))
                            uses0[reg_name(ins.operands[i])]++;
                    }
                }
                for (auto& blk : fn.blocks) {
                    std::vector<IRInstr> kept;
                    for (size_t ii = 0; ii < blk.instrs.size(); ii++) {
                        IRInstr ins = blk.instrs[ii];
                        bool fwd = (ins.op == IROpcode::Add ||
                            ins.op == IROpcode::Sub ||
                            ins.op == IROpcode::Mul ||
                            ins.op == IROpcode::Div ||
                            ins.op == IROpcode::Mod ||
                            ins.op == IROpcode::Eq ||
                            ins.op == IROpcode::Ne ||
                            ins.op == IROpcode::Lt ||
                            ins.op == IROpcode::Le ||
                            ins.op == IROpcode::Gt ||
                            ins.op == IROpcode::Ge ||
                            ins.op == IROpcode::And ||
                            ins.op == IROpcode::Or ||
                            ins.op == IROpcode::Not) &&
                            plain_int(ins) && !ins.dest.empty() &&
                            uses0[reg_name(ins.dest)] == 1 &&
                            !store_dsts0.count(reg_name(ins.dest)) &&
                            ii + 1 < blk.instrs.size() &&
                            blk.instrs[ii + 1].op == IROpcode::Store &&
                            blk.instrs[ii + 1].operands.size() == 2 &&
                            blk.instrs[ii + 1].operands[0] == ins.dest &&
                            blk.instrs[ii + 1].operands[1] != ins.dest &&
                            (blk.instrs[ii + 1].extra == "=" ||
                             blk.instrs[ii + 1].extra.empty() ||
                             (blk.instrs[ii + 1].extra != "+=" &&
                              blk.instrs[ii + 1].extra != "-=" &&
                              blk.instrs[ii + 1].extra != "*=" &&
                              blk.instrs[ii + 1].extra != "/=" &&
                              blk.instrs[ii + 1].extra != "%=" &&
                              blk.instrs[ii + 1].extra != "str_append"));
                        // String concat must not forward into an
                        // owned slot directly: the plain store's
                        // copy-in is what makes the slot own its
                        // buffer. plain_int + a str literal operand
                        // is the concat shape; exclude it. (A str
                        // register operand with plain_int ty cannot
                        // be valid int arithmetic.)
                        if (fwd) {
                            for (auto& o : ins.operands) {
                                Literal l = parse_literal(o);
                                if (l.is_literal &&
                                    l.type.kind == Kind::Str)
                                    fwd = false;
                            }
                        }
                        if (fwd) {
                            ins.dest = blk.instrs[ii + 1].operands[1];
                            kept.push_back(ins);
                            ii++; // drop the store
                            continue;
                        }
                        kept.push_back(ins);
                    }
                    blk.instrs = std::move(kept);
                }
            }
            std::unordered_map<std::string, int> uses;
            std::unordered_set<std::string> store_dsts;
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
                for (size_t i = 0; i < ins.operands.size(); i++) {
                    if (ins.op == IROpcode::Store && i == 1) {
                        store_dsts.insert(reg_name(ins.operands[i]));
                        continue;
                    }
                    if (ins.op == IROpcode::EnumMatch && i == 1) continue;
                    if (is_reg(ins.operands[i]))
                        uses[reg_name(ins.operands[i])]++;
                }
            }
            bool changed = false;
            for (auto& blk : fn.blocks) {
                std::vector<IRInstr> kept;
                for (auto& ins : blk.instrs) {
                    bool pure = ins.op == IROpcode::Add ||
                        ins.op == IROpcode::Sub || ins.op == IROpcode::Mul ||
                        ins.op == IROpcode::Eq || ins.op == IROpcode::Ne ||
                        ins.op == IROpcode::Lt || ins.op == IROpcode::Le ||
                        ins.op == IROpcode::Gt || ins.op == IROpcode::Ge ||
                        ins.op == IROpcode::And || ins.op == IROpcode::Or ||
                        ins.op == IROpcode::Not;
                    // String concat is an Add with a str operand:
                    // it allocates, but a dead result is still
                    // unobservable except for the leak the frame
                    // release would have freed. Keep it unless the
                    // operands are plainly integer.
                    if (pure && ins.op == IROpcode::Add) {
                        for (auto& o : ins.operands) {
                            Literal l = parse_literal(o);
                            if (l.is_literal &&
                                l.type.kind == Kind::Str)
                                pure = false;
                        }
                        if (!plain_int(ins)) pure = false;
                    }
                    if (pure && !ins.dest.empty() &&
                        !uses.count(reg_name(ins.dest)) &&
                        !store_dsts.count(reg_name(ins.dest))) {
                        changed = true;
                        continue;
                    }
                    kept.push_back(ins);
                }
                blk.instrs = std::move(kept);
            }
            if (!changed) break;
        }
    }
    return mod;
}

// Signed division by a constant via magic multiplication
// (Hacker's Delight): q = mulhi(M, n), adjust, arithmetic shift,
// sign correction. Valid for d not in {0, 1, -1}; those keep the
// hardware path (0 and INT64_MIN / -1 panic by contract).
struct DivMagic { int64_t m; int s; };
inline DivMagic div_magic_for(int64_t d) {
    uint64_t ad = d < 0 ? (uint64_t)(-(d + 1)) + 1 : (uint64_t)d;
    uint64_t t = 0x8000000000000000ULL + (d < 0 ? 1 : 0);
    uint64_t anc = t - 1 - t % ad;
    int p = 63;
    uint64_t q1 = 0x8000000000000000ULL / anc;
    uint64_t r1 = 0x8000000000000000ULL % anc;
    uint64_t q2 = 0x8000000000000000ULL / ad;
    uint64_t r2 = 0x8000000000000000ULL % ad;
    uint64_t delta;
    do {
        p++;
        q1 *= 2; r1 *= 2; if (r1 >= anc) { q1++; r1 -= anc; }
        q2 *= 2; r2 *= 2; if (r2 >= ad) { q2++; r2 -= ad; }
        delta = ad - r2;
    } while (q1 < delta || (q1 == delta && r1 == 0));
    int64_t m = (int64_t)(q2 + 1);
    if (d < 0) m = -m;
    return {m, p - 64};
}

// Which frame slots must be zero-initialised in the prologue?
// Owned str/closure/aggregate slots are read by the frame
// release at every return, so they always are (must_zero).
// Any other slot whose every use is preceded by a definition in
// the entry block, or in the same block as the use, can skip
// zeroing (recursive fib paid a store per slot per call).
// Everything else keeps the defined-as-0 behaviour.
inline std::unordered_set<std::string> slots_needing_zero(
        const IRFunction& fn,
        const std::unordered_set<std::string>& must_zero) {
    std::unordered_set<std::string> need = must_zero;
    std::unordered_set<std::string> params;
    for (auto& p : fn.params) params.insert(p.name);
    // entry_defs: defined in entry block; entry_first_use_ok:
    // no entry use before its entry definition.
    std::unordered_set<std::string> entry_defs;
    std::unordered_set<std::string> entry_bad;
    if (!fn.blocks.empty()) {
        std::unordered_set<std::string> defined = params;
        for (auto& ins : fn.blocks[0].instrs) {
            for (size_t i = 0; i < ins.operands.size(); i++) {
                if (ins.op == IROpcode::Store && i == 1) continue;
                if (ins.op == IROpcode::EnumMatch && i == 1) continue;
                if (is_reg(ins.operands[i]) &&
                    !defined.count(reg_name(ins.operands[i])))
                    entry_bad.insert(reg_name(ins.operands[i]));
            }
            if (!ins.dest.empty()) {
                defined.insert(reg_name(ins.dest));
                entry_defs.insert(reg_name(ins.dest));
            }
            if (ins.op == IROpcode::Store && ins.operands.size() == 2) {
                defined.insert(reg_name(ins.operands[1]));
                entry_defs.insert(reg_name(ins.operands[1]));
            }
            if (ins.op == IROpcode::EnumMatch &&
                ins.operands.size() >= 2) {
                defined.insert(reg_name(ins.operands[1]));
                entry_defs.insert(reg_name(ins.operands[1]));
            }
        }
    }
    // For uses outside entry: safe iff defined in entry (dominates
    // every block) or defined earlier in the same block.
    for (size_t bi = 1; bi < fn.blocks.size(); bi++) {
        std::unordered_set<std::string> defined = entry_defs;
        for (auto& p : fn.params) defined.insert(p.name);
        for (auto& ins : fn.blocks[bi].instrs) {
            for (size_t i = 0; i < ins.operands.size(); i++) {
                if (ins.op == IROpcode::Store && i == 1) continue;
                if (ins.op == IROpcode::EnumMatch && i == 1) continue;
                if (is_reg(ins.operands[i]) &&
                    !defined.count(reg_name(ins.operands[i])))
                    need.insert(reg_name(ins.operands[i]));
            }
            if (!ins.dest.empty()) defined.insert(reg_name(ins.dest));
            if (ins.op == IROpcode::Store && ins.operands.size() == 2)
                defined.insert(reg_name(ins.operands[1]));
            if (ins.op == IROpcode::EnumMatch &&
                ins.operands.size() >= 2)
                defined.insert(reg_name(ins.operands[1]));
        }
    }
    for (auto& n : entry_bad)
        if (!params.count(n)) need.insert(n);
    for (auto& n : params) need.erase(n);
    for (auto& n : must_zero) need.insert(n);
    return need;
}

// ── Verifier ──────────────────────────────────────────────────
inline std::vector<std::string> verify_ir(const IRModule& mod) {
    std::vector<std::string> errors;
    std::unordered_set<std::string> globals;
    for (auto& g : mod.globals) globals.insert(g.name);

    for (auto& fn : mod.functions) {
        if (fn.blocks.empty()) continue; // declaration
        std::string where = "pulse '" + fn.name + "'";
        std::unordered_set<std::string> labels;
        for (auto& blk : fn.blocks) {
            if (!labels.insert(blk.label).second)
                errors.push_back(where + ": duplicate block label '" + blk.label + "'");
        }
        // Definitions: params + globals + every dest (phi included).
        // A use is legal if its definition is in an earlier-or-same
        // block position, or anywhere when the use is in a block
        // reachable only via a back edge (loop-carried registers are
        // reassigned in the loop body and read in the header, which
        // precedes the body in block order — the IR is not SSA).
        // So: defined-somewhere-in-function is the check, plus a
        // stricter same-block order check for straight-line code in
        // the entry block before any branch target.
        std::unordered_set<std::string> defined;
        for (auto& p : fn.params) defined.insert(p.name);
        for (auto& g : globals) defined.insert(g);
        // Closure captures live in the environment, not a register
        // definition: they are defined for the lifted body.
        for (auto& [cn, ct] : xphage::fntype::parse_captures(fn.captures))
            defined.insert(cn);
        for (auto& blk : fn.blocks)
            for (auto& ins : blk.instrs) {
                if (!ins.dest.empty()) defined.insert(reg_name(ins.dest));
                // EnumMatch extracts the variant payload into its
                // second operand register — a definition, not a use.
                if (ins.op == IROpcode::EnumMatch && ins.operands.size() > 1 &&
                    !ins.operands[1].empty())
                    defined.insert(reg_name(ins.operands[1]));
            }

        for (auto& blk : fn.blocks) {
            if (blk.instrs.empty() || !is_terminator(blk.instrs.back().op)) {
                errors.push_back(where + ", block '" + blk.label +
                                 "': block does not end with a terminator");
            }
            for (size_t ii = 0; ii < blk.instrs.size(); ii++) {
                const auto& ins = blk.instrs[ii];
                std::string at = where + ", block '" + blk.label + "', " +
                                 ir_opcode_name(ins.op);
                if (!known_opcode(ins.op)) {
                    errors.push_back(at + ": unknown opcode " +
                                     std::to_string((int)ins.op));
                    continue;
                }
                if (is_terminator(ins.op) && ii + 1 != blk.instrs.size())
                    errors.push_back(at + ": terminator is not the last "
                                     "instruction in its block");
                // branch targets
                if (ins.op == IROpcode::Br) {
                    if (ins.operands.size() != 1 ||
                        !labels.count(ins.operands[0]))
                        errors.push_back(at + ": branch to unknown label '" +
                            (ins.operands.empty() ? std::string() : ins.operands[0]) + "'");
                }
                if (ins.op == IROpcode::BrCond) {
                    if (ins.operands.size() != 3) {
                        errors.push_back(at + ": brcond needs condition + 2 labels");
                    } else {
                        for (int k = 1; k < 3; k++)
                            if (!labels.count(ins.operands[k]))
                                errors.push_back(at + ": branch to unknown label '" +
                                                 ins.operands[k] + "'");
                    }
                }
                // register uses (skip label operands of branches)
                size_t first_op = 0;
                if (ins.op == IROpcode::Br) first_op = ins.operands.size();
                if (ins.op == IROpcode::BrCond) first_op = 1;
                size_t last_op = ins.operands.size();
                if (ins.op == IROpcode::BrCond && last_op > 1) last_op = 1;
                if (ins.op == IROpcode::EnumMatch && last_op > 1) last_op = 1;
                for (size_t oi = first_op; oi < last_op; oi++) {
                    const std::string& o = ins.operands[oi];
                    if (is_reg(o) && !defined.count(reg_name(o)))
                        errors.push_back(at + ": use of undefined register '" + o + "'");
                    if (o == "%<lowering-error>" || o == "%<lowering-undef>")
                        errors.push_back(at + ": lowering produced placeholder '" + o + "'");
                }
                if (ins.op == IROpcode::Store && ins.operands.size() == 2 &&
                    is_reg(ins.operands[1]) && !defined.count(reg_name(ins.operands[1])))
                    errors.push_back(at + ": store to undefined register '" +
                                     ins.operands[1] + "'");
            }
        }
    }
    return errors;
}

// ── x86_64 emitter ────────────────────────────────────────────
// Registers (encoding): rax0 rcx1 rdx2 rbx3 rsp4 rbp5 rsi6 rdi7
// r8..r15 = 8..15. We use rax/rcx/rdx as scratch, r10/r11 extra.
struct Reloc {
    size_t offset;       // in .text, of the 4-byte field
    std::string symbol;  // external or defined symbol name
    int type;            // 2 = R_X86_64_PC32, 4 = PLT32
    int64_t addend;
};
struct DefinedSym {
    std::string name;
    int section;         // 1=.text 2=.rodata 3=.data 4=.bss
    uint64_t value;      // offset in section
    uint64_t size;
    bool global;
};

struct Emitter {
    std::vector<uint8_t> text;
    std::vector<uint8_t> rodata;
    std::vector<uint8_t> data;
    uint64_t bss_size = 0;
    std::vector<Reloc> relocs;
    std::vector<DefinedSym> defined;
    std::set<std::string> externs;
    // local label fixups within .text
    struct Fixup { size_t offset; std::string label; }; // rel32 field
    std::vector<Fixup> fixups;
    // AArch64 branch fixups: kind 0 = B (imm26), 1 = B.cond (imm19)
    struct ArmFixup { size_t offset; std::string label; int kind; };
    std::vector<ArmFixup> arm_fixups;
    bool aarch64 = false;
    std::unordered_map<std::string, size_t> labels;

    void b(uint8_t v) { text.push_back(v); }
    void word(uint32_t w) { for (int k = 0; k < 4; k++) b((w >> (8*k)) & 0xff); }
    void bytes(std::initializer_list<uint8_t> vs) { for (auto v : vs) b(v); }
    void imm32(int32_t v) { for (int k = 0; k < 4; k++) b((v >> (8*k)) & 0xff); }
    void imm64(uint64_t v) { for (int k = 0; k < 8; k++) b((v >> (8*k)) & 0xff); }
    size_t pos() const { return text.size(); }

    // REX.W + opcode, reg field = reg, rm = modrm byte supplied by caller pieces
    void rex(bool w, int reg, int rm) {
        b(0x40 | (w ? 8 : 0) | ((reg >> 3) & 1) << 2 | ((rm >> 3) & 1));
    }
    // mov r64, imm64
    void mov_imm64(int reg, uint64_t v) { rex(true, 0, reg); b(0xB8 | (reg & 7)); imm64(v); }
    // mov r64, imm32 (sign-extended)
    void mov_imm32(int reg, int32_t v) { rex(true, 0, reg); b(0xC7); b(0xC0 | (reg & 7)); imm32(v); }
    // mov dst, src (r64)
    void mov_rr(int dst, int src) { rex(true, src, dst); b(0x89); b(0xC0 | ((src & 7) << 3) | (dst & 7)); }
    // mov [rbp+disp], src ; disp negative, fits i32
    void store_slot(int32_t disp, int src) {
        rex(true, src, 5); b(0x89);
        if (disp >= -128 && disp <= 127) { b(0x40 | ((src & 7) << 3) | 5); b((uint8_t)disp); }
        else { b(0x80 | ((src & 7) << 3) | 5); imm32(disp); }
    }
    void load_slot(int dst, int32_t disp) {
        rex(true, dst, 5); b(0x8B);
        if (disp >= -128 && disp <= 127) { b(0x40 | ((dst & 7) << 3) | 5); b((uint8_t)disp); }
        else { b(0x80 | ((dst & 7) << 3) | 5); imm32(disp); }
    }
    void lea_slot(int dst, int32_t disp) {
        rex(true, dst, 5); b(0x8D);
        if (disp >= -128 && disp <= 127) { b(0x40 | ((dst & 7) << 3) | 5); b((uint8_t)disp); }
        else { b(0x80 | ((dst & 7) << 3) | 5); imm32(disp); }
    }
    // mov dst, [src]
    void load_ptr(int dst, int src) {
        rex(true, dst, src); b(0x8B);
        if ((src & 7) == 4) { b(0x00 | ((dst & 7) << 3) | 4); b(0x24); }       // [rsp]
        else if ((src & 7) == 5) { b(0x40 | ((dst & 7) << 3) | 5); b(0); }    // [rbp+0]
        else b(0x00 | ((dst & 7) << 3) | (src & 7));
    }
    // mov [dst], src
    void store_ptr(int dst, int src) {
        rex(true, src, dst); b(0x89);
        if ((dst & 7) == 4) { b(0x00 | ((src & 7) << 3) | 4); b(0x24); }
        else if ((dst & 7) == 5) { b(0x40 | ((src & 7) << 3) | 5); b(0); }
        else b(0x00 | ((src & 7) << 3) | (dst & 7));
    }
    // ALU r/m64, r64 : op add0 or1 adc2 sbb3 and4 sub5 xor6 cmp7 (reg-field /digit for imm)
    void alu_rr(int digit, int dst, int src) {
        static const uint8_t opc[] = {0x01,0x09,0x11,0x19,0x21,0x29,0x31,0x39};
        rex(true, src, dst); b(opc[digit]); b(0xC0 | ((src & 7) << 3) | (dst & 7));
    }
    void alu_imm(int digit, int dst, int32_t v) {
        rex(true, 0, dst);
        if (v >= -128 && v <= 127) { b(0x83); b(0xC0 | (digit << 3) | (dst & 7)); b((uint8_t)v); }
        else { b(0x81); b(0xC0 | (digit << 3) | (dst & 7)); imm32(v); }
    }
    void test_rr(int a, int c) { rex(true, c, a); b(0x85); b(0xC0 | ((c & 7) << 3) | (a & 7)); }
    void imul_rr(int dst, int src) { rex(true, dst, src); b(0x0F); b(0xAF); b(0xC0 | ((dst & 7) << 3) | (src & 7)); }
    void idiv_r(int src) { rex(true, 0, src); b(0xF7); b(0xF8 | (src & 7)); } // /7
    void imul_r(int src) { rex(true, 0, src); b(0xF7); b(0xE8 | (src & 7)); } // /5: rdx:rax = rax*src
    // imul dst, src, imm32
    void imul_imm(int dst, int src, int32_t imm) {
        rex(true, dst, src); b(0x69);
        b(0xC0 | ((dst & 7) << 3) | (src & 7)); imm32(imm);
    }
    // shl/shr/sar dst, imm8 (digit /4 /5 /7)
    void shift_imm(int digit, int dst, int imm) {
        rex(true, 0, dst); b(0xC1);
        b(0xC0 | (digit << 3) | (dst & 7)); b((uint8_t)imm);
    }
    void div_r(int src) { rex(true, 0, src); b(0xF7); b(0xF0 | (src & 7)); }  // /6
    void cqo() { bytes({0x48, 0x99}); }
    void neg_r(int r) { rex(true, 0, r); b(0xF7); b(0xD8 | (r & 7)); }
    void not_r(int r) { rex(true, 0, r); b(0xF7); b(0xD0 | (r & 7)); }
    void shift_cl(int digit, int dst) { // shl /4, shr /5, sar /7 ; count in cl
        rex(true, 0, dst); b(0xD3); b(0xC0 | (digit << 3) | (dst & 7));
    }
    void setcc(int cc, int dst) { // setcc r8 (low byte), dst must be rax/rcx/rdx/rsi/rdi
        b(0x0F); b(0x90 | cc); b(0xC0 | (dst & 7));
    }
    void movzx_byte(int dst) { // movzx dst, dst.b (dst in rax/rcx/rdx)
        rex(true, dst, dst); b(0x0F); b(0xB6); b(0xC0 | ((dst & 7) << 3) | (dst & 7));
    }
    // sign/zero extend low width bits of rax in place
    void extend_rax(int width, bool uns) {
        if (width >= 64) return;
        if (uns) {
            if (width == 32) { b(0x89); b(0xC0); } // mov eax,eax
            else { // movzx eax, ax/al
                b(0x0F); b(width == 16 ? 0xB7 : 0xB6); b(0xC0);
            }
        } else {
            if (width == 32) bytes({0x48, 0x63, 0xC0});      // movsxd rax,eax
            else if (width == 16) bytes({0x48, 0x0F, 0xBF, 0xC0}); // movsx rax,ax
            else bytes({0x48, 0x0F, 0xBE, 0xC0});            // movsx rax,al
        }
    }
    // SSE: xmm regs 0..7 only (enough: xmm0/xmm1 scratch, arg regs)
    void movsd_load_slot(int xmm, int32_t disp) {
        bytes({0xF2, 0x0F, 0x10});
        if (disp >= -128 && disp <= 127) { b(0x40 | (xmm << 3) | 5); b((uint8_t)disp); }
        else { b(0x80 | (xmm << 3) | 5); imm32(disp); }
    }
    void movsd_store_slot(int32_t disp, int xmm) {
        bytes({0xF2, 0x0F, 0x11});
        if (disp >= -128 && disp <= 127) { b(0x40 | (xmm << 3) | 5); b((uint8_t)disp); }
        else { b(0x80 | (xmm << 3) | 5); imm32(disp); }
    }
    void movsd_rr(int dst, int src) { bytes({0xF2, 0x0F, 0x10, (uint8_t)(0xC0 | (dst << 3) | src)}); }
    void movq_xmm_rax(int xmm) { bytes({0x66, 0x48, 0x0F, 0x6E, (uint8_t)(0xC0 | (xmm << 3))}); }
    void movq_rax_xmm(int xmm) { bytes({0x66, 0x48, 0x0F, 0x7E, (uint8_t)(0xC0 | (xmm << 3))}); }
    void sse_rr(uint8_t opc, int dst, int src) { // addsd 58 sub 5C mul 59 div 5E
        bytes({0xF2, 0x0F, opc, (uint8_t)(0xC0 | (dst << 3) | src)});
    }
    void comisd(int a, int c) { bytes({0x66, 0x0F, 0x2F, (uint8_t)(0xC0 | (a << 3) | c)}); }
    void cvtsi2sd(int xmm, int src) {
        b(0xF2); rex(true, xmm, src); b(0x0F); b(0x2A); b(0xC0 | ((xmm & 7) << 3) | (src & 7));
    }
    void cvttsd2si(int dst, int xmm) {
        b(0xF2); rex(true, dst, xmm); b(0x0F); b(0x2C); b(0xC0 | ((dst & 7) << 3) | (xmm & 7));
    }
    void cvtsd2ss_xmm0() { bytes({0xF2, 0x0F, 0x5A, 0xC0}); }
    void cvtss2sd_xmm0() { bytes({0xF3, 0x0F, 0x5A, 0xC0}); }
    void xorps_xmm(int x) { bytes({0x0F, 0x57, (uint8_t)(0xC0 | (x << 3) | x)}); }

    void push_r(int r) { if (r >= 8) b(0x41); b(0x50 | (r & 7)); }
    void pop_r(int r) { if (r >= 8) b(0x41); b(0x58 | (r & 7)); }
    void sub_rsp(int32_t n) { if (n) alu_imm(5, 4, n); }
    void add_rsp(int32_t n) { if (n) alu_imm(0, 4, n); }

    void label(const std::string& name) { labels[name] = pos(); }
    void jmp_label(const std::string& name) {
        b(0xE9); fixups.push_back({pos(), name}); imm32(0);
    }
    void jcc_label(int cc, const std::string& name) {
        b(0x0F); b(0x80 | cc); fixups.push_back({pos(), name}); imm32(0);
    }
    // call symbol (PLT32)
    void call_sym(const std::string& sym) {
        b(0xE8);
        relocs.push_back({pos(), sym, 4, -4});
        imm32(0);
    }
    // call *reg (indirect, for closure calls)
    void call_r(int reg) { rex(true, 0, reg); b(0xFF); b(0xD0 | (reg & 7)); }
    // mov dst, [src+disp]
    void load_ptr_off(int dst, int src, int32_t disp) {
        rex(true, dst, src); b(0x8B);
        if (disp >= -128 && disp <= 127) { b(0x40 | ((dst & 7) << 3) | (src & 7)); b((uint8_t)disp); }
        else { b(0x80 | ((dst & 7) << 3) | (src & 7)); imm32(disp); }
    }
    // mov [dst+disp], src
    void store_ptr_off(int dst, int32_t disp, int src) {
        rex(true, src, dst); b(0x89);
        if (disp >= -128 && disp <= 127) { b(0x40 | ((src & 7) << 3) | (dst & 7)); b((uint8_t)disp); }
        else { b(0x80 | ((src & 7) << 3) | (dst & 7)); imm32(disp); }
    }
    // mov dst, [base + idx*8] (idx must not be rsp)
    void load_indexed(int dst, int base, int idx) {
        rex(true, dst, base);
        if (idx >= 8) text[text.size() - 1] |= 0x02; // REX.X
        b(0x8B); b(0x00 | ((dst & 7) << 3) | 4);
        b(0xC0 | ((idx & 7) << 3) | (base & 7));
    }
    // mov [base + idx*8], src (idx must not be rsp)
    void store_indexed(int base, int idx, int src) {
        rex(true, src, base);
        if (idx >= 8) text[text.size() - 1] |= 0x02; // REX.X
        b(0x89); b(0x00 | ((src & 7) << 3) | 4);
        b(0xC0 | ((idx & 7) << 3) | (base & 7));
    }
    // lea reg, [rip + sym] (PC32, addend -4)
    void lea_sym(int reg, const std::string& sym) {
        rex(true, reg, 0); b(0x8D); b(0x00 | ((reg & 7) << 3) | 5);
        relocs.push_back({pos(), sym, 2, -4});
        imm32(0);
    }
    // mov reg, [rip + sym]
    void load_sym(int reg, const std::string& sym) {
        rex(true, reg, 0); b(0x8B); b(0x00 | ((reg & 7) << 3) | 5);
        relocs.push_back({pos(), sym, 2, -4});
        imm32(0);
    }
    // mov [rip + sym], reg
    void store_sym(const std::string& sym, int reg) {
        rex(true, reg, 0); b(0x89); b(0x00 | ((reg & 7) << 3) | 5);
        relocs.push_back({pos(), sym, 2, -4});
        imm32(0);
    }
    void resolve_fixups(std::string& err) {
        for (auto& f : fixups) {
            auto it = labels.find(f.label);
            if (it == labels.end()) { err = "internal: undefined label " + f.label; return; }
            int32_t rel = (int32_t)((int64_t)it->second - (int64_t)(f.offset + 4));
            std::memcpy(&text[f.offset], &rel, 4);
        }
        fixups.clear();
        for (auto& f : arm_fixups) {
            auto it = labels.find(f.label);
            if (it == labels.end()) { err = "internal: undefined label " + f.label; return; }
            int64_t rel = (int64_t)it->second - (int64_t)f.offset;
            if (rel % 4 != 0) { err = "internal: unaligned AArch64 branch"; return; }
            int64_t imm = rel / 4;
            uint32_t w;
            std::memcpy(&w, &text[f.offset], 4);
            if (f.kind == 0) { // B imm26
                if (imm < -(1LL << 25) || imm >= (1LL << 25)) {
                    err = "lysogen: AArch64 branch out of range (function too large)";
                    return;
                }
                w |= (uint32_t)(imm & 0x3ffffff);
            } else { // B.cond imm19
                if (imm < -(1LL << 18) || imm >= (1LL << 18)) {
                    err = "lysogen: AArch64 conditional branch out of range (function too large)";
                    return;
                }
                w |= (uint32_t)((imm & 0x7ffff) << 5);
            }
            std::memcpy(&text[f.offset], &w, 4);
        }
        arm_fixups.clear();
    }
    // intern a rodata blob, return its symbol name
    std::unordered_map<std::string, std::string> rodata_syms;
    std::string intern_rodata(const std::string& bytes_in, bool nul_terminate) {
        std::string key = bytes_in + (nul_terminate ? std::string("\0", 1) : std::string());
        auto it = rodata_syms.find(key);
        if (it != rodata_syms.end()) return it->second;
        while (rodata.size() % 8) rodata.push_back(0);
        std::string sym = ".Lro" + std::to_string(defined.size()) + "_" +
                          std::to_string(rodata.size());
        defined.push_back({sym, 2, rodata.size(), bytes_in.size() + (nul_terminate ? 1 : 0), false});
        rodata.insert(rodata.end(), bytes_in.begin(), bytes_in.end());
        if (nul_terminate) rodata.push_back(0);
        rodata_syms[key] = sym;
        return sym;
    }
};

// ── ELF64 relocatable writer ──────────────────────────────────
// Sections: null, .text, .rodata, .data, .bss, .symtab,
// .strtab, .shstrtab, .rela.text
inline bool write_elf(const std::string& path, Emitter& e, std::string& err,
               uint16_t machine = 62 /* EM_X86_64 */) {
    // symbol table: 0=null, then defined (locals first), then externs
    struct Sym { std::string name; uint8_t info; uint16_t shndx; uint64_t value; uint64_t size; };
    std::vector<Sym> syms;
    syms.push_back({"", 0, 0, 0, 0});
    // section symbols for .text/.rodata/.data/.bss (indices 1..4)
    const char* sec_names[] = {"", ".text", ".rodata", ".data", ".bss"};
    for (int i = 1; i <= 4; i++) syms.push_back({sec_names[i], 0x03, (uint16_t)i, 0, 0});
    size_t first_global = syms.size();
    std::unordered_map<std::string, uint32_t> sym_index;
    // locals first (rodata blobs, local globals), then globals, then externs
    std::vector<const DefinedSym*> ordered;
    for (auto& d : e.defined) if (!d.global) ordered.push_back(&d);
    size_t local_count = syms.size() + ordered.size();
    for (auto& d : e.defined) if (d.global) ordered.push_back(&d);
    (void)first_global;
    for (auto* d : ordered) {
        sym_index[d->name] = (uint32_t)syms.size();
        syms.push_back({d->name, (uint8_t)((d->global ? 1 : 0) << 4 | 0),
                        (uint16_t)d->section, d->value, d->size});
    }
    for (auto& x : e.externs) {
        if (sym_index.count(x)) continue;
        sym_index[x] = (uint32_t)syms.size();
        syms.push_back({x, 0x10, 0, 0, 0}); // GLOBAL, UND
    }
    // string tables
    std::string strtab(1, '\0');
    std::vector<uint32_t> name_off;
    for (auto& s : syms) {
        if (s.name.empty()) { name_off.push_back(0); continue; }
        name_off.push_back((uint32_t)strtab.size());
        strtab += s.name; strtab += '\0';
    }
    static const char shstr_data[] =
        "\0.text\0.rodata\0.data\0.bss\0.symtab\0.strtab\0.shstrtab\0.rela.text\0.note.GNU-stack\0";
    std::string shstr(shstr_data, sizeof(shstr_data) - 1);
    auto sh_name = [&](const std::string& n) {
        return (uint32_t)shstr.find(n + '\0');
    };
    // rela.text
    struct Rela { uint64_t off; uint64_t info; int64_t addend; };
    std::vector<Rela> relas;
    for (auto& r : e.relocs) {
        auto it = sym_index.find(r.symbol);
        if (it == sym_index.end()) { err = "internal: reloc to unknown symbol " + r.symbol; return false; }
        relas.push_back({r.offset, ((uint64_t)it->second << 32) | (uint32_t)r.type, r.addend});
    }
    // layout
    auto align = [](uint64_t v, uint64_t a) { return (v + a - 1) / a * a; };
    uint64_t off = 64; // ehdr
    uint64_t text_off = off; off += e.text.size();
    off = align(off, 8); uint64_t rodata_off = off; off += e.rodata.size();
    off = align(off, 8); uint64_t data_off = off; off += e.data.size();
    uint64_t bss_off = off; // SHT_NOBITS: no file bytes
    off = align(off, 8); uint64_t symtab_off = off; off += syms.size() * 24;
    uint64_t strtab_off = off; off += strtab.size();
    uint64_t shstr_off = off; off += shstr.size();
    off = align(off, 8); uint64_t rela_off = off; off += relas.size() * 24;
    off = align(off, 8); uint64_t shdr_off = off;

    std::vector<uint8_t> out;
    auto put = [&](const void* p, size_t n) {
        const uint8_t* c = (const uint8_t*)p; out.insert(out.end(), c, c + n);
    };
    auto pad_to = [&](uint64_t target) { while (out.size() < target) out.push_back(0); };
    auto u16 = [&](uint16_t v) { put(&v, 2); };
    auto u32 = [&](uint32_t v) { put(&v, 4); };
    auto u64 = [&](uint64_t v) { put(&v, 8); };
    auto i64 = [&](int64_t v) { put(&v, 8); };

    // ELF header
    uint8_t ident[16] = {0x7f,'E','L','F',2,1,1,0,0,0,0,0,0,0,0,0};
    put(ident, 16);
    u16(1);      // ET_REL
    u16(machine); // EM_X86_64 (62) or EM_AARCH64 (183)
    u32(1);      // version
    u64(0);      // entry
    u64(0);      // phoff
    u64(shdr_off);
    u32(0);      // flags
    u16(64);     // ehsize
    u16(0); u16(0); // phentsize, phnum
    u16(64);     // shentsize
    u16(10);     // shnum
    u16(7);      // shstrndx
    pad_to(text_off); put(e.text.data(), e.text.size());
    pad_to(rodata_off); put(e.rodata.data(), e.rodata.size());
    pad_to(data_off); put(e.data.data(), e.data.size());
    pad_to(symtab_off);
    for (size_t i = 0; i < syms.size(); i++) {
        u32(name_off[i]); out.push_back(syms[i].info); out.push_back(0);
        u16(syms[i].shndx); u64(syms[i].value); u64(syms[i].size);
    }
    pad_to(strtab_off); put(strtab.data(), strtab.size());
    pad_to(shstr_off); put(shstr.data(), shstr.size());
    pad_to(rela_off);
    for (auto& r : relas) { u64(r.off); u64(r.info); i64(r.addend); }
    pad_to(shdr_off);
    auto shdr = [&](const std::string& name, uint32_t type, uint64_t flags,
                    uint64_t offset, uint64_t size, uint32_t link, uint32_t info,
                    uint64_t addralign, uint64_t entsize) {
        u32(name.empty() ? 0 : sh_name(name)); u32(type); u64(flags); u64(0);
        u64(offset); u64(size); u32(link); u32(info); u64(addralign); u64(entsize);
    };
    shdr("", 0, 0, 0, 0, 0, 0, 0, 0);
    shdr(".text", 1, 0x6, text_off, e.text.size(), 0, 0, 16, 0);       // ALLOC|EXEC
    shdr(".rodata", 1, 0x2, rodata_off, e.rodata.size(), 0, 0, 8, 0);  // ALLOC
    shdr(".data", 1, 0x3, data_off, e.data.size(), 0, 0, 8, 0);        // ALLOC|WRITE
    shdr(".bss", 8, 0x3, bss_off, e.bss_size, 0, 0, 8, 0);             // NOBITS
    shdr(".symtab", 2, 0, symtab_off, syms.size() * 24, 6, (uint32_t)local_count, 8, 24);
    shdr(".strtab", 3, 0, strtab_off, strtab.size(), 0, 0, 1, 0);
    shdr(".shstrtab", 3, 0, shstr_off, shstr.size(), 0, 0, 1, 0);
    shdr(".rela.text", 4, 0, rela_off, relas.size() * 24, 5, 1, 8, 24);
    shdr(".note.GNU-stack", 1, 0, off, 0, 0, 0, 1, 0); // non-executable stack

    std::ofstream f(path, std::ios::binary);
    if (!f) { err = "cannot write object file: " + path; return false; }
    f.write((const char*)out.data(), out.size());
    if (!f) { err = "failed writing object file: " + path; return false; }
    return true;
}

// XCU emission from the same Emitter state write_elf uses:
// sections .text/.rodata/.data/.bss, defined + extern symbols,
// relocations mapped to architecture-neutral XCU types.
inline bool write_xcu_obj(const std::string& path, Emitter& e, std::string& err,
                   bool aarch64) {
    lysogen::LinkObject obj;
    obj.arch = aarch64 ? lysogen::XCU_AARCH64 : lysogen::XCU_X86_64;
    auto add_sec = [&](const char* name, uint8_t kind, uint32_t align,
                       const std::vector<uint8_t>& data, uint64_t bss) {
        lysogen::LinkSection s;
        s.name = name; s.kind = kind; s.align = align;
        s.data = data; s.bss_size = bss;
        obj.sections.push_back(std::move(s));
    };
    add_sec(".text", lysogen::XCU_TEXT, 16, e.text, 0);
    add_sec(".rodata", lysogen::XCU_RODATA, 8, e.rodata, 0);
    add_sec(".data", lysogen::XCU_DATA, 8, e.data, 0);
    add_sec(".bss", lysogen::XCU_BSS, 8, {}, e.bss_size);
    std::unordered_map<std::string, uint32_t> sym_index;
    for (auto& d : e.defined) {
        lysogen::LinkSymbol s;
        s.name = d.name;
        s.section = (int32_t)d.section - 1;  // Emitter: 1=.text..
        s.value = d.value; s.size = d.size; s.global = d.global;
        s.is_object = d.section != 1;
        sym_index[s.name] = (uint32_t)obj.symbols.size();
        obj.symbols.push_back(std::move(s));
    }
    for (auto& x : e.externs) {
        if (sym_index.count(x)) continue;
        lysogen::LinkSymbol s;
        s.name = x; s.section = -1; s.global = true;
        sym_index[s.name] = (uint32_t)obj.symbols.size();
        obj.symbols.push_back(std::move(s));
    }
    for (auto& r : e.relocs) {
        auto it = sym_index.find(r.symbol);
        if (it == sym_index.end()) {
            err = "internal: reloc to unknown symbol " + r.symbol;
            return false;
        }
        uint32_t type = 0;
        if (aarch64) {
            if (r.type == 283) type = lysogen::XCU_R_CALL26;
            else if (r.type == 275) type = lysogen::XCU_R_ADR_PG_HI21;
            else if (r.type == 277) type = lysogen::XCU_R_ADD_LO12;
            else if (r.type == 286) type = lysogen::XCU_R_LDST64_LO12;
        } else {
            if (r.type == 2) type = lysogen::XCU_R_PC32;
            else if (r.type == 4) type = lysogen::XCU_R_PLT32;
            else if (r.type == 1) type = lysogen::XCU_R_ABS64;
        }
        if (!type) {
            err = "internal: unmapped relocation type " +
                  std::to_string(r.type);
            return false;
        }
        obj.relocs.push_back({0, (uint64_t)r.offset, type, it->second,
                              r.addend});
    }
    return lysogen::write_xcu(path, obj, err);
}

inline std::string mangle(const std::string& name) {
    if (name == "main") return "main";
    std::string out = "xp_";
    for (size_t i = 0; i < name.size(); i++) {
        char c = name[i];
        if (std::isalnum((unsigned char)c) || c == '_') out += c;
        else {
            char buf[8]; std::snprintf(buf, sizeof buf, "_x%02x_", (unsigned char)c);
            out += buf;
        }
    }
    return out;
}

// ── Code generation ───────────────────────────────────────────
struct FnSig {
    const IRFunction* fn = nullptr;
    VType ret;
    std::vector<VType> params;
    // Per-parameter passing: 0 = value (copy), 1 = ref,
    // 2 = mut_ref. Ref/mut_ref parameters alias the caller's
    // storage: the caller passes the address of its slot/field/
    // global and the callee dereferences on every read/write
    // (the field-reference mechanism), so mutation through a
    // mut_ref parameter reaches the caller on every type —
    // scalar, str, closure and aggregate alike. The qualifier
    // survives IR lowering in the parameter's type_name
    // ("mut_ref Rng", "ref Vec<int>", "mut_ref int").
    std::vector<char> param_ref;
};
inline char param_ref_kind(const IRParam& p) {
    if (p.type_name.compare(0, 4, "ref ") == 0) return 1;
    if (p.type_name.compare(0, 8, "mut_ref ") == 0) return 2;
    return 0;
}
struct GlobalInfo {
    const IRGlobal* g = nullptr;
    VType type;
    std::string sym;
};

struct Codegen {
    const IRModule& mod;
    Emitter e;
    std::string err;
    std::unordered_map<std::string, FnSig> fns;
    std::unordered_map<std::string, GlobalInfo> globals;
    std::unordered_set<std::string> reachable;

    explicit Codegen(const IRModule& m) : mod(m) {}

    bool fail(const std::string& msg) { if (err.empty()) err = msg; return false; }
    std::string unsupported(const std::string& fn, const std::string& what) {
        return "lysogen: unsupported construct in pulse '" + fn + "': " + what +
               " (no fallback to another backend; use --backend=xil or --backend=llvm for this program)";
    }

    // signature-only helpers the native backend maps to libm/xprt
    static bool is_libm_helper(const std::string& n) {
        static const std::set<std::string> s = {
            "sqrt","cbrt","pow","exp","exp2","log","log2","log10","sin","cos","tan",
            "asin","acos","atan","atan2","sinh","cosh","tanh","floor","ceil","round",
            "trunc","fabs","fmod","hypot","fmin","fmax"};
        return s.count(n) != 0;
    }

    bool analyze() {
        for (auto& fn : mod.functions) {
            FnSig sig; sig.fn = &fn;
            sig.ret = type_from_ir(fn.ret_type, fn.ret_type_name);
            if (fn.name == "main" && !sig.ret.known()) sig.ret = vt_int(64);
            if (fn.name != "main" && !sig.ret.known()) sig.ret = vt_simple(Kind::Void);
            for (auto& p : fn.params) {
                sig.params.push_back(type_from_ir(p.type, p.type_name));
                sig.param_ref.push_back(param_ref_kind(p));
            }
            auto inserted = fns.emplace(fn.name, sig);
            if (!inserted.second) {
                // Duplicate extern/signature-only declarations of
                // the same runtime helper (io and net both declare
                // xprt_byte_str) are one symbol, not a conflict.
                // A duplicate with a body on both sides is.
                bool existing_decl = inserted.first->second.fn->blocks.empty();
                bool this_decl = fn.blocks.empty();
                if (!existing_decl && !this_decl)
                    return fail("lysogen: duplicate pulse definition '" + fn.name + "'");
                if (existing_decl && !this_decl)
                    inserted.first->second = sig;
            }
        }
        auto main_it = fns.find("main");
        if (main_it == fns.end() || main_it->second.fn->blocks.empty())
            return fail("lysogen: no 'main' pulse (and no top-level statements) to use as entry point");
        // reachability from main through Call extra names
        std::vector<std::string> work = {"main"};
        while (!work.empty()) {
            std::string cur = work.back(); work.pop_back();
            if (!reachable.insert(cur).second) continue;
            auto it = fns.find(cur);
            if (it == fns.end()) continue;
            for (auto& blk : it->second.fn->blocks)
                for (auto& ins : blk.instrs) {
                    if ((ins.op == IROpcode::Call || ins.op == IROpcode::TailCall) &&
                        fns.count(ins.extra))
                        work.push_back(ins.extra);
                    if (ins.op == IROpcode::MakeClosure) {
                        std::string lifted = ins.extra.substr(0, ins.extra.find('\n'));
                        if (fns.count(lifted)) work.push_back(lifted);
                    }
                    // absorb registers its handler function by name;
                    // it is reachable even though no Call names it.
                    if (ins.op == IROpcode::Absorb && fns.count(ins.extra))
                        work.push_back(ins.extra);
                }
        }
        // globals: only constant-initialized scalar/str globals
        for (auto& g : mod.globals) {
            GlobalInfo gi; gi.g = &g; gi.type = type_from_ir(g.type, g.type_name);
            gi.sym = "xp_g_" + mangle(g.name).substr(3);
            globals[g.name] = gi;
        }
        return true;
    }

    bool emit_globals() {
        // Which globals are referenced by reachable functions?
        std::set<std::string> used;
        for (auto& name : reachable) {
            auto it = fns.find(name);
            if (it == fns.end()) continue;
            for (auto& blk : it->second.fn->blocks)
                for (auto& ins : blk.instrs)
                    for (auto& o : ins.operands)
                        if (is_reg(o) && globals.count(reg_name(o)))
                            used.insert(reg_name(o));
        }
        // Globals stored by __xp_init_globals (aggregate/computed
        // flux initializers) get their real value there; creating
        // the empty shape in the main prologue first would only
        // leak it when the initializer overwrites the slot.
        std::unordered_set<std::string> init_stored;
        {
            auto iit = fns.find("__xp_init_globals");
            if (iit != fns.end() && iit->second.fn)
                for (auto& blk : iit->second.fn->blocks)
                    for (auto& ins : blk.instrs)
                        if (ins.op == IROpcode::Store &&
                            ins.extra == "global_init" &&
                            ins.operands.size() == 2)
                            init_stored.insert(reg_name(ins.operands[1]));
        }
        for (auto& gname : used) {
            auto& gi = globals[gname];
            const IRGlobal& g = *gi.g;
            // flux is module-level mutable state: same storage and
            // load/store path as any other global (emit/absorb remain
            // hard errors in emit_instr).
            if (gi.type.kind == Kind::Unsupported)
                return fail(unsupported("main", "global '" + g.name + "' of type '" + gi.type.name + "'"));
            if (!gi.type.known()) gi.type = vt_int(64);
            Literal init = parse_literal(g.init_value);
            if (gi.type.kind == Kind::Str && !init.is_literal && !g.init_value.empty()) {
                init.is_literal = true; init.type = vt_simple(Kind::Str);
                init.s = g.init_value; // IR stores str global inits unquoted
            }
            if (!g.init_value.empty() && !init.is_literal)
                return fail(unsupported("main", "global '" + g.name +
                    "' with non-constant initializer '" + g.init_value + "'"));
            if (gi.type.kind == Kind::Agg) {
                // Empty aggregate created in main prologue via
                // xprt_agg_clone(NULL, desc) (empty shape).
                if (!g.init_value.empty())
                    return fail(unsupported("main", "aggregate global '" +
                        g.name + "' with an initializer"));
                e.defined.push_back({gi.sym, 4, e.bss_size, 8, false});
                e.bss_size += 8;
                if (!init_stored.count(gname))
                    agg_globals.push_back({gi.sym, gi.type.name});
            } else if (gi.type.kind == Kind::Str) {
                // XpStr* created lazily? No: store pointer slot in .bss and
                // initialize in main prologue via xprt_str_new. Record it.
                e.defined.push_back({gi.sym, 4, e.bss_size, 8, false});
                e.bss_size += 8;
                if (!init_stored.count(gname))
                    str_globals.push_back({gi.sym, init.is_literal ? init.s : std::string()});
            } else if (init.is_literal && (init.i != 0 || init.f != 0.0)) {
                while (e.data.size() % 8) e.data.push_back(0);
                e.defined.push_back({gi.sym, 3, e.data.size(), 8, false});
                uint64_t bits;
                if (gi.type.kind == Kind::Float) {
                    double d = init.type.kind == Kind::Float ? init.f : (double)init.i;
                    if (gi.type.f32) d = (float)d;
                    std::memcpy(&bits, &d, 8);
                } else bits = (uint64_t)init.i;
                for (int k = 0; k < 8; k++) e.data.push_back((bits >> (8*k)) & 0xff);
            } else {
                e.defined.push_back({gi.sym, 4, e.bss_size, 8, false});
                e.bss_size += 8;
            }
        }
        return true;
    }
    std::vector<std::pair<std::string, std::string>> str_globals; // sym, initial text
    std::vector<std::pair<std::string, std::string>> agg_globals; // sym, type name
};


// ── Aggregate layout / clone descriptors ──────────────────────
// Descriptor grammar is documented in xprt.h (xprt_agg_clone /
// xprt_agg_eq). Layout: Vec/Map/Set are the runtime container
// pointers; forge/tuple are word blocks in field order; enum is
// [tag][payload...] sized to the widest variant.
struct AggLayout {
    const IRTypeDecl* forge = nullptr;
    const IREnumDecl* enm = nullptr;
    std::vector<std::string> args;      // Vec/Map/Set/tuple parts
    std::string kind;                   // Vec Map Set Tuple Forge Enum Unknown
};
inline AggLayout agg_layout(const IRModule& mod, const std::string& raw) {
    AggLayout L;
    std::string t = strip_ownership(raw);
    auto inner_args = [&](const std::string& pre) {
        std::string in = t.substr(pre.size(), t.size() - pre.size() - 1);
        return xphage::fntype::split_top_level(in);
    };
    if (t.rfind("Vec<", 0) == 0 && t.back() == '>') { L.kind = "Vec"; L.args = inner_args("Vec<"); return L; }
    if (t.rfind("Map<", 0) == 0 && t.back() == '>') { L.kind = "Map"; L.args = inner_args("Map<"); return L; }
    if (t.rfind("Set<", 0) == 0 && t.back() == '>') { L.kind = "Set"; L.args = inner_args("Set<"); return L; }
    if (!t.empty() && t.front() == '(' && t.back() == ')') {
        L.kind = "Tuple";
        L.args = xphage::fntype::split_top_level(t.substr(1, t.size() - 2));
        return L;
    }
    for (auto& d : mod.types) if (d.name == t) { L.kind = "Forge"; L.forge = &d; return L; }
    for (auto& d : mod.enums) if (d.name == t) { L.kind = "Enum"; L.enm = &d; return L; }
    // Generic spelling Name<args> whose monomorphised decl is
    // Name__args: try that before giving up.
    size_t lt = t.find('<');
    if (lt != std::string::npos && t.back() == '>') {
        std::string mangled = t.substr(0, lt);
        for (auto& a : xphage::fntype::split_top_level(
                 t.substr(lt + 1, t.size() - lt - 2))) {
            std::string clean;
            for (char c : a) clean += std::isalnum((unsigned char)c) ? c : '_';
            mangled += "__" + clean;
        }
        AggLayout m = agg_layout(mod, mangled);
        if (m.kind != "Unknown") return m;
    }
    L.kind = "Unknown";
    return L;
}
inline std::string param_type_name(const IRParam& p) {
    if (!p.type_name.empty()) return strip_ownership(p.type_name);
    switch (p.type) {
        case IRType::I64: return "int";
        case IRType::F64: return "float";
        case IRType::Bool: return "bool";
        case IRType::String: return "str";
        case IRType::Func: return "pulse() -> int";
        case IRType::Ptr: return "*mut int";
        default: return "int";
    }
}
inline std::string agg_descriptor(const IRModule& mod, const std::string& raw,
                           int depth = 0) {
    std::string t = strip_ownership(raw);
    VType vt = type_from_name(t);
    switch (vt.kind) {
        case Kind::Str: return "s";
        case Kind::Float: return "f";
        case Kind::Closure: return "k";
        case Kind::Ptr: return "p";
        case Kind::Agg: break;
        case Kind::Int: return vt.uns ? "u" : "i";
        default: return "i";
    }
    if (depth > 12) return "p"; // recursive type: shallow at the cycle
    AggLayout L = agg_layout(mod, t);
    auto join = [&](const std::vector<std::string>& parts) {
        std::string out;
        for (size_t i = 0; i < parts.size(); i++) {
            if (i) out += ",";
            out += agg_descriptor(mod, parts[i], depth + 1);
        }
        return out;
    };
    if (L.kind == "Vec" && L.args.size() == 1)
        return "V<" + agg_descriptor(mod, L.args[0], depth + 1) + ">";
    if (L.kind == "Map" && L.args.size() == 2)
        return "M<" + join(L.args) + ">";
    if (L.kind == "Set" && L.args.size() == 1)
        return "S<" + agg_descriptor(mod, L.args[0], depth + 1) + ">";
    if (L.kind == "Tuple") return "F<" + join(L.args) + ">";
    if (L.kind == "Forge") {
        std::vector<std::string> fs;
        for (auto& f : L.forge->fields) fs.push_back(param_type_name(f));
        return "F<" + join(fs) + ">";
    }
    if (L.kind == "Enum") {
        std::string out = "E<";
        for (size_t v = 0; v < L.enm->variants.size(); v++) {
            if (v) out += ";";
            std::vector<std::string> ps;
            for (auto& pl : L.enm->variants[v].payload)
                ps.push_back(param_type_name(pl));
            out += join(ps);
        }
        return out + ">";
    }
    return "p"; // opaque handle type: pointer copy
}
// Key-layout descriptor for a composite Map key / Set element:
// the aggregate descriptor with nested forge/enum words wrapped
// in B<..> (they are block pointers in the native layout), so
// the runtime hashes/compares str fields by content.
inline std::string key_descriptor_from_agg(const std::string& d, size_t& pos, bool top) {
    if (pos >= d.size()) return "i";
    char c = d[pos];
    if (c=='F' || c=='E') {
        pos += 2; // letter + '<'
        std::string inner;
        bool first = true;
        while (pos < d.size() && d[pos] != '>') {
            if (d[pos] == ';') { inner += ';'; pos++; first = true; continue; }
            if (!first) inner += ',';
            first = false;
            inner += key_descriptor_from_agg(d, pos, false);
            if (pos < d.size() && d[pos] == ',') pos++;
        }
        pos++; // '>'
        std::string out = std::string(1,c) + "<" + inner + ">";
        return top ? out : "B<" + out + ">";
    }
    if (c=='V' || c=='M' || c=='S') {
        pos += 2;
        std::string inner; bool first = true;
        while (pos < d.size() && d[pos] != '>') {
            if (!first) inner += ',';
            first = false;
            inner += key_descriptor_from_agg(d, pos, false);
            if (pos < d.size() && d[pos] == ',') pos++;
        }
        pos++;
        return std::string(1,c) + "<" + inner + ">";
    }
    pos++;
    return std::string(1,c);
}
inline std::string key_descriptor(const IRModule& mod, const std::string& raw) {
    std::string agg = agg_descriptor(mod, raw);
    size_t pos = 0;
    return key_descriptor_from_agg(agg, pos, true);
}
inline int agg_block_words(const IRModule& mod, const std::string& raw) {
    AggLayout L = agg_layout(mod, raw);
    if (L.kind == "Forge") return std::max<size_t>(1, L.forge->fields.size());
    if (L.kind == "Tuple") return std::max<size_t>(1, L.args.size());
    if (L.kind == "Enum") {
        size_t mx = 0;
        for (auto& v : L.enm->variants) mx = std::max(mx, v.payload.size());
        return (int)(1 + mx);
    }
    return 1;
}
// Field type of a forge/tuple aggregate, "" when unknown.
inline std::string agg_field_type(const IRModule& mod, const std::string& raw,
                           const std::string& field, int* index_out) {
    AggLayout L = agg_layout(mod, raw);
    if (L.kind == "Forge") {
        for (size_t i = 0; i < L.forge->fields.size(); i++)
            if (L.forge->fields[i].name == field) {
                if (index_out) *index_out = (int)i;
                return param_type_name(L.forge->fields[i]);
            }
    }
    if (L.kind == "Tuple") {
        char* end = nullptr;
        long idx = std::strtol(field.c_str(), &end, 10);
        if (end && *end == '\0' && idx >= 0 && idx < (long)L.args.size()) {
            if (index_out) *index_out = (int)idx;
            return L.args[idx];
        }
    }
    return "";
}


// ── FFI struct-by-value layout (extern "C" forge params/returns) ──
// Sema (XP2077) guarantees a forge crossing an extern boundary has
// only C-representable fields. The layout here is the C struct
// layout; the descriptor drives xprt_ffi_pack/unpack between the
// native word block and a C-layout buffer, and the flattened
// field list drives SysV/AAPCS64 classification in the emitters.
struct FfiField { int off; int size; bool is_float; bool f32 = false; };
struct FfiLayout {
    bool ok = false;
    int size = 0;
    int align = 1;
    std::string desc;
    std::vector<FfiField> fields; // flattened, absolute offsets
};
inline bool ffi_scalar(const std::string& t, int& size, bool& is_float,
                       char& code) {
    is_float = false;
    if (t == "i8" || t == "u8" || t == "byte" || t == "bool") {
        size = 1; code = 'a'; return true;
    }
    if (t == "i16" || t == "u16") { size = 2; code = 'b'; return true; }
    if (t == "i32" || t == "u32" || t == "char") {
        size = 4; code = 'c'; return true;
    }
    if (t == "f32") { size = 4; is_float = true; code = 'd'; return true; }
    if (t == "float" || t == "f64") {
        size = 8; is_float = true; code = 'f'; return true;
    }
    if (t == "int" || t == "i64" || t == "u64" || t == "isize" ||
        t == "usize" || (!t.empty() && t[0] == '*')) {
        size = 8; code = 'e'; return true;
    }
    return false;
}
inline bool ffi_layout_rec(const IRModule& mod, const std::string& raw,
                           int base_off, FfiLayout& out, int depth) {
    if (depth > 16) return false;
    AggLayout L = agg_layout(mod, raw);
    if (L.kind != "Forge" || L.forge->fields.empty()) return false;
    std::string desc = "F<";
    int off = 0, align = 1;
    bool first = true;
    for (auto& f : L.forge->fields) {
        std::string ft = param_type_name(f);
        int fsize; bool ffloat; char code;
        std::string fdesc;
        std::vector<FfiField> sub_fields;
        int sub_align = 1;
        if (ffi_scalar(ft, fsize, ffloat, code)) {
            fdesc = std::string(1, code);
            sub_align = fsize;
        } else {
            FfiLayout sub;
            if (!ffi_layout_rec(mod, ft, 0, sub, depth + 1)) return false;
            fsize = sub.size; sub_align = sub.align; fdesc = sub.desc;
            sub_fields = sub.fields;
        }
        if (sub_align > align) align = sub_align;
        off = (off + sub_align - 1) / sub_align * sub_align;
        if (sub_fields.empty()) {
            out.fields.push_back({base_off + off, fsize, ffloat, ft == "f32"});
        } else {
            for (auto& sf : sub_fields)
                out.fields.push_back({base_off + off + sf.off, sf.size,
                                      sf.is_float, sf.f32});
        }
        if (!first) desc += ",";
        first = false;
        desc += fdesc;
        off += fsize;
    }
    desc += ">";
    out.align = align;
    out.size = (off + align - 1) / align * align;
    out.desc = desc;
    out.ok = true;
    return true;
}
inline FfiLayout ffi_layout(const IRModule& mod, const std::string& raw) {
    FfiLayout out;
    ffi_layout_rec(mod, raw, 0, out, 0);
    return out;
}

// ── Linear-scan register allocation (Poletto & Sarkar, TOPLAS
// 1999) ────────────────────────────────────────────────────────
// Int-like values are cached write-through in callee-saved
// registers: every store_dest also writes the register, every
// load_operand reads it, and the frame slot stays coherent for
// any direct reader (ref staging, capsule nulling, ownership
// release). Spilling therefore means simply not caching — no
// spill code, no correctness surface beyond the candidate
// exclusions at the call sites. Liveness is a block-level
// must-analysis; intervals are [first,last] over the linearised
// layout (holes ignored, conservative). The spill heuristic
// drops the lowest use-density interval, never the loop
// accumulator a latest-end rule would evict.
inline std::unordered_map<std::string, int> linear_scan_allocate(
        const IRFunction& fn,
        const std::unordered_set<std::string>& candidates,
        int max_regs) {
    std::unordered_map<std::string, int> result;
    if (candidates.empty() || max_regs <= 0 || fn.blocks.empty())
        return result;
    int nb = (int)fn.blocks.size();
    std::unordered_map<std::string, int> blk_idx;
    for (int i = 0; i < nb; i++) blk_idx[fn.blocks[i].label] = i;
    std::vector<int> blk_start(nb), blk_end(nb);
    int pos = 0;
    for (int i = 0; i < nb; i++) {
        blk_start[i] = pos;
        pos += (int)fn.blocks[i].instrs.size() + 1;
        blk_end[i] = pos - 1;
    }
    auto defs_of = [](const IRInstr& ins,
                      std::vector<std::string>& out) {
        if (!ins.dest.empty() && is_reg(ins.dest))
            out.push_back(reg_name(ins.dest));
        if (ins.op == IROpcode::Store && ins.operands.size() == 2 &&
            is_reg(ins.operands[1]))
            out.push_back(reg_name(ins.operands[1]));
        if (ins.op == IROpcode::EnumMatch &&
            ins.operands.size() >= 2 && !ins.operands[1].empty())
            out.push_back(reg_name(ins.operands[1]));
    };
    auto uses_of = [](const IRInstr& ins,
                      std::vector<std::string>& out) {
        for (size_t i = 0; i < ins.operands.size(); i++) {
            if (ins.op == IROpcode::Store && i == 1) {
                // Plain store dst is a pure def; compound reads.
                if (ins.extra.size() >= 2 &&
                    ins.extra.compare(ins.extra.size() - 2, 2,
                                      "=") == 0 &&
                    ins.extra != "=")
                    if (is_reg(ins.operands[i]))
                        out.push_back(reg_name(ins.operands[i]));
                continue;
            }
            if (ins.op == IROpcode::EnumMatch && i == 1) continue;
            if (is_reg(ins.operands[i]))
                out.push_back(reg_name(ins.operands[i]));
        }
    };
    // Block upward-exposed uses and defs; successor edges.
    std::vector<std::unordered_set<std::string>> buse(nb), bdef(nb);
    std::vector<std::vector<int>> succ(nb);
    std::unordered_map<std::string, int> use_count;
    std::unordered_map<std::string, int> first_pos, last_pos;
    auto touch = [&](const std::string& n, int at) {
        auto it = first_pos.find(n);
        if (it == first_pos.end() || at < it->second)
            first_pos[n] = at;
        if (at > last_pos[n]) last_pos[n] = at;
    };
    for (auto& prm : fn.params) touch(prm.name, 0);
    for (int i = 0; i < nb; i++) {
        std::unordered_set<std::string> defined;
        if (i == 0)
            for (auto& prm : fn.params) defined.insert(prm.name);
        for (size_t j = 0; j < fn.blocks[i].instrs.size(); j++) {
            const auto& ins = fn.blocks[i].instrs[j];
            int at = blk_start[i] + (int)j;
            std::vector<std::string> us, ds;
            uses_of(ins, us);
            defs_of(ins, ds);
            for (auto& u : us) {
                use_count[u]++;
                touch(u, at);
                if (!defined.count(u)) buse[i].insert(u);
            }
            for (auto& d : ds) {
                touch(d, at);
                defined.insert(d);
                bdef[i].insert(d);
            }
            if (ins.op == IROpcode::Br && !ins.operands.empty()) {
                auto it = blk_idx.find(ins.operands[0]);
                if (it != blk_idx.end()) succ[i].push_back(it->second);
            } else if (ins.op == IROpcode::BrCond &&
                       ins.operands.size() >= 3) {
                for (int k = 1; k <= 2; k++) {
                    auto it = blk_idx.find(ins.operands[k]);
                    if (it != blk_idx.end())
                        succ[i].push_back(it->second);
                }
            }
        }
        bool has_term = false;
        for (auto& ins : fn.blocks[i].instrs)
            if (ins.op == IROpcode::Br ||
                ins.op == IROpcode::BrCond ||
                ins.op == IROpcode::Ret)
                has_term = true;
        if (!has_term && i + 1 < nb) succ[i].push_back(i + 1);
    }
    std::vector<std::unordered_set<std::string>> live_in(nb),
        live_out(nb);
    for (int iter = 0; iter < 100; iter++) {
        bool changed = false;
        for (int i = nb - 1; i >= 0; i--) {
            std::unordered_set<std::string> out;
            for (int s2 : succ[i])
                out.insert(live_in[s2].begin(), live_in[s2].end());
            std::unordered_set<std::string> in = buse[i];
            for (auto& n : out)
                if (!bdef[i].count(n)) in.insert(n);
            if (in != live_in[i] || out != live_out[i]) {
                live_in[i] = in;
                live_out[i] = out;
                changed = true;
            }
        }
        if (!changed) break;
    }
    struct Interval {
        std::string name;
        int start, end, uses;
        double density() const {
            return (double)uses / (double)(end - start + 1);
        }
    };
    std::vector<Interval> ivs;
    for (auto& n : candidates) {
        // Profitability: caching a single-use temporary only
        // adds a write-through move and a dependency chain
        // (measured: loop_sum 198ms slot-only vs 272ms caching
        // every temp). Only values read at least twice can win.
        if (use_count[n] < 2) continue;
        int st = first_pos.count(n) ? first_pos[n] : 0;
        int en = last_pos.count(n) ? last_pos[n] : st;
        for (int i = 0; i < nb; i++) {
            if (live_in[i].count(n))
                st = std::min(st, blk_start[i]);
            if (live_out[i].count(n))
                en = std::max(en, blk_end[i]);
        }
        ivs.push_back({n, st, en, use_count[n]});
    }
    std::sort(ivs.begin(), ivs.end(),
              [](const Interval& a, const Interval& b) {
                  return a.start != b.start ? a.start < b.start
                                            : a.end < b.end;
              });
    std::vector<int> free_regs;
    for (int r = max_regs - 1; r >= 0; r--) free_regs.push_back(r);
    struct Active { Interval iv; int reg; };
    std::vector<Active> active;
    for (auto& iv : ivs) {
        // Expire intervals that ended before this one starts.
        for (size_t i = 0; i < active.size();) {
            if (active[i].iv.end < iv.start) {
                free_regs.push_back(active[i].reg);
                active.erase(active.begin() + (long)i);
            } else i++;
        }
        if (!free_regs.empty()) {
            int r = free_regs.back();
            free_regs.pop_back();
            active.push_back({iv, r});
            result[iv.name] = r;
            continue;
        }
        // Spill the lowest-density interval among active+current.
        size_t worst = active.size();
        double worst_d = iv.density();
        for (size_t i = 0; i < active.size(); i++)
            if (active[i].iv.density() < worst_d) {
                worst_d = active[i].iv.density();
                worst = i;
            }
        if (worst == active.size()) continue; // spill current
        int r = active[worst].reg;
        result.erase(active[worst].iv.name);
        active.erase(active.begin() + (long)worst);
        active.push_back({iv, r});
        result[iv.name] = r;
    }
    return result;
}

// Candidate exclusions shared by both emitters (see the
// linear-scan note above): anything whose slot can be written
// behind the cache's back stays slot-only.
inline std::unordered_set<std::string> regalloc_candidates(
        Codegen& cg, const IRFunction& fn,
        const std::unordered_map<std::string, VType>& reg_type,
        const std::unordered_map<std::string, int32_t>& slot,
        const std::unordered_set<std::string>& field_refs,
        const std::unordered_map<std::string,
            std::pair<int32_t, VType>>& captures_,
        const std::unordered_set<std::string>& ref_params_,
        const std::string& env_param_) {
    std::unordered_set<std::string> excluded;
    for (auto& n : field_refs) excluded.insert(n);
    for (auto& [n, _] : captures_) excluded.insert(n);
    for (auto& n : ref_params_) excluded.insert(n);
    if (!env_param_.empty()) excluded.insert(env_param_);
    // Read-before-def slots are defined as 0 by prologue
    // zeroing; a shared register would leak the previous
    // owner's value, so they stay slot-only.
    for (auto& n : slots_needing_zero(fn, {}))
        excluded.insert(n);
    int capsule_depth = 0;
    for (auto& blk : fn.blocks)
        for (auto& ins : blk.instrs) {
            if (ins.op == IROpcode::CapsuleEnter)
                capsule_depth++;
            else if (ins.op == IROpcode::CapsuleExit) {
                if (capsule_depth > 0) capsule_depth--;
            } else if (capsule_depth > 0 &&
                       ins.op == IROpcode::Alloca &&
                       !ins.dest.empty()) {
                // Capsule exit zeroes the slot directly.
                excluded.insert(reg_name(ins.dest));
            }
            if ((ins.op == IROpcode::AddrOf ||
                 ins.op == IROpcode::GEP ||
                 ins.op == IROpcode::GEPAddr) &&
                !ins.dest.empty()) {
                excluded.insert(reg_name(ins.dest));
                if (!ins.operands.empty() &&
                    is_reg(ins.operands[0]))
                    excluded.insert(reg_name(ins.operands[0]));
            }
            // A ref/mut_ref argument aliases the slot: the
            // callee may write through it, staling the cache.
            if ((ins.op == IROpcode::Call ||
                 ins.op == IROpcode::TailCall)) {
                auto it = cg.fns.find(ins.extra);
                if (it != cg.fns.end())
                    for (size_t i = 0;
                         i < it->second.param_ref.size() &&
                         i < ins.operands.size(); i++)
                        if (it->second.param_ref[i] &&
                            is_reg(ins.operands[i]))
                            excluded.insert(
                                reg_name(ins.operands[i]));
            }
            if (ins.op == IROpcode::CallClosure) {
                std::vector<std::string> ps;
                std::string r;
                if (xphage::fntype::split_fn_type(ins.extra,
                                                  ps, r))
                    for (size_t i = 0; i < ps.size() &&
                         i + 1 < ins.operands.size(); i++)
                        if ((ps[i].compare(0, 4, "ref ") == 0 ||
                             ps[i].compare(0, 8,
                                           "mut_ref ") == 0) &&
                            is_reg(ins.operands[i + 1]))
                            excluded.insert(
                                reg_name(ins.operands[i + 1]));
            }
        }
    std::unordered_set<std::string> candidates;
    for (auto& [n, t] : reg_type) {
        if (!t.is_int_like()) continue;
        if (!slot.count(n) || excluded.count(n)) continue;
        if (cg.globals.count(n)) {
            // A param/local shadowing a global has a slot;
            // a pure global has none (slot check above).
            bool is_param = false;
            for (auto& prm : fn.params)
                if (prm.name == n) is_param = true;
            if (!is_param) continue;
        }
        candidates.insert(n);
    }
    return candidates;
}

struct FnGen {
    Codegen& cg;
    const IRFunction& fn;
    const FnSig& sig;
    std::unordered_map<std::string, VType> reg_type;   // name -> type
    std::unordered_map<std::string, int32_t> slot;     // name -> rbp disp (locals/params)
    // GEP result registers: the slot holds the ADDRESS of the
    // field word inside the aggregate block, so reads dereference
    // and stores write through (self.n += 1, o.inner.n = 8).
    std::unordered_set<std::string> field_refs;
    // ref/mut_ref parameters: slot holds the caller's address.
    std::unordered_set<std::string> ref_params_;
    // Closure captures: name -> (env offset, type). A lifted body's
    // first parameter is the environment pointer; capture reads/writes
    // go through it (shared-box semantics), never a local slot.
    std::unordered_map<std::string, std::pair<int32_t, VType>> captures_;
    // Aggregate slots this frame uniquely owns (see
    // classify_agg_slots): freed on overwrite and before return.
    std::unordered_set<std::string> agg_owned_slots;
    // Snapshot slots (keys/values/to_vec result): the Vec handle
    // is uniquely owned but its elements alias the container's,
    // so only the handle is freed (xprt_vec_free), never the
    // elements.
    std::unordered_set<std::string> agg_handle_slots;
    // Move elision (Lysogen Phase 5): aggregate temps whose
    // definition is a fresh uniquely-owned value (call result,
    // spawn, alloca shape, pop/remove_at transfer) and whose
    // ONLY use is one consuming store/return/push/payload in
    // the same block after the definition. The consumer moves
    // the word instead of cloning it and zeroes the temp slot,
    // so ownership transfers exactly once — the clone and the
    // temp's frame-exit free both disappear. Proof obligation:
    // single use + same block + definition first; anything
    // else keeps the clone.
    std::unordered_set<std::string> move_eligible_;
    std::unordered_map<std::string, std::pair<int,int>> move_def_at_;
    int cur_block_ = -1;
    int cur_instr_ = -1;
    bool move_eligible(const std::string& operand);
    void consume_move(const std::string& operand);
    // Capsule arena (Lysogen Phase 2): slots alloca'd inside each
    // enclosing capsule. At capsule exit they are nulled (the
    // arena bulk-releases their values, so the frame-exit
    // deterministic free must see null), except closure slots,
    // which are released first so the env destructor runs while
    // the arena is still live.
    std::vector<std::unordered_set<std::string>> capsule_slots_;
    // Closure slots whose env was produced inside the
    // capsule (makeclosure / call result): only those are
    // released at capsule exit. A GEP/load of an existing
    // closure field or variable is a borrowed copy; the
    // owner outside the capsule still holds it, and
    // releasing it here double-freed the env.
    std::vector<std::unordered_set<std::string>>
        capsule_closure_owned_;
    std::string env_param_;
    int32_t frame_size = 0;
    std::string err;
    // Linear-scan allocation: name -> callee-saved hw register
    // (rbx, r12-r15; never used as scratch in this emitter).
    std::unordered_map<std::string, int> alloc_regs_;
    std::vector<int> alloc_save_regs_; // hw regs to save/restore
    FnGen(Codegen& c, const IRFunction& f, const FnSig& s);
    void compute_regalloc();
    Emitter& e();
    bool fail(const std::string& m);
    bool unsup(const std::string& what);
    VType operand_type(const std::string& o);
    void note_type(const std::string& dest, VType t);
    // Fixed-point type inference for registers in this function.
    void infer_types();
    void infer_instr(const IRInstr& ins);
    VType call_ret_type(const IRInstr& ins);
    bool allocate_slots();
    int32_t arg_temp(int i) const;
    // ── value loading / storing ──
    // Load operand into rax (int-like/str/bool/char) or xmm0 (float),
    // converting to `want` when known. Returns false on hard error.
    bool load_operand(const std::string& o, VType want);
    // Convert value in rax/xmm0 from `have` to `want` (result in
    // rax for int-like/str, xmm0 for float).
    bool convert(VType have, VType want);
    int label_counter = 0;
    std::string unique_label(const std::string& hint);
    // xmm0 -> rax saturated to want (int/bool/char)
    bool float_to_int(VType want);
    // Deterministic ownership (Stage 5): every str/closure slot
    // store copies the new value in (str: an independent clone,
    // matching std::string value semantics on the C++ backends —
    // a shared refcounted buffer would make in-place string
    // append observable through aliases; closure: retain) and
    // releases the overwritten one; every such local slot is
    // released before return.
    // arg_temp(31) is reserved as the ownership staging slot.
    static bool owned_kind(Kind k);
    void call_retain_release(Kind k, bool retain);
    // Copy a str/closure word in rax into a fresh owned word:
    // str clones (result in rax), closure retains (same pointer).
    void copy_in_rax(Kind k);
    // panic(msg) + ud2, the shared runtime panic shape.
    void emit_panic_msg(const std::string& msg);
    void release_rax(Kind k);
    // String-literal temporaries: load_operand materialises an
    // inline literal operand as a fresh XpStr. Every consumer
    // clones or borrows it (store/call-arg/container copy-in,
    // beam/compare/lookup borrow, return clones), so the
    // original is released at the end of the instruction that
    // materialised it instead of leaking per evaluation.
    std::vector<int> lit_temps_;
    int lit_depth_ = 0;
    void release_lit_temps();
    // Free the aggregate pointer in rax per its descriptor
    // (xprt_agg_free, the inverse of the clone that produced
    // every owned aggregate). Clobbers rax/rdi/rsi only, so the
    // staged return value in arg_temp(31) survives it.
    void free_handle_rax();
    void free_agg_rax(const std::string& type_name);
    // Which aggregate slots does this frame uniquely own?
    // Value-copy semantics clone at every binding store,
    // parameter (except self), return, container insertion,
    // field store, closure capture and probe extraction, so a
    // slot owns its aggregate iff EVERY definition of it is one
    // of those fresh/cloned shapes:
    //   owning:     spawn/alloca fresh block, plain Store
    //               (clones), user-pulse/closure call result
    //               (callee cloned its return), probe payload
    //               (cloned), non-self aggregate parameter
    //               (cloned in the prologue)
    //   not owning: field reference (GEP), AddrOf receiver,
    //               Load, $coll get/pop/first/last/set result
    //               (aliases the element/stored value),
    //               $coll keys/values/to_vec (fresh container,
    //               aliasing elements), extern call result
    //               (unknown ownership), self (aliases the
    //               caller's aggregate), captures (env-owned;
    //               aggregate captures still leak with the env)
    // A slot with any non-owning definition is never freed
    // here: leaking is recoverable, a double free is not.
    // Field/global/capture overwrites and container
    // clear/remove/set-overwrite free the displaced value in
    // store_dest / the xprt *_free container operations: every
    // escape from those slots copies or retains, so the slot
    // uniquely owns the displaced word.
    void classify_agg_slots();
    void release_all_owned_slots();
    // Deep-copy the aggregate pointer in rax per its type
    // descriptor (value semantics); result in rax.
    bool clone_agg_rax(const std::string& type_name);
    // Copy a value word in rax for storage into an aggregate
    // slot/element/payload: agg deep-clone, str clone,
    // closure retain.
    bool copy_word_rax(VType t);
    // A copy whose target lives outside the active capsule
    // (outer container element, outer slot/field store)
    // must allocate on the heap: an arena copy dangles at
    // capsule exit. heap_push/pop preserve rax.
    bool slot_outside_capsule(const std::string& name);
    void heap_push_rax();
    void heap_pop_rax();
    // Store rax/xmm0 (already converted to t) into dest register/global.
    // plain=true stores the word as-is (no copy-in, no release of
    // the displaced value): the string-append fast path, where the
    // slot keeps owning the same (grown) buffer.
    bool store_dest(const std::string& dest, VType t, bool plain = false,
                    bool fresh = false);
    // Call helper: stage args (already converted values described by
    // (operand, want-type) pairs) into arg temps, then load SysV
    // registers/stack and call. Result left in rax/xmm0 per ret type.
    bool emit_call(const std::string& sym,
                   const std::vector<std::pair<std::string, VType>>& args,
                   bool variadic_al);
    bool emit_call_staged(const std::string& sym, const std::vector<VType>& arg_types,
                          bool variadic_al, int indirect_temp = -1,
                          const std::vector<bool>& force_stack = {});
    // Call an xprt/libc helper with values already in rax/xmm0 form:
    // stage current rax (or xmm0) as arg0 temp, etc. Simpler: callers
    // use emit_call with operands. This variant takes pre-staged types.
    bool call_runtime(const std::string& sym, const std::vector<VType>& arg_types);
    void stage_rax(int i);
    void stage_xmm0(int i);
    bool emit();
    // Compare + conditional branch fused (integer operands only;
    // returns false when not applicable and the caller emits the
    // pair normally). Nothing is emitted on the false path.
    bool emit_compare_branch(const IRInstr& ins, const IRInstr& br,
                             const std::string& sym);
    void emit_epilogue();
    bool emit_instr(const IRInstr& ins);
    bool emit_instr_inner(const IRInstr& ins);
    // emit/absorb: synchronous dispatch through the xprt event
    // bus, matching the transpiler EventBus (handlers run in
    // registration order, before emit returns). The handler
    // function takes no arguments; xprt calls it as
    // handler(event, data), and the extra argument registers
    // are ignored by a zero-parameter callee on SysV/AAPCS64.
    bool emit_event(const IRInstr& ins);
    // Tuple / enum-variant construction: zeroed word block,
    // payload words copied in (agg/str cloned, closure retained).
    bool emit_spawn(const IRInstr& ins);
    // Field access. GEP dest is a field reference (slot holds
    // &field word); GEPAddr dest holds the field value itself
    // (aggregate method receiver / $collptr receiver).
    bool emit_gep(const IRInstr& ins);
    // probe/diverge on an enum: compare tag, extract payload
    // binding (copied: agg/str cloned, closure retained).
    bool emit_enum_match(const IRInstr& ins);
    // Closure value: a refcounted box {fn ptr, env ptr} plus a
    // refcounted env block holding the captures (both allocated
    // via xprt_env_alloc). Copies share the box (shared-box
    // capture semantics); captures are snapshot at creation and
    // retained into the env.
    bool emit_make_closure(const IRInstr& ins);
    bool emit_call_closure(const IRInstr& ins);
    bool emit_ret(const IRInstr& ins);
    bool emit_beam(const IRInstr& ins);
    // dst += src in place; a literal src appends from rodata
    // (xprt_str_append_cstr) with no temporary XpStr allocation.
    bool emit_str_append_store(const std::string& src,
                               const std::string& dst);
    bool emit_store(const IRInstr& ins);
    bool emit_arith(const IRInstr& ins);
    bool emit_compare(const IRInstr& ins);
    // Vec/Map/Set method ($coll:/$collptr:) via xprt containers.
    // Elements/values are copied in (agg clone, str/closure
    // retain); a null receiver (uninitialised aggregate field,
    // which other backends default-construct) is created empty
    // and written back to the receiver slot/field.
    bool emit_coll(const IRInstr& ins);
    // Stage the address of a ref/mut_ref argument into arg
    // temp `i` (the callee dereferences it). Addressable
    // operands (slot, field reference, global, capture, ref
    // parameter) pass their real address so mutation reaches
    // the caller; a temporary value is materialised in arg
    // temp 32+i and its address passed.
    bool stage_ref_arg(const std::string& o, VType pt, int i);
    // v[i] += rhs / v[i] = v[i] + rhs (ir_lower $str_append_at):
    // append in place on the element word. The receiver is a
    // Vec<str> value or a field reference to one (the _ptr form);
    // both load/store through the same paths as emit_coll.
    bool emit_str_append_at(const IRInstr& ins);
    // Extern call with a forge parameter and/or return
    // (struct-by-value FFI, SysV AMD64 classification): marshal
    // each forge into a C-layout buffer (xprt_ffi_pack), pass its
    // eightbytes in integer/SSE registers when they fit (the
    // whole struct goes on the stack when MEMORY class or when
    // registers run out, per SysV), sret pointer first for a
    // MEMORY return, then unpack the returned eightbytes into a
    // fresh forge block. Buffer pointers live in arg temps
    // 48.. (params), 60 (return buffer), 61 (return block).
    bool emit_extern_struct_call(const IRInstr& ins, const FnSig& csig,
                                 const IRFunction& cfn,
                                 const std::string& sym);
    bool emit_call_instr(const IRInstr& ins);
};
struct FnGenArm {
    Codegen& cg;
    const IRFunction& fn;
    const FnSig& sig;
    std::unordered_map<std::string, VType> reg_type;
    std::unordered_map<std::string, int32_t> slot; // name -> x29 offset (negative)
    std::unordered_set<std::string> field_refs;
    std::unordered_set<std::string> ref_params_;
    std::unordered_map<std::string, std::pair<int32_t, VType>> captures_;
    std::unordered_set<std::string> agg_owned_slots;
    // Snapshot slots (keys/values/to_vec result): the Vec handle
    // is uniquely owned but its elements alias the container's,
    // so only the handle is freed (xprt_vec_free), never the
    // elements.
    std::unordered_set<std::string> agg_handle_slots;
    // Move elision (Lysogen Phase 5, identical proof to
    // x86_64 FnGen): fresh single-use aggregate temps move
    // into their one consumer instead of cloning; the temp
    // slot is zeroed (xzr) so ownership transfers once.
    std::unordered_set<std::string> move_eligible_;
    std::unordered_map<std::string, std::pair<int,int>> move_def_at_;
    int cur_block_ = -1;
    int cur_instr_ = -1;
    bool move_eligible(const std::string& operand);
    // Capsule arena (Lysogen Phase 2): slots alloca'd inside each
    // enclosing capsule. At capsule exit they are nulled (the
    // arena bulk-releases their values, so the frame-exit
    // deterministic free must see null), except closure slots,
    // which are released first so the env destructor runs while
    // the arena is still live.
    std::vector<std::unordered_set<std::string>> capsule_slots_;
    // Closure slots whose env was produced inside the
    // capsule (makeclosure / call result): only those are
    // released at capsule exit. A GEP/load of an existing
    // closure field or variable is a borrowed copy; the
    // owner outside the capsule still holds it, and
    // releasing it here double-freed the env.
    std::vector<std::unordered_set<std::string>>
        capsule_closure_owned_;
    std::string env_param_;
    int32_t frame_size = 0;
    int label_counter = 0;
    std::string err;
    // Linear-scan allocation: name -> callee-saved hw register
    // (x19-x26; never used as scratch in this emitter).
    std::unordered_map<std::string, int> alloc_regs_;
    std::vector<int> alloc_save_regs_;
    FnGenArm(Codegen& c, const IRFunction& f, const FnSig& s);
    void compute_regalloc();
    Emitter& e();
    bool fail(const std::string& m);
    bool unsup(const std::string& what);
    std::string unique_label(const std::string& hint);
    // ── instruction helpers (x0 = accumulator, x1 = tmp,
    //    x9 = tmp2, x16/x17 = scratch, d0 = float accumulator)
    void w(uint32_t v);
    void mov_r(int d, int s);
    void mov_imm64(int d, uint64_t v);
    void add_imm(int d, int n, int32_t imm);
    void alu_r(uint32_t base, int d, int n, int m);
    void cmp_r(int n, int m);
    void cmp_imm0(int n);
    void cset(int d, int cond);
    void extend_x0(int width, bool uns);
    void slot_addr_x16(int32_t off);
    void load_slot(int d, int32_t off);
    void store_slot(int32_t off, int s);
    void consume_move_body(const std::string& operand);
    void load_slot_d(int d, int32_t off);
    void store_slot_d(int32_t off, int s);
    // ldr/str xD, [xBase, #off]
    void load_ptr_off(int d, int base, int32_t off);
    void store_ptr_off(int base, int32_t off, int s);
    int32_t arg_temp(int i) const;
    void stage_x0(int i);
    void stage_d0(int i);
    void jmp_label(const std::string& l);
    void jcc_label(int cond, const std::string& l);
    void call_sym(const std::string& sym);
    void lea_sym(int d, const std::string& sym);
    void load_sym(int d, const std::string& sym);
    void store_sym(const std::string& sym, int s);
    void panic_msg(const std::string& msg);
    VType operand_type(const std::string& o);
    void note_type(const std::string& dest, VType t);
    void infer_types();
    void infer_instr(const IRInstr& ins);
    VType call_ret_type(const IRInstr& ins);
    void allocate_slots();
    // Convert x0/d0 from have to want (mirrors x86_64 convert).
    bool convert(VType have, VType want);
    bool load_operand(const std::string& o, VType want);
    static bool owned_kind(Kind k);
    // Copy a str/closure word in x0 into a fresh owned word:
    // str clones (result in x0), closure retains (same pointer).
    // Identical ownership model to x86_64 (see FnGen::copy_in_rax).
    void copy_in_x0(Kind k);
    // ldr/str xD, [xBase, xIdx, lsl #3]
    void load_indexed(int d, int base, int idx);
    void store_indexed(int base, int idx, int src);
    void release_x0(Kind k);
    // String-literal temporaries (see x86_64 FnGen): released at
    // the end of the instruction that materialised them.
    std::vector<int> lit_temps_;
    int lit_depth_ = 0;
    void release_lit_temps();
    void free_handle_x0();
    void free_agg_x0(const std::string& type_name);
    bool clone_agg_x0(const std::string& type_name);
    bool copy_word_x0(VType t);
    bool slot_outside_capsule(const std::string& name);
    void heap_push_x0();
    void heap_pop_x0();
    // Which aggregate slots this frame uniquely owns: identical
    // classification to x86_64 (see FnGen::classify_agg_slots).
    void classify_agg_slots();
    void release_all_owned_slots();
    // Store x0/d0 (converted to t) into dest register/global.
    // plain=true: word as-is, no copy-in/release (append path).
    bool store_dest(const std::string& dest, VType t, bool plain = false,
                    bool fresh = false);
    // Call with args staged in arg temps 0..n-1 (types given);
    // indirect_temp >= 0 calls through the fn pointer staged there.
    bool call_staged(const std::string& sym, const std::vector<VType>& arg_types,
                     int indirect_temp = -1,
                     const std::vector<bool>& force_stack = {});
    bool emit_call(const std::string& sym,
                   const std::vector<std::pair<std::string, VType>>& args);
    bool stage_ref_arg(const std::string& o, VType pt, int i);
    bool emit();
    // Compare + conditional branch fused (integer operands only;
    // identical contract to x86_64).
    bool emit_compare_branch(const IRInstr& ins, const IRInstr& br,
                             const std::string& sym);
    void epilogue();
    bool emit_instr(const IRInstr& ins);
    bool emit_instr_inner(const IRInstr& ins);
// emit/absorb: see the x86_64 emitter — synchronous xprt
    // event-bus dispatch, registration order.
    bool emit_event(const IRInstr& ins);
    bool emit_spawn(const IRInstr& ins);
    bool emit_gep(const IRInstr& ins);
    bool emit_enum_match(const IRInstr& ins);
    bool emit_make_closure(const IRInstr& ins);
    bool emit_call_closure(const IRInstr& ins);
    bool emit_ret(const IRInstr& ins);
    bool emit_beam(const IRInstr& ins);
    // dst += src in place (identical to x86_64).
    bool emit_str_append_store(const std::string& src,
                               const std::string& dst);
    bool emit_store(const IRInstr& ins);
    bool emit_arith(const IRInstr& ins);
    bool emit_compare(const IRInstr& ins);
    bool emit_coll(const IRInstr& ins);
    // v[i] += rhs / v[i] = v[i] + rhs (identical to x86_64).
    bool emit_str_append_at(const IRInstr& ins);
    // Extern call with a forge parameter and/or return
    // (struct-by-value FFI, AAPCS64): HFA in s/d registers,
    // <=16-byte composites in x registers (whole struct on the
    // stack when registers run out), >16 bytes by pointer to a
    // copy, >16-byte return through x8 (sret). Marshal through
    // C-layout buffers like the x86_64 path; buffer pointers in
    // arg temps 48.. (params), 60 (return buffer), 61 (block).
    bool emit_extern_struct_call(const IRInstr& ins, const FnSig& csig,
                                 const IRFunction& cfn,
                                 const std::string& sym);
    bool emit_call_instr(const IRInstr& ins);
};
} // namespace detail
} // namespace xphage::codegen_lysogen
