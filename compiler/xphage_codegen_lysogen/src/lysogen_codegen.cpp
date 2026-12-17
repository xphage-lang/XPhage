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
#include "../include/codegen_lysogen.hpp"
#include "../../xphage_lysogen/include/lysogen.hpp"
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

namespace {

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
VType vt_int(int w = 64, bool u = false) { VType t; t.kind = Kind::Int; t.width = w; t.uns = u; return t; }
VType vt_float(bool f32 = false) { VType t; t.kind = Kind::Float; t.f32 = f32; return t; }
VType vt_simple(Kind k) { VType t; t.kind = k; return t; }
VType vt_unsupported(const std::string& n) { VType t; t.kind = Kind::Unsupported; t.name = n; return t; }
VType vt_closure(const std::string& fn_type) { VType t; t.kind = Kind::Closure; t.name = fn_type; return t; }
VType vt_agg(const std::string& n) { VType t; t.kind = Kind::Agg; t.name = n; return t; }
bool scalar_kind(Kind k) {
    // Agg is one machine word too (pointer to the heap block /
    // XpVec / XpHMap / XpHSet), so it crosses registers, closure
    // environments and call boundaries exactly like Ptr.
    return k == Kind::Int || k == Kind::Float || k == Kind::Bool ||
           k == Kind::Str || k == Kind::Char || k == Kind::Closure ||
           k == Kind::Ptr || k == Kind::Agg;
}

std::string strip_ownership(std::string t) {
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
VType type_from_name(const std::string& raw) {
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

VType type_from_ir(IRType t, const std::string& type_name) {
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

std::string type_desc(const VType& t) {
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

bool decode_c_string(const std::string& body, std::string& out) {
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
bool parse_string_literal(const std::string& v, std::string& decoded) {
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

bool looks_string_literal(const std::string& v) {
    if (v.size() >= 2 && v.front() == '"' && v.back() == '"') return true;
    return v.compare(0, 12, "std::string(") == 0;
}

Literal parse_literal(const std::string& v) {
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

bool is_reg(const std::string& v) { return !v.empty() && v[0] == '%'; }
std::string reg_name(const std::string& v) { return is_reg(v) ? v.substr(1) : v; }

bool is_terminator(IROpcode op) {
    return op == IROpcode::Br || op == IROpcode::BrCond ||
           op == IROpcode::Ret || op == IROpcode::Unreachable;
}
bool known_opcode(IROpcode op) {
    return (int)op >= (int)IROpcode::Add && (int)op <= (int)IROpcode::Nop;
}

} // namespace

// ── Canonicalization ──────────────────────────────────────────
IRModule canonicalize_ir(IRModule mod) {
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
IRModule optimize_ir(IRModule mod) {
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
DivMagic div_magic_for(int64_t d) {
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
std::unordered_set<std::string> slots_needing_zero(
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
std::vector<std::string> verify_ir(const IRModule& mod) {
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

namespace {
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
bool write_elf(const std::string& path, Emitter& e, std::string& err,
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
bool write_xcu_obj(const std::string& path, Emitter& e, std::string& err,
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

std::string mangle(const std::string& name) {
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
char param_ref_kind(const IRParam& p) {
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
AggLayout agg_layout(const IRModule& mod, const std::string& raw) {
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
std::string param_type_name(const IRParam& p) {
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
std::string agg_descriptor(const IRModule& mod, const std::string& raw,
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
std::string key_descriptor_from_agg(const std::string& d, size_t& pos, bool top) {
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
std::string key_descriptor(const IRModule& mod, const std::string& raw) {
    std::string agg = agg_descriptor(mod, raw);
    size_t pos = 0;
    return key_descriptor_from_agg(agg, pos, true);
}
int agg_block_words(const IRModule& mod, const std::string& raw) {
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
std::string agg_field_type(const IRModule& mod, const std::string& raw,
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
std::unordered_map<std::string, int> linear_scan_allocate(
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
std::unordered_set<std::string> regalloc_candidates(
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
    bool move_eligible(const std::string& operand) {
        if (!is_reg(operand)) return false;
        std::string n = reg_name(operand);
        auto it = move_def_at_.find(n);
        return move_eligible_.count(n) && it != move_def_at_.end() &&
               it->second.first == cur_block_ &&
               it->second.second < cur_instr_;
    }
    void consume_move(const std::string& operand) {
        std::string n = reg_name(operand);
        if (slot.count(n)) {
            e().mov_imm32(0, 0);
            e().store_slot(slot[n], 0);
        }
    }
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

    FnGen(Codegen& c, const IRFunction& f, const FnSig& s) : cg(c), fn(f), sig(s) {}

    void compute_regalloc() {
        if (std::getenv("XPHAGE_NO_REGALLOC")) return;
        static const int kHwRegs[] = {3, 12, 13, 14, 15};
        auto candidates = regalloc_candidates(
            cg, fn, reg_type, slot, field_refs, captures_,
            ref_params_, env_param_);
        auto alloc = linear_scan_allocate(fn, candidates, 5);
        std::set<int> used;
        for (auto& [n, r] : alloc) {
            alloc_regs_[n] = kHwRegs[r];
            used.insert(kHwRegs[r]);
        }
        alloc_save_regs_.assign(used.begin(), used.end());
        // Save area below the 80 arg temps.
        if (!alloc_save_regs_.empty())
            frame_size += (int32_t)(
                (alloc_save_regs_.size() * 8 + 15) / 16 * 16);
    }
    Emitter& e() { return cg.e; }
    bool fail(const std::string& m) { if (err.empty()) err = m; return false; }
    bool unsup(const std::string& what) { return fail(cg.unsupported(fn.name, what)); }

    VType operand_type(const std::string& o) {
        if (is_reg(o)) {
            auto it = reg_type.find(reg_name(o));
            if (it != reg_type.end()) return it->second;
            auto git = cg.globals.find(reg_name(o));
            if (git != cg.globals.end()) return git->second.type;
            return VType{};
        }
        return parse_literal(o).type;
    }
    void note_type(const std::string& dest, VType t) {
        if (dest.empty() || !t.known()) return;
        std::string n = reg_name(dest);
        auto it = reg_type.find(n);
        if (it == reg_type.end() || !it->second.known()) reg_type[n] = t;
    }

    // Fixed-point type inference for registers in this function.
    void infer_types() {
        for (size_t i = 0; i < fn.params.size(); i++) {
            reg_type[fn.params[i].name] = sig.params[i];
            if (i < sig.param_ref.size() && sig.param_ref[i]) {
                ref_params_.insert(fn.params[i].name);
                field_refs.insert(fn.params[i].name);
            }
        }
        if (!fn.params.empty() &&
            fn.params[0].type_name.rfind("$env:", 0) == 0)
            env_param_ = fn.params[0].name;
        {
            auto caps = xphage::fntype::parse_captures(fn.captures);
            for (size_t i = 0; i < caps.size(); i++) {
                VType ct = type_from_name(caps[i].second);
                captures_[caps[i].first] = {(int32_t)(8 * i), ct}; // env = box+16
                reg_type[caps[i].first] = ct;
            }
        }
        for (auto& [name, gi] : cg.globals) reg_type[name] = gi.type;
        // Field references are known before emission: a Ret in an
        // early-layout block can execute after a GEP in a later-
        // layout block (loop back edge), and release_all_owned_
        // slots must already know that slot holds an address,
        // not a str/aggregate value (it released a forge block
        // as a str in jsonx_parse_string).
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
            if ((ins.op == IROpcode::GEP || ins.op == IROpcode::GEPAddr) &&
                !ins.dest.empty())
                field_refs.insert(reg_name(ins.dest));
        for (int pass = 0; pass < 6; pass++) {
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) infer_instr(ins);
        }
    }
    void infer_instr(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Alloca: {
                if (ins.extra.rfind("struct:", 0) == 0)
                    note_type(ins.dest, vt_agg(ins.extra.substr(7)));
                else if (ins.extra.rfind("flux:", 0) == 0)
                    note_type(ins.dest, vt_unsupported("flux value"));
                else if (ins.extra == "lambda")
                    note_type(ins.dest, vt_unsupported("closure/lambda value"));
                else if (!ins.extra.empty())
                    note_type(ins.dest, type_from_name(ins.extra));
                break;
            }
            case IROpcode::Store: {
                if (ins.operands.size() == 2) {
                    VType vt = operand_type(ins.operands[0]);
                    // compound assign keeps dest type; plain store may define it
                    if (ins.extra == "=" || ins.extra.empty() ||
                        cg.globals.count(reg_name(ins.operands[1])) == 0)
                        note_type(ins.operands[1], vt);
                }
                break;
            }
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod: {
                if (ins.operands.size() != 2) break;
                VType a = operand_type(ins.operands[0]);
                VType b = operand_type(ins.operands[1]);
                if (ins.op == IROpcode::Add && ins.extra == "+" &&
                    (a.kind == Kind::Str || b.kind == Kind::Str)) {
                    note_type(ins.dest, vt_simple(Kind::Str)); break;
                }
                if (!ins.ty.empty()) { note_type(ins.dest, type_from_name(ins.ty)); break; }
                if (a.kind == Kind::Float || b.kind == Kind::Float)
                    note_type(ins.dest, vt_float(a.f32 || b.f32));
                else if (a.kind == Kind::Char && b.is_int_like())
                    note_type(ins.dest, vt_simple(Kind::Char));
                else if (a.is_int_like() || b.is_int_like())
                    note_type(ins.dest, vt_int(64));
                break;
            }
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
            case IROpcode::And: case IROpcode::Or:
                note_type(ins.dest, vt_simple(Kind::Bool)); break;
            case IROpcode::Not:
                note_type(ins.dest, ins.extra == "bitwise"
                    ? operand_type(ins.operands.empty() ? "" : ins.operands[0])
                    : vt_simple(Kind::Bool));
                break;
            case IROpcode::Call: case IROpcode::TailCall: {
                note_type(ins.dest, call_ret_type(ins));
                break;
            }
            case IROpcode::Load:
                // A raw-pointer deref carries its pointee type in
                // ins.ty; other loads (self snapshot) keep the
                // operand's type.
                if (!ins.ty.empty()) note_type(ins.dest, type_from_name(ins.ty));
                else if (!ins.operands.empty()) note_type(ins.dest, operand_type(ins.operands[0]));
                break;
            case IROpcode::AddrOf:
                // Address of a plain variable: one word (the slot
                // address), the FFI out-parameter shape.
                note_type(ins.dest, vt_simple(Kind::Ptr)); break;
            case IROpcode::GEP: case IROpcode::GEPAddr: {
                if (!ins.operands.empty()) {
                    VType bt = operand_type(ins.operands[0]);
                    if (bt.kind == Kind::Agg) {
                        std::string ft = agg_field_type(cg.mod, bt.name, ins.extra, nullptr);
                        if (!ft.empty()) note_type(ins.dest, type_from_name(ft));
                    }
                }
                break;
            }
            case IROpcode::Spawn: {
                if (ins.extra == "tuple") {
                    std::string tt = "(";
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) tt += ", ";
                        VType ot = operand_type(ins.operands[i]);
                        tt += ot.known() ? type_desc(ot) : "int";
                    }
                    note_type(ins.dest, vt_agg(tt + ")"));
                } else {
                    size_t cc = ins.extra.rfind("::");
                    if (cc != std::string::npos)
                        note_type(ins.dest, vt_agg(ins.extra.substr(0, cc)));
                }
                break;
            }
            case IROpcode::EnumMatch: {
                note_type(ins.dest, vt_simple(Kind::Bool));
                // payload binding register type from the enum decl
                if (ins.operands.size() >= 3 && !ins.operands[1].empty()) {
                    size_t dot = ins.extra.rfind('.');
                    if (dot != std::string::npos) {
                        AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, dot));
                        std::string var = ins.extra.substr(dot + 1);
                        long idx = std::strtol(ins.operands[2].c_str(), nullptr, 10);
                        if (L.enm)
                            for (auto& v : L.enm->variants)
                                if (v.name == var && idx >= 0 &&
                                    idx < (long)v.payload.size())
                                    note_type(ins.operands[1],
                                        type_from_name(param_type_name(v.payload[idx])));
                    }
                }
                break;
            }
            case IROpcode::Proc: case IROpcode::Env:
                note_type(ins.dest, vt_simple(Kind::Str)); break;
            case IROpcode::MakeClosure: {
                // extra = "<lifted>\n<fn type>\n<captures>"
                size_t n1 = ins.extra.find('\n');
                size_t n2 = n1 == std::string::npos ? n1 : ins.extra.find('\n', n1 + 1);
                std::string ft = n1 == std::string::npos ? ""
                    : ins.extra.substr(n1 + 1, n2 == std::string::npos
                        ? std::string::npos : n2 - n1 - 1);
                std::string caps = n2 == std::string::npos ? ""
                    : ins.extra.substr(n2 + 1);
                bool bad = false; std::string bad_ty;
                for (auto& [cn, ct] : xphage::fntype::parse_captures(caps)) {
                    VType vt = type_from_name(ct);
                    if (!scalar_kind(vt.kind)) { bad = true; bad_ty = ct; break; }
                }
                if (bad)
                    note_type(ins.dest, vt_unsupported(
                        "closure capturing a value of type '" + bad_ty +
                        "' (native closures capture scalar/str/closure/aggregate values only)"));
                else
                    note_type(ins.dest, vt_closure(ft));
                break;
            }
            case IROpcode::CallClosure: {
                std::vector<std::string> ps; std::string r;
                if (xphage::fntype::split_fn_type(ins.extra, ps, r))
                    note_type(ins.dest, type_from_name(r.empty() ? "void" : r));
                break;
            }
            case IROpcode::Phi:
                for (auto& o : ins.operands) {
                    VType t = operand_type(o);
                    if (t.known()) { note_type(ins.dest, t); break; }
                }
                break;
            default: break;
        }
    }
    VType call_ret_type(const IRInstr& ins) {
        const std::string& callee = ins.extra;
        if (callee.rfind("$coll", 0) == 0 && !ins.operands.empty()) {
            std::string method = callee.substr(callee.find(':') + 1);
            VType rt = operand_type(ins.operands[0]);
            AggLayout L = rt.kind == Kind::Agg ? agg_layout(cg.mod, rt.name)
                                               : AggLayout{};
            if (method == "len" || method == "size") return vt_int(64);
            if (method == "has" || method == "is_empty" || method == "add")
                return vt_simple(Kind::Bool);
            if (method == "remove") return vt_int(64);
            if (method == "keys" && L.args.size() == 2)
                return vt_agg("Vec<" + L.args[0] + ">");
            if (method == "values" && L.args.size() == 2)
                return vt_agg("Vec<" + L.args[1] + ">");
            if (method == "to_vec" && L.args.size() == 1)
                return vt_agg("Vec<" + L.args[0] + ">");
            if (L.kind == "Vec" && L.args.size() == 1)
                return type_from_name(L.args[0]);
            if (L.kind == "Map" && L.args.size() == 2)
                return type_from_name(L.args[1]);
            return vt_simple(Kind::Void);
        }
        if (callee == "xp_str_len" || callee == "xp_str_char_len_at") return vt_int(64);
        if (callee == "xp_str_byte_at") return vt_int(8, true);
        if (callee == "xp_str_char_at") return vt_simple(Kind::Char);
        if (callee == "xp_str_slice") return vt_simple(Kind::Str);
        if (callee == "xp_to_string" || callee == "iter_has_next")
            return callee == "xp_to_string" ? vt_simple(Kind::Str) : vt_simple(Kind::Bool);
        if (callee == "$cast") return type_from_name(ins.ty);
        if (callee == "$str_append_at" || callee == "$str_append_at_ptr")
            return vt_simple(Kind::Str);
        if (callee == "panic") return vt_simple(Kind::Void);
        auto it = cg.fns.find(callee);
        if (it != cg.fns.end()) return it->second.ret;
        return VType{};
    }

    bool allocate_slots() {
        std::set<std::string> names;
        for (auto& p : fn.params) names.insert(p.name);
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
            if (!ins.dest.empty() && !cg.globals.count(reg_name(ins.dest)))
                names.insert(reg_name(ins.dest));
            // EnumMatch payload binding is a definition too.
            if (ins.op == IROpcode::EnumMatch && ins.operands.size() >= 2 &&
                !ins.operands[1].empty())
                names.insert(reg_name(ins.operands[1]));
            for (auto& o : ins.operands)
                if (is_reg(o) && !cg.globals.count(reg_name(o)))
                    names.insert(reg_name(o));
        }
        int32_t disp = 0;
        for (auto& n : names) { disp -= 8; slot[n] = disp; }
        // arg-temp area below locals for call argument staging
        frame_size = (int32_t)((-disp + 80 * 8 + 15) / 16 * 16); // 80 arg-temp slots (32+ = ref temporaries, 64+ = string-literal temporaries)
        return true;
    }
    int32_t arg_temp(int i) const { return -(int32_t)(slot.size() * 8) - 8 * (i + 1); }

    // ── value loading / storing ──
    // Load operand into rax (int-like/str/bool/char) or xmm0 (float),
    // converting to `want` when known. Returns false on hard error.
    bool load_operand(const std::string& o, VType want) {
        VType have = operand_type(o);
        if (have.kind == Kind::Unsupported)
            return unsup("value of type '" + have.name + "'");
        if (!want.known()) want = have;
        if (!want.known())
            return unsup("value '" + o + "' whose type cannot be inferred");
        // materialize raw value: float -> xmm0, else rax
        if (is_reg(o)) {
            std::string n = reg_name(o);
            auto cap_it = captures_.find(n);
            if (cap_it != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                e().load_slot(0, slot[env_param_]);       // rax = env/box ptr
                e().load_ptr_off(0, 0, cap_it->second.first);
                if (have.kind == Kind::Float) e().movq_xmm_rax(0);
                return convert(have, want);
            }
            auto git = cg.globals.find(n);
            bool is_global = git != cg.globals.end() && !slot.count(n);
            if (field_refs.count(n) && slot.count(n)) {
                e().load_slot(0, slot[n]);   // rax = &field word
                e().load_ptr(0, 0);          // rax = field value
                if (have.kind == Kind::Float) e().movq_xmm_rax(0);
            } else if (have.kind == Kind::Float) {
                if (is_global) { e().load_sym(0, git->second.sym); e().movq_xmm_rax(0); }
                else e().movsd_load_slot(0, slot[n]);
            } else {
                auto ar = alloc_regs_.find(n);
                if (ar != alloc_regs_.end()) e().mov_rr(0, ar->second);
                else if (is_global) e().load_sym(0, git->second.sym);
                else if (slot.count(n)) e().load_slot(0, slot[n]);
                else return unsup("register '" + o + "' with no storage");
            }
        } else {
            Literal lit = parse_literal(o);
            if (!lit.is_literal)
                return unsup("operand '" + o + "' (not a register or known literal)");
            if (lit.type.kind == Kind::Str) {
                if (lit.s.find('\0') != std::string::npos)
                    return unsup("string literal containing an embedded NUL");
                std::string sym = e().intern_rodata(lit.s, true);
                e().lea_sym(7, sym);                 // rdi = cstr
                e().externs.insert("xprt_str_new");
                e().call_sym("xprt_str_new");        // rax = XpStr*
                if (lit_depth_ > 0 && lit_temps_.size() < 16) {
                    int t = 64 + (int)lit_temps_.size();
                    stage_rax(t);
                    lit_temps_.push_back(t);
                }
                have = vt_simple(Kind::Str);
            } else if (lit.type.kind == Kind::Float) {
                uint64_t bits; double d = lit.f;
                if (lit.type.f32) d = (float)d;
                std::memcpy(&bits, &d, 8);
                e().mov_imm64(0, bits); e().movq_xmm_rax(0);
                have = lit.type;
            } else {
                e().mov_imm64(0, (uint64_t)lit.i);
                if (!have.known()) have = lit.type;
            }
        }
        return convert(have, want);
    }
    // Convert value in rax/xmm0 from `have` to `want` (result in
    // rax for int-like/str, xmm0 for float).
    bool convert(VType have, VType want) {
        if (!have.known() || !want.known()) return true;
        if (have.kind == Kind::Unsupported) return unsup("value of type '" + have.name + "'");
        if (want.kind == Kind::Unsupported) return unsup("value of type '" + want.name + "'");
        if (want.kind == Kind::Void) return true;
        if (want.kind == Kind::Float) {
            if (have.kind == Kind::Float) {
                if (want.f32 && !have.f32) { e().cvtsd2ss_xmm0(); e().cvtss2sd_xmm0(); }
                return true;
            }
            if (have.is_int_like()) {
                if (have.kind == Kind::Int && have.uns && have.width == 64) {
                    // u64 -> double via unsigned conversion sequence:
                    // if high bit set: (x>>1 | x&1) * 2
                    // Simple correct path: cvtsi2sd of signed, then add 2^64 if negative.
                    e().mov_rr(1, 0);                       // rcx = rax
                    e().cvtsi2sd(0, 0);
                    e().test_rr(1, 1);
                    std::string lbl = unique_label("u64f");
                    e().jcc_label(9, lbl);                  // jns
                    uint64_t bits; double two64 = 18446744073709551616.0;
                    std::memcpy(&bits, &two64, 8);
                    e().mov_imm64(0, bits); e().movq_xmm_rax(1);
                    e().sse_rr(0x58, 0, 1);                 // addsd xmm0, xmm1
                    e().label(lbl);
                } else e().cvtsi2sd(0, 0);
                if (want.f32) { e().cvtsd2ss_xmm0(); e().cvtss2sd_xmm0(); }
                return true;
            }
            return unsup("conversion from " + type_desc(have) + " to float");
        }
        if (want.kind == Kind::Closure) {
            if (have.kind == Kind::Closure || have.kind == Kind::Int) return true;
            return unsup("conversion from " + type_desc(have) + " to closure");
        }
        if (want.kind == Kind::Ptr) {
            if (have.kind == Kind::Ptr || have.kind == Kind::Int ||
                have.kind == Kind::Agg) return true;
            return unsup("conversion from " + type_desc(have) + " to pointer");
        }
        if (want.kind == Kind::Agg) {
            if (have.kind == Kind::Agg || have.kind == Kind::Ptr ||
                have.kind == Kind::Int) return true;
            return unsup("conversion from " + type_desc(have) + " to " + want.name);
        }
        if (have.kind == Kind::Agg)
            return unsup("conversion from " + have.name + " to " + type_desc(want));
        if (have.kind == Kind::Ptr && want.kind == Kind::Int)
            return true; // ptr -> int: the word itself, no code needed
        if (have.kind == Kind::Closure || have.kind == Kind::Ptr)
            return unsup("conversion from " + type_desc(have) + " to " + type_desc(want));
        if (want.kind == Kind::Str) {
            if (have.kind == Kind::Str) return true;
            return unsup("conversion from " + type_desc(have) + " to str");
        }
        // want int-like
        if (have.kind == Kind::Float) {
            // float -> int: truncate, saturate, NaN -> 0 (matches _xp_f2i)
            return float_to_int(want);
        }
        if (have.kind == Kind::Str)
            return unsup("conversion from str to " + type_desc(want));
        // int-like -> int-like: wrap to target width
        if (want.kind == Kind::Bool) {
            e().test_rr(0, 0); e().setcc(5, 0); e().movzx_byte(0); // setne
        } else if (want.kind == Kind::Int) {
            e().extend_rax(want.width, want.uns);
        } else if (want.kind == Kind::Char &&
                   have.kind != Kind::Char) {
            // int -> char: a non-scalar value (negative,
            // > U+10FFFF, or a surrogate) becomes U+FFFD,
            // matching the transpiler/LLVM cast semantics.
            std::string l_bad = unique_label("char_bad");
            std::string l_ok = unique_label("char_ok");
            e().mov_rr(1, 0);                    // rcx = rax
            e().alu_imm(5, 1, 0xD800);           // sub rcx, 0xD800
            e().alu_imm(7, 1, 0x7FF);            // cmp rcx, 0x7FF
            e().jcc_label(6, l_bad);             // jbe (surrogate)
            e().alu_imm(7, 0, 0x10FFFF);         // cmp rax, max
            e().jcc_label(6, l_ok);              // jbe (unsigned:
                                                 // negatives fail)
            e().label(l_bad);
            e().mov_imm32(0, 0xFFFD);
            e().label(l_ok);
        }
        return true;
    }
    int label_counter = 0;
    std::string unique_label(const std::string& hint) {
        return ".L" + mangle(fn.name) + "_" + hint + "_" + std::to_string(label_counter++);
    }
    // xmm0 -> rax saturated to want (int/bool/char)
    bool float_to_int(VType want) {
        int width = want.kind == Kind::Int ? want.width : 64;
        bool uns = want.kind == Kind::Int && want.uns;
        if (width == 64 && !uns) {
            // cvttsd2si saturates to INT64_MIN on overflow/NaN in
            // hardware; language semantics: NaN->0, >max->max.
            // Compare against bounds first.
            std::string l_nan = unique_label("f2i_nan");
            std::string l_hi = unique_label("f2i_hi");
            std::string l_done = unique_label("f2i_done");
            e().movsd_rr(1, 0); e().comisd(1, 1);   // NaN? PF set
            e().jcc_label(10, l_nan);               // jp
            uint64_t bits; double hi = 9223372036854775808.0; // 2^63
            std::memcpy(&bits, &hi, 8);
            e().mov_imm64(0, bits); e().movq_xmm_rax(1);
            e().comisd(0, 1); e().jcc_label(3, l_hi); // jae (xmm0 >= 2^63)
            e().cvttsd2si(0, 0);
            e().jmp_label(l_done);
            e().label(l_nan); e().mov_imm32(0, 0); e().jmp_label(l_done);
            e().label(l_hi); e().mov_imm64(0, 0x7fffffffffffffffULL);
            e().label(l_done);
            return true;
        }
        if (width == 64 && uns) {
            std::string l_nan = unique_label("f2u_nan");
            std::string l_big = unique_label("f2u_big");
            std::string l_done = unique_label("f2u_done");
            e().movsd_rr(1, 0); e().comisd(1, 1); e().jcc_label(10, l_nan);
            e().xorps_xmm(1); e().comisd(0, 1);
            std::string l_pos = unique_label("f2u_pos");
            e().jcc_label(7, l_pos); // ja (x > 0)
            e().mov_imm32(0, 0); e().jmp_label(l_done);
            e().label(l_pos);
            uint64_t bits; double two63 = 9223372036854775808.0;
            std::memcpy(&bits, &two63, 8);
            e().mov_imm64(0, bits); e().movq_xmm_rax(1);
            e().comisd(0, 1); e().jcc_label(3, l_big); // x >= 2^63
            e().cvttsd2si(0, 0); e().jmp_label(l_done);
            e().label(l_big);
            // (x - 2^63) as i64, then set top bit; saturate at 2^64
            uint64_t bits2; double two64 = 18446744073709551616.0;
            std::memcpy(&bits2, &two64, 8);
            e().mov_imm64(0, bits2); e().movq_xmm_rax(1);
            e().comisd(0, 1);
            std::string l_sat = unique_label("f2u_sat");
            e().jcc_label(3, l_sat);
            e().mov_imm64(0, bits); e().movq_xmm_rax(1);
            e().sse_rr(0x5C, 0, 1); // subsd
            e().cvttsd2si(0, 0);
            e().mov_imm64(1, 0x8000000000000000ULL); e().alu_rr(1, 0, 1); // or
            e().jmp_label(l_done);
            e().label(l_sat); e().mov_imm64(0, ~0ULL); e().jmp_label(l_done);
            e().label(l_nan); e().mov_imm32(0, 0);
            e().label(l_done);
            return true;
        }
        // narrow: clamp via double bounds then cvttsd2si + extend
        double lo, hi;
        if (uns) { lo = 0; hi = (double)((1ULL << width) - 1); }
        else { lo = -(double)(1LL << (width - 1)); hi = (double)((1LL << (width - 1)) - 1); }
        std::string l_nan = unique_label("f2n_nan");
        std::string l_lo = unique_label("f2n_lo");
        std::string l_hi = unique_label("f2n_hi");
        std::string l_done = unique_label("f2n_done");
        e().movsd_rr(1, 0); e().comisd(1, 1); e().jcc_label(10, l_nan);
        uint64_t bits; std::memcpy(&bits, &lo, 8);
        e().mov_imm64(0, bits); e().movq_xmm_rax(1);
        e().comisd(0, 1); e().jcc_label(2, l_lo); // jb (x < lo)
        std::memcpy(&bits, &hi, 8);
        e().mov_imm64(0, bits); e().movq_xmm_rax(1);
        e().comisd(0, 1); e().jcc_label(7, l_hi); // ja (x > hi)
        e().cvttsd2si(0, 0); e().jmp_label(l_done);
        e().label(l_nan); e().mov_imm32(0, 0); e().jmp_label(l_done);
        e().label(l_lo); e().mov_imm64(0, (uint64_t)(int64_t)lo); e().jmp_label(l_done);
        e().label(l_hi); e().mov_imm64(0, (uint64_t)(int64_t)hi);
        e().label(l_done);
        e().extend_rax(width, uns);
        return true;
    }
    // Deterministic ownership (Stage 5): every str/closure slot
    // store copies the new value in (str: an independent clone,
    // matching std::string value semantics on the C++ backends —
    // a shared refcounted buffer would make in-place string
    // append observable through aliases; closure: retain) and
    // releases the overwritten one; every such local slot is
    // released before return.
    // arg_temp(31) is reserved as the ownership staging slot.
    static bool owned_kind(Kind k) { return k == Kind::Str || k == Kind::Closure; }
    void call_retain_release(Kind k, bool retain) {
        // value in rax; clobbers rax/rdi
        e().mov_rr(7, 0);
        std::string sym = k == Kind::Str
            ? (retain ? "xprt_str_retain" : "xprt_str_release")
            : (retain ? "xprt_closure_retain" : "xprt_closure_release");
        e().externs.insert(sym);
        e().call_sym(sym);
    }
    // Copy a str/closure word in rax into a fresh owned word:
    // str clones (result in rax), closure retains (same pointer).
    void copy_in_rax(Kind k) {
        if (k == Kind::Str) {
            e().mov_rr(7, 0);
            e().externs.insert("xprt_str_clone");
            e().call_sym("xprt_str_clone");
        } else {
            stage_rax(31);
            call_retain_release(k, true);
            e().load_slot(0, arg_temp(31));
        }
    }
    // panic(msg) + ud2, the shared runtime panic shape.
    void emit_panic_msg(const std::string& msg) {
        std::string sym = e().intern_rodata(msg, true);
        e().lea_sym(7, sym);
        e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
        e().mov_rr(7, 0);
        e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
        e().bytes({0x0F, 0x0B});
    }
    void release_rax(Kind k) { call_retain_release(k, false); }
    // String-literal temporaries: load_operand materialises an
    // inline literal operand as a fresh XpStr. Every consumer
    // clones or borrows it (store/call-arg/container copy-in,
    // beam/compare/lookup borrow, return clones), so the
    // original is released at the end of the instruction that
    // materialised it instead of leaking per evaluation.
    std::vector<int> lit_temps_;
    int lit_depth_ = 0;
    void release_lit_temps() {
        for (int t : lit_temps_) {
            e().load_slot(0, arg_temp(t));
            release_rax(Kind::Str);
        }
        lit_temps_.clear();
    }
    // Free the aggregate pointer in rax per its descriptor
    // (xprt_agg_free, the inverse of the clone that produced
    // every owned aggregate). Clobbers rax/rdi/rsi only, so the
    // staged return value in arg_temp(31) survives it.
    void free_handle_rax() {
        e().mov_rr(7, 0);
        e().externs.insert("xprt_vec_free");
        e().call_sym("xprt_vec_free");
    }
    void free_agg_rax(const std::string& type_name) {
        std::string desc = agg_descriptor(cg.mod, type_name);
        e().mov_rr(7, 0);                            // rdi = value
        std::string sym = e().intern_rodata(desc, true);
        e().lea_sym(6, sym);                         // rsi = desc
        e().externs.insert("xprt_agg_free");
        e().call_sym("xprt_agg_free");
    }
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
    void classify_agg_slots() {
        std::unordered_map<std::string, bool> all_owning;
        std::unordered_map<std::string, bool> all_handle;
        auto note_handle = [&](const std::string& name, bool handle) {
            if (name.empty()) return;
            auto it = all_handle.find(name);
            if (it == all_handle.end()) all_handle[name] = handle;
            else it->second = it->second && handle;
        };
        auto note = [&](const std::string& name, bool owning) {
            if (name.empty()) return;
            auto it = all_owning.find(name);
            if (it == all_owning.end()) all_owning[name] = owning;
            else it->second = it->second && owning;
        };
        for (size_t i = 0; i < fn.params.size(); i++) {
            if (sig.params[i].kind != Kind::Agg) continue;
            note(fn.params[i].name, fn.params[i].name != "self" &&
                 !(i < sig.param_ref.size() && sig.param_ref[i]));
        }
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
            if (!ins.dest.empty()) {
                bool owning = false;
                switch (ins.op) {
                    case IROpcode::Alloca:
                    case IROpcode::Spawn:
                    case IROpcode::CallClosure:
                        owning = true;
                        break;
                    case IROpcode::Call: case IROpcode::TailCall: {
                        auto it = cg.fns.find(ins.extra);
                        owning = it != cg.fns.end() && it->second.fn &&
                                 !it->second.fn->blocks.empty();
                        // An extern forge return is a fresh block
                        // this backend allocates and unpacks into
                        // (struct-by-value FFI): uniquely owned.
                        if (it != cg.fns.end() && it->second.fn &&
                            it->second.fn->is_extern &&
                            it->second.ret.kind == Kind::Agg)
                            owning = true;
                        // pop/remove_at transfer the element out of
                        // the container: this slot is its unique
                        // owner now (every escape copies/retains).
                        // get/first/last alias a live element and
                        // stay non-owning.
                        if (ins.extra == "$coll:pop" ||
                            ins.extra == "$collptr:pop" ||
                            ins.extra == "$coll:remove_at" ||
                            ins.extra == "$collptr:remove_at")
                            owning = true;
                        break;
                    }
                    default: break;
                }
                note(reg_name(ins.dest), owning);
                note_handle(reg_name(ins.dest),
                    ins.op == IROpcode::Call &&
                    (ins.extra == "$coll:keys" || ins.extra == "$coll:values" ||
                     ins.extra == "$coll:to_vec" || ins.extra == "$collptr:keys" ||
                     ins.extra == "$collptr:values" || ins.extra == "$collptr:to_vec"));
            }
            if (ins.op == IROpcode::EnumMatch &&
                ins.operands.size() >= 2 && !ins.operands[1].empty())
                note(reg_name(ins.operands[1]), true); // payload cloned
            if (ins.op == IROpcode::Store && ins.operands.size() == 2 &&
                is_reg(ins.operands[1])) {
                bool compound = ins.extra == "+=" || ins.extra == "-=" ||
                    ins.extra == "*=" || ins.extra == "/=" ||
                    ins.extra == "%=" || ins.extra == "&=" ||
                    ins.extra == "|=" || ins.extra == "^=" ||
                    ins.extra == "<<=" || ins.extra == ">>=";
                // Plain store clones aggregates (emit_store).
                note(reg_name(ins.operands[1]), !compound);
                note_handle(reg_name(ins.operands[1]), false);
            }
        }
        for (auto& [name, owning] : all_owning) {
            if (!owning || !slot.count(name) || captures_.count(name))
                continue;
            auto it = reg_type.find(name);
            if (it != reg_type.end() && it->second.kind == Kind::Agg)
                agg_owned_slots.insert(name);
        }
        for (auto& [name, handle] : all_handle) {
            if (!handle || !slot.count(name) || captures_.count(name))
                continue;
            auto it = reg_type.find(name);
            if (it != reg_type.end() && it->second.kind == Kind::Agg &&
                !agg_owned_slots.count(name))
                agg_handle_slots.insert(name);
        }
        // Move-elision candidates (see move_eligible_).
        {
            std::unordered_map<std::string, int> uses, defs;
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
                for (auto& o : ins.operands)
                    if (is_reg(o)) uses[reg_name(o)]++;
            for (int bi = 0; bi < (int)fn.blocks.size(); bi++)
                for (int ii = 0; ii < (int)fn.blocks[bi].instrs.size(); ii++) {
                    const auto& ins = fn.blocks[bi].instrs[ii];
                    if (ins.dest.empty() || !is_reg(ins.dest)) continue;
                    std::string n = reg_name(ins.dest);
                    defs[n]++;
                    bool fresh = false;
                    switch (ins.op) {
                        case IROpcode::Alloca:
                        case IROpcode::Spawn:
                        case IROpcode::CallClosure:
                            fresh = true;
                            break;
                        case IROpcode::Call: case IROpcode::TailCall: {
                            auto it = cg.fns.find(ins.extra);
                            fresh = it != cg.fns.end() && it->second.fn &&
                                    !it->second.fn->blocks.empty();
                            if (it != cg.fns.end() && it->second.fn &&
                                it->second.fn->is_extern &&
                                it->second.ret.kind == Kind::Agg)
                                fresh = true;
                            if (ins.extra == "$coll:pop" ||
                                ins.extra == "$collptr:pop" ||
                                ins.extra == "$coll:remove_at" ||
                                ins.extra == "$collptr:remove_at")
                                fresh = true;
                            break;
                        }
                        default: break;
                    }
                    if (fresh) move_def_at_[n] = {bi, ii};
                    else move_def_at_.erase(n);
                }
            for (auto& [n, at] : move_def_at_) {
                (void)at;
                if (defs[n] != 1 || uses[n] != 1) continue;
                if (!slot.count(n) || captures_.count(n) ||
                    field_refs.count(n) || cg.globals.count(n))
                    continue;
                auto it = reg_type.find(n);
                if (it == reg_type.end() || it->second.kind != Kind::Agg)
                    continue;
                move_eligible_.insert(n);
            }
        }
    }
    void release_all_owned_slots() {
        for (auto& [n, disp] : slot) {
            auto it = reg_type.find(n);
            if (it == reg_type.end()) continue;
            if (captures_.count(n)) continue;  // env-owned, not a local slot
            if (field_refs.count(n)) continue; // slot holds &field, not the value
            if (owned_kind(it->second.kind)) {
                e().load_slot(0, disp);
                release_rax(it->second.kind);
            } else if (it->second.kind == Kind::Agg &&
                       agg_owned_slots.count(n)) {
                e().load_slot(0, disp);
                free_agg_rax(it->second.name);
            } else if (it->second.kind == Kind::Agg &&
                       agg_handle_slots.count(n)) {
                e().load_slot(0, disp);
                free_handle_rax();
            } else continue;
            e().mov_imm32(0, 0);
            e().store_slot(disp, 0);
        }
    }
    // Deep-copy the aggregate pointer in rax per its type
    // descriptor (value semantics); result in rax.
    bool clone_agg_rax(const std::string& type_name) {
        // Direct register call (no arg-temp staging), so callers
        // may hold staged arguments in arg temps across a clone.
        std::string desc = agg_descriptor(cg.mod, type_name);
        e().mov_rr(7, 0);                            // rdi = value
        std::string sym = e().intern_rodata(desc, true);
        e().lea_sym(6, sym);                         // rsi = desc
        e().externs.insert("xprt_agg_clone");
        e().call_sym("xprt_agg_clone");              // rax = copy
        return true;
    }
    // Copy a value word in rax for storage into an aggregate
    // slot/element/payload: agg deep-clone, str clone,
    // closure retain.
    bool copy_word_rax(VType t) {
        if (t.kind == Kind::Agg) return clone_agg_rax(t.name);
        if (owned_kind(t.kind)) copy_in_rax(t.kind);
        return true;
    }
    // A copy whose target lives outside the active capsule
    // (outer container element, outer slot/field store)
    // must allocate on the heap: an arena copy dangles at
    // capsule exit. heap_push/pop preserve rax.
    bool slot_outside_capsule(const std::string& name) {
        if (capsule_slots_.empty()) return false;
        for (auto& frame : capsule_slots_)
            if (frame.count(name)) return false;
        return true;
    }
    void heap_push_rax() {
        stage_rax(29);
        e().externs.insert("xprt_alloc_heap_push");
        e().call_sym("xprt_alloc_heap_push");
        e().load_slot(0, arg_temp(29));
    }
    void heap_pop_rax() {
        stage_rax(29);
        e().externs.insert("xprt_alloc_heap_pop");
        e().call_sym("xprt_alloc_heap_pop");
        e().load_slot(0, arg_temp(29));
    }
    // Store rax/xmm0 (already converted to t) into dest register/global.
    // plain=true stores the word as-is (no copy-in, no release of
    // the displaced value): the string-append fast path, where the
    // slot keeps owning the same (grown) buffer.
    bool store_dest(const std::string& dest, VType t, bool plain = false,
                    bool fresh = false) {
        // GEP field reference: write through the field address.
        // The displaced field value is freed/released: field
        // stores copy in (emit_store clones aggregates, retain
        // below for str/closure), and every escape from a field
        // copies or retains, so the field slot uniquely owns it.
        // A fresh spawn block's field word is zero (free is
        // NULL-safe), so construction stores are unaffected.
        if (field_refs.count(reg_name(dest)) && slot.count(reg_name(dest))) {
            if (!plain && !fresh && owned_kind(t.kind)) copy_in_rax(t.kind);
            if (t.kind == Kind::Float) e().movq_rax_xmm(0);
            if (!plain && (owned_kind(t.kind) || t.kind == Kind::Agg)) {
                stage_rax(31);
                e().load_slot(0, slot[reg_name(dest)]); // rax = &field
                e().load_ptr_off(0, 0, 0);              // rax = old value
                if (t.kind == Kind::Agg) free_agg_rax(t.name);
                else release_rax(t.kind);
                e().load_slot(0, arg_temp(31));
            }
            e().mov_rr(1, 0);                        // rcx = value
            e().load_slot(0, slot[reg_name(dest)]);  // rax = &field
            e().store_ptr_off(0, 0, 1);
            return true;
        }
        if (!plain && owned_kind(t.kind)) {
            // fresh=true: rax already carries a uniquely-owned
            // word (concat/call result); cloning it would orphan
            // the original. Displaced release still applies.
            if (!fresh) {
            // Copy the new value in FIRST (a str clone reads the
            // source buffer), then release the displaced value:
            // self-assignment s = s must not free before cloning.
            copy_in_rax(t.kind);
            }
            stage_rax(31);
            std::string n0 = reg_name(dest);
            auto cap0 = captures_.find(n0);
            if (cap0 != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n0 + "' without an environment");
                e().load_slot(0, slot[env_param_]);
                e().load_ptr_off(0, 0, cap0->second.first);
                release_rax(t.kind);
            } else {
                auto git0 = cg.globals.find(n0);
                if (git0 != cg.globals.end() && !slot.count(n0)) {
                    e().load_sym(0, git0->second.sym);
                    release_rax(t.kind);
                } else if (slot.count(n0)) {
                    e().load_slot(0, slot[n0]);
                    release_rax(t.kind);
                }
            }
            e().load_slot(0, arg_temp(31));
        }
        if (!plain && t.kind == Kind::Agg) {
            // Overwriting an aggregate frees the displaced value
            // (the new one in rax is a fresh clone or block, never
            // an alias of the old): a uniquely-owned local slot, a
            // global, or a closure capture slot. Every escape
            // from those slots copies, so each uniquely owns its
            // aggregate. A non-owned local slot (aliasing shape:
            // get result, self, field read) is never freed here.
            std::string n0 = reg_name(dest);
            auto cap0 = captures_.find(n0);
            auto git0 = cg.globals.find(n0);
            bool owned_slot = agg_owned_slots.count(n0) && slot.count(n0) &&
                              !captures_.count(n0) && !field_refs.count(n0);
            bool handle_slot = agg_handle_slots.count(n0) && slot.count(n0) &&
                               !captures_.count(n0) && !field_refs.count(n0);
            if (owned_slot || handle_slot || cap0 != captures_.end() ||
                (git0 != cg.globals.end() && !slot.count(n0))) {
                stage_rax(31);
                if (cap0 != captures_.end()) {
                    if (env_param_.empty() || !slot.count(env_param_))
                        return unsup("closure capture '" + n0 +
                                     "' without an environment");
                    e().load_slot(0, slot[env_param_]);
                    e().load_ptr_off(0, 0, cap0->second.first);
                } else if (owned_slot || handle_slot) {
                    e().load_slot(0, slot[n0]);
                } else {
                    e().load_sym(0, git0->second.sym);
                }
                if (handle_slot && !owned_slot && cap0 == captures_.end())
                    free_handle_rax();
                else
                    free_agg_rax(t.name);
                e().load_slot(0, arg_temp(31));
            }
        }
        std::string n = reg_name(dest);
        auto cap_it = captures_.find(n);
        if (cap_it != captures_.end()) {
            if (env_param_.empty() || !slot.count(env_param_))
                return unsup("closure capture '" + n + "' without an environment");
            if (t.kind == Kind::Float) e().movq_rax_xmm(0);
            e().mov_rr(1, 0);                             // rcx = value
            e().load_slot(0, slot[env_param_]);           // rax = env/box ptr
            e().store_ptr_off(0, cap_it->second.first, 1);
            return true;
        }
        auto git = cg.globals.find(n);
        if (git != cg.globals.end() && !slot.count(n)) {
            if (t.kind == Kind::Float) e().movq_rax_xmm(0);
            e().store_sym(git->second.sym, 0);
            return true;
        }
        auto sit = slot.find(n);
        if (sit == slot.end()) return unsup("register '" + dest + "' with no storage");
        if (t.kind == Kind::Float) e().movsd_store_slot(sit->second, 0);
        else {
            e().store_slot(sit->second, 0);
            auto ar = alloc_regs_.find(n);
            if (ar != alloc_regs_.end()) e().mov_rr(ar->second, 0);
        }
        return true;
    }

    // Call helper: stage args (already converted values described by
    // (operand, want-type) pairs) into arg temps, then load SysV
    // registers/stack and call. Result left in rax/xmm0 per ret type.
    bool emit_call(const std::string& sym,
                   const std::vector<std::pair<std::string, VType>>& args,
                   bool variadic_al) {
        if ((int)args.size() > 24)
            return unsup("call with more than 24 arguments");
        for (size_t i = 0; i < args.size(); i++) {
            if (!load_operand(args[i].first, args[i].second)) return false;
            if (args[i].second.kind == Kind::Float) e().movsd_store_slot(arg_temp((int)i), 0);
            else e().store_slot(arg_temp((int)i), 0);
        }
        return emit_call_staged(sym, [&] {
            std::vector<VType> ts;
            for (auto& a : args) ts.push_back(a.second);
            return ts;
        }(), variadic_al);
    }
    bool emit_call_staged(const std::string& sym, const std::vector<VType>& arg_types,
                          bool variadic_al, int indirect_temp = -1,
                          const std::vector<bool>& force_stack = {}) {
        static const int int_regs[] = {7, 6, 2, 1, 8, 9}; // rdi rsi rdx rcx r8 r9
        int n_int = 0, n_float = 0;
        struct Placement { bool is_float; int reg; int stack_off; };
        std::vector<Placement> places;
        int stack_bytes = 0;
        for (size_t ai = 0; ai < arg_types.size(); ai++) {
            auto& t = arg_types[ai];
            if (ai < force_stack.size() && force_stack[ai]) {
                // MEMORY-class struct eightbyte (SysV): always stack.
                places.push_back({t.kind == Kind::Float, -1, stack_bytes});
                stack_bytes += 8;
            } else if (t.kind == Kind::Float) {
                if (n_float < 8) places.push_back({true, n_float++, -1});
                else { places.push_back({true, -1, stack_bytes}); stack_bytes += 8; }
            } else {
                if (n_int < 6) places.push_back({false, int_regs[n_int++], -1});
                else { places.push_back({false, -1, stack_bytes}); stack_bytes += 8; }
            }
        }
        int stack_alloc = (stack_bytes + 15) / 16 * 16;
        if (stack_alloc) e().sub_rsp(stack_alloc);
        for (size_t i = 0; i < arg_types.size(); i++) {
            auto& pl = places[i];
            if (pl.stack_off >= 0) {
                e().load_slot(0, arg_temp((int)i));
                // mov [rsp+off], rax
                e().rex(true, 0, 4); e().b(0x89);
                if (pl.stack_off == 0) { e().b(0x04); e().b(0x24); }
                else if (pl.stack_off < 128) { e().b(0x44); e().b(0x24); e().b((uint8_t)pl.stack_off); }
                else { e().b(0x84); e().b(0x24); e().imm32(pl.stack_off); }
            } else if (pl.is_float) {
                e().movsd_load_slot(pl.reg, arg_temp((int)i));
            } else {
                e().load_slot(pl.reg, arg_temp((int)i));
            }
        }
        if (variadic_al) e().mov_imm32(0, n_float); // AL = # vector regs
        if (indirect_temp >= 0) {
            e().load_slot(10, arg_temp(indirect_temp)); // r10 = fn ptr
            e().call_r(10);
        } else {
            e().externs.insert(sym);
            e().call_sym(sym);
        }
        if (stack_alloc) e().add_rsp(stack_alloc);
        return true;
    }
    // Call an xprt/libc helper with values already in rax/xmm0 form:
    // stage current rax (or xmm0) as arg0 temp, etc. Simpler: callers
    // use emit_call with operands. This variant takes pre-staged types.
    bool call_runtime(const std::string& sym, const std::vector<VType>& arg_types) {
        return emit_call_staged(sym, arg_types, false);
    }
    void stage_rax(int i) { e().store_slot(arg_temp(i), 0); }
    void stage_xmm0(int i) { e().movsd_store_slot(arg_temp(i), 0); }

    bool emit() {
        infer_types();
        allocate_slots();
        classify_agg_slots();
        compute_regalloc();
        std::string sym = mangle(fn.name);
        size_t start = e().pos();
        e().label(".Lfn_" + sym);
        e().push_r(5);                 // push rbp
        e().mov_rr(5, 4);              // mov rbp, rsp
        e().sub_rsp(frame_size);
        // Save callee-saved registers the allocator uses.
        for (size_t i = 0; i < alloc_save_regs_.size(); i++)
            e().store_slot(arg_temp(80 + (int)i), alloc_save_regs_[i]);
        // Zero the slots that need it (owned slots the frame
        // release reads, and any slot possibly read before a
        // definition: uninitialized reads are defined as 0,
        // matching the C++ emitter's value-initialized
        // registers). Slots provably defined before every use
        // skip the store (see slots_needing_zero).
        {
            std::unordered_set<std::string> must_zero;
            for (auto& [n, t] : reg_type)
                if (owned_kind(t.kind) ||
                    (t.kind == Kind::Agg && (agg_owned_slots.count(n) || agg_handle_slots.count(n))))
                    must_zero.insert(n);
            auto need = slots_needing_zero(fn, must_zero);
            e().mov_imm32(0, 0);
            for (auto& [n, disp] : slot)
                if (need.count(n)) e().store_slot(disp, 0);
        }
        // parameters from SysV registers / stack
        {
            static const int int_regs[] = {7, 6, 2, 1, 8, 9};
            int n_int = 0, n_float = 0, stack_off = 16; // [rbp+16] first stack arg
            if (fn.name == "main") {
                // main(argc, argv): capture args for os_argc/os_arg
                e().store_slot(arg_temp(0), 7);
                e().store_slot(arg_temp(1), 6);
                if (!call_runtime("xprt_args_init", {vt_int(32), vt_int(64)})) return false;
                for (auto& [gsym, tname] : cg.agg_globals) {
                    e().mov_imm32(7, 0);
                    std::string rsym = e().intern_rodata(
                        agg_descriptor(cg.mod, tname), true);
                    e().lea_sym(6, rsym);
                    e().externs.insert("xprt_agg_clone");
                    e().call_sym("xprt_agg_clone");
                    e().store_sym(gsym, 0);
                }
                for (auto& [gsym, text] : cg.str_globals) {
                    std::string rsym = e().intern_rodata(text, true);
                    e().lea_sym(7, rsym);
                    e().externs.insert("xprt_str_new");
                    e().call_sym("xprt_str_new");
                    e().store_sym(gsym, 0);
                }
            } else {
                for (size_t i = 0; i < fn.params.size(); i++) {
                    VType t = sig.params[i];
                    if (t.kind == Kind::Unsupported)
                        return unsup("parameter '" + fn.params[i].name + "' of type '" + t.name + "'");
                    int32_t disp = slot[fn.params[i].name];
                    bool is_ref = i < sig.param_ref.size() && sig.param_ref[i];
                    if (t.kind == Kind::Float && !is_ref) {
                        if (n_float < 8) e().movsd_store_slot(disp, n_float++);
                        else { e().load_slot(0, stack_off); stack_off += 8; e().store_slot(disp, 0); }
                    } else {
                        if (n_int < 6) e().store_slot(disp, int_regs[n_int++]);
                        else { e().load_slot(0, stack_off); stack_off += 8; e().store_slot(disp, 0); }
                    }
                }
                // Owned parameters: copy str/closure params in
                // (str clone stored back, so appending to the
                // parameter never touches the caller's buffer);
                // the matching release is release_all_owned_slots
                // at ret.
                for (size_t i = 0; i < fn.params.size(); i++) {
                    VType t = sig.params[i];
                    if (!owned_kind(t.kind)) continue;
                    if (i < sig.param_ref.size() && sig.param_ref[i]) continue;
                    e().load_slot(0, slot[fn.params[i].name]);
                    copy_in_rax(t.kind);
                    e().store_slot(slot[fn.params[i].name], 0);
                }
                // Aggregate parameters are copies (value
                // semantics), except implicit self, whose
                // mutation must reach the caller.
                for (size_t i = 0; i < fn.params.size(); i++) {
                    VType t = sig.params[i];
                    if (t.kind != Kind::Agg) continue;
                    if (fn.params[i].name == "self") continue;
                    if (i < sig.param_ref.size() && sig.param_ref[i]) continue;
                    e().load_slot(0, slot[fn.params[i].name]);
                    if (!clone_agg_rax(t.name)) return false;
                    e().store_slot(slot[fn.params[i].name], 0);
                }
            }
        }
        // Initialise allocated parameter registers from their
        // slots. Non-parameter names sharing a register are
        // written by store_dest before any load, and loading
        // them here would clobber a parameter sharing the
        // register (linear scan reuses registers across
        // non-overlapping intervals).
        for (auto& prm : fn.params) {
            auto ar = alloc_regs_.find(prm.name);
            if (ar != alloc_regs_.end())
                e().load_slot(ar->second, slot[prm.name]);
        }
        {
            // Use counts for compare+branch fusion: a comparison
            // whose only use is the immediately following brcond
            // branches on the flags directly (no setcc, slot
            // store, reload, test).
            std::unordered_map<std::string, int> uses;
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
                for (auto& o : ins.operands)
                    if (is_reg(o)) uses[reg_name(o)]++;
            for (size_t bi = 0; bi < fn.blocks.size(); bi++) {
                auto& blk = fn.blocks[bi];
                cur_block_ = (int)bi;
                e().label(".L" + sym + "_" + blk.label);
                for (size_t ii = 0; ii < blk.instrs.size(); ii++) {
                    cur_instr_ = (int)ii;
                    const auto& ins = blk.instrs[ii];
                    bool is_cmp = ins.op == IROpcode::Eq ||
                        ins.op == IROpcode::Ne || ins.op == IROpcode::Lt ||
                        ins.op == IROpcode::Le || ins.op == IROpcode::Gt ||
                        ins.op == IROpcode::Ge;
                    if (is_cmp && ii + 1 < blk.instrs.size() &&
                        blk.instrs[ii + 1].op == IROpcode::BrCond &&
                        blk.instrs[ii + 1].operands.size() == 3 &&
                        blk.instrs[ii + 1].operands[0] == ins.dest &&
                        uses[reg_name(ins.dest)] == 1) {
                        if (emit_compare_branch(ins, blk.instrs[ii + 1],
                                                sym)) {
                            if (!err.empty()) return false;
                            ii++;
                            continue;
                        }
                    }
                    if (!emit_instr(ins)) return false;
                }
            }
        }
        e().defined.push_back({sym, 1, start, e().pos() - start, true});
        return true;
    }

    // Compare + conditional branch fused (integer operands only;
    // returns false when not applicable and the caller emits the
    // pair normally). Nothing is emitted on the false path.
    bool emit_compare_branch(const IRInstr& ins, const IRInstr& br,
                             const std::string& sym) {
        if (ins.operands.size() != 2) return false;
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        auto int_like = [](VType t) {
            return t.kind == Kind::Int || t.kind == Kind::Bool ||
                   t.kind == Kind::Char;
        };
        if (!int_like(a) && !int_like(b)) return false;
        if (a.kind == Kind::Float || b.kind == Kind::Float ||
            a.kind == Kind::Str || b.kind == Kind::Str ||
            a.kind == Kind::Agg || b.kind == Kind::Agg)
            return false;
        VType it = a.kind == Kind::Int ? a : b.kind == Kind::Int ? b
                                                                : vt_int(64);
        Literal rb = parse_literal(ins.operands[1]);
        bool imm_rhs = rb.is_literal && rb.type.kind == Kind::Int &&
                       rb.i >= INT32_MIN && rb.i <= INT32_MAX;
        if (!load_operand(ins.operands[0], it)) return true;
        if (imm_rhs) {
            e().alu_imm(7, 0, (int32_t)rb.i);      // cmp rax, imm
        } else {
            stage_rax(0);
            if (!load_operand(ins.operands[1], it)) return true;
            e().mov_rr(1, 0);
            e().load_slot(0, arg_temp(0));
            e().alu_rr(7, 0, 1);                   // cmp rax, rcx
        }
        int cc;
        if (it.uns) {
            cc = ins.op == IROpcode::Eq ? 4 : ins.op == IROpcode::Ne ? 5
               : ins.op == IROpcode::Lt ? 2 : ins.op == IROpcode::Le ? 6
               : ins.op == IROpcode::Gt ? 7 : 3;
        } else {
            cc = ins.op == IROpcode::Eq ? 4 : ins.op == IROpcode::Ne ? 5
               : ins.op == IROpcode::Lt ? 12 : ins.op == IROpcode::Le ? 14
               : ins.op == IROpcode::Gt ? 15 : 13;
        }
        e().jcc_label(cc, ".L" + sym + "_" + br.operands[1]);
        e().jmp_label(".L" + sym + "_" + br.operands[2]);
        return true;
    }

    void emit_epilogue() {
        for (size_t i = 0; i < alloc_save_regs_.size(); i++)
            e().load_slot(alloc_save_regs_[i], arg_temp(80 + (int)i));
        e().add_rsp(frame_size);
        e().pop_r(5);
        e().b(0xC3); // ret
    }

    bool emit_instr(const IRInstr& ins) {
        lit_temps_.clear();
        lit_depth_++;
        bool ok = emit_instr_inner(ins);
        lit_depth_--;
        // Capsule arena: a str/agg/closure temporary produced
        // inside a capsule holds an arena pointer; record its
        // slot so capsule exit nulls it before bulk release
        // (otherwise the frame-exit release frees arena memory).
        if (ok && !capsule_slots_.empty() && !ins.dest.empty()) {
            auto it = reg_type.find(reg_name(ins.dest));
            if (it != reg_type.end() &&
                (it->second.kind == Kind::Str ||
                 it->second.kind == Kind::Agg ||
                 it->second.kind == Kind::Closure)) {
                capsule_slots_.back().insert(reg_name(ins.dest));
                if (it->second.kind == Kind::Closure &&
                    (ins.op == IROpcode::MakeClosure ||
                     ins.op == IROpcode::Call ||
                     ins.op == IROpcode::TailCall ||
                     ins.op == IROpcode::CallClosure))
                    capsule_closure_owned_.back().insert(
                        reg_name(ins.dest));
            }
        }
        // Ret releases its literal temporaries before the
        // epilogue (emit_ret); Br/BrCond carry no str literal.
        if (ok && ins.op != IROpcode::Ret) release_lit_temps();
        else lit_temps_.clear();
        return ok;
    }
    bool emit_instr_inner(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Nop: {
                if (ins.extra == "unknown_stmt")
                    return unsup("statement the IR lowering could not represent (unknown_stmt)");
                return true;
            }
            case IROpcode::Alloca: {
                VType t = operand_type(ins.dest);
                if (t.kind == Kind::Unsupported) return unsup(t.name);
                std::string n = reg_name(ins.dest);
                if (!capsule_slots_.empty()) capsule_slots_.back().insert(n);
                if (owned_kind(t.kind) && slot.count(n) && !captures_.count(n)) {
                    e().load_slot(0, slot[n]);
                    release_rax(t.kind);
                }
                // A plain alloca re-entered in a loop discards the
                // previous iteration's value: free an owned
                // aggregate before the slot is zeroed below. (The
                // struct: branch frees via store_dest instead.)
                if (ins.extra.rfind("struct:", 0) != 0 &&
                    t.kind == Kind::Agg && agg_owned_slots.count(n) &&
                    slot.count(n) && !captures_.count(n)) {
                    e().load_slot(0, slot[n]);
                    free_agg_rax(t.name);
                    e().mov_imm32(0, 0);
                    e().store_slot(slot[n], 0);
                }
                // struct:<type> is a fresh aggregate value (spawn
                // target); a plain alloca is a variable slot that
                // starts zeroed and is stored into next.
                if (ins.extra.rfind("struct:", 0) == 0 && t.kind == Kind::Agg) {
                    AggLayout L = agg_layout(cg.mod, t.name);
                    if (L.kind == "Vec") {
                        e().externs.insert("xprt_vec_new");
                        e().call_sym("xprt_vec_new");
                    } else if (L.kind == "Map" || L.kind == "Set") {
                        bool is_map = L.kind == "Map";
                        std::string key_t = L.args.empty() ? "int" : L.args[0];
                        VType kt = type_from_name(key_t);
                        if (kt.kind == Kind::Agg) {
                            // composite key: descriptor-aware blob
                            // table (str fields hash by content)
                            std::string rsym = e().intern_rodata(
                                key_descriptor(cg.mod, key_t), true);
                            e().lea_sym(7, rsym);
                            std::string sym = is_map ? "xprt_hmap_new_blob_desc"
                                                     : "xprt_hset_new_blob_desc";
                            e().externs.insert(sym); e().call_sym(sym);
                        } else {
                            e().mov_imm32(7, kt.kind == Kind::Str ? 1 : 0);
                            std::string sym = is_map ? "xprt_hmap_new"
                                                     : "xprt_hset_new";
                            e().externs.insert(sym); e().call_sym(sym);
                        }
                    } else {
                        int words = agg_block_words(cg.mod, t.name);
                        e().mov_imm32(7, words * 8);
                        e().externs.insert("xprt_env_alloc");
                        e().call_sym("xprt_env_alloc");
                    }
                    return store_dest(ins.dest, t);
                }
                e().mov_imm32(0, 0);
                return store_dest(ins.dest, vt_int(64));
            }
            case IROpcode::Load: {
                if (ins.operands.size() != 1) return unsup("load with bad operands");
                VType t = operand_type(ins.dest);
                if (!t.known()) t = vt_int(64);
                VType ot = operand_type(ins.operands[0]);
                // Self snapshot (`load %self`, no pointee type):
                // the aggregate value IS the block pointer word;
                // dereferencing would read field 0. The snapshot
                // copy happens at the capture/store clone.
                if (ins.ty.empty() && ot.kind == Kind::Agg) {
                    if (!load_operand(ins.operands[0], ot)) return false;
                    return store_dest(ins.dest, ot);
                }
                VType want = (ot.kind == Kind::Agg || ot.kind == Kind::Ptr ||
                              ot.kind == Kind::Str || ot.kind == Kind::Closure)
                                 ? ot : vt_int(64);
                if (!load_operand(ins.operands[0], want)) return false;
                e().load_ptr(0, 0);
                if (t.kind == Kind::Float) e().movq_xmm_rax(0);
                else if (t.kind == Kind::Int) e().extend_rax(t.width, t.uns);
                return store_dest(ins.dest, t);
            }
            case IROpcode::AddrOf: {
                if (ins.operands.size() != 1 || !is_reg(ins.operands[0]))
                    return unsup("address-of a non-variable");
                // Aggregate receiver: self is the aggregate
                // pointer value itself, not &slot. This must
                // precede the ref-parameter case: for a
                // ref Counter parameter the slot holds the
                // caller's slot address, and load_operand
                // dereferences it to the aggregate pointer —
                // passing the slot address as self read the
                // pointer word as field 0 (garbage result).
                VType ot = operand_type(ins.operands[0]);
                if (ot.kind == Kind::Agg) {
                    if (!load_operand(ins.operands[0], ot)) return false;
                    return store_dest(ins.dest, ot);
                }
                // Address of a scalar ref/mut_ref parameter is
                // the caller's address it already holds.
                if (ref_params_.count(reg_name(ins.operands[0])) &&
                    slot.count(reg_name(ins.operands[0]))) {
                    e().load_slot(0, slot[reg_name(ins.operands[0])]);
                    return store_dest(ins.dest, vt_int(64));
                }
                std::string n = reg_name(ins.operands[0]);
                auto git = cg.globals.find(n);
                if (git != cg.globals.end() && !slot.count(n)) e().lea_sym(0, git->second.sym);
                else if (slot.count(n)) e().lea_slot(0, slot[n]);
                else return unsup("address-of unknown register '" + ins.operands[0] + "'");
                return store_dest(ins.dest, vt_int(64));
            }
            case IROpcode::Store: return emit_store(ins);
            case IROpcode::Br: {
                e().jmp_label(".L" + mangle(fn.name) + "_" + ins.operands[0]);
                return true;
            }
            case IROpcode::BrCond: {
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                e().test_rr(0, 0);
                e().jcc_label(5, ".L" + mangle(fn.name) + "_" + ins.operands[1]); // jne
                e().jmp_label(".L" + mangle(fn.name) + "_" + ins.operands[2]);
                return true;
            }
            case IROpcode::Ret: return emit_ret(ins);
            case IROpcode::Beam: return emit_beam(ins);
            case IROpcode::CapsuleEnter:
                capsule_slots_.emplace_back();
                capsule_closure_owned_.emplace_back();
                return emit_call("xprt_capsule_enter", {}, false);
            case IROpcode::CapsuleExit: {
                if (!capsule_slots_.empty()) {
                    for (auto& n : capsule_slots_.back()) {
                        if (!slot.count(n) || captures_.count(n)) continue;
                        if (capsule_closure_owned_.back()
                                .count(n)) {
                            e().load_slot(0, slot[n]);
                            release_rax(Kind::Closure);
                        }
                        e().mov_imm32(0, 0);
                        e().store_slot(slot[n], 0);
                    }
                    // A crossing exit (break/return, extra empty)
                    // is an alternative path to the block-end exit
                    // still to be emitted: process slots but keep
                    // the compile-time frame for that exit.
                    if (!ins.extra.empty()) {
                        capsule_slots_.pop_back();
                        capsule_closure_owned_.pop_back();
                    }
                }
                return emit_call("xprt_capsule_exit", {}, false);
            }
            case IROpcode::Call: case IROpcode::TailCall: return emit_call_instr(ins);
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod:
                return emit_arith(ins);
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
                return emit_compare(ins);
            case IROpcode::And: case IROpcode::Or: {
                VType want = vt_simple(Kind::Bool);
                if (!load_operand(ins.operands[0], want)) return false;
                stage_rax(0);
                if (!load_operand(ins.operands[1], want)) return false;
                e().load_slot(1, arg_temp(0)); // rcx = lhs
                e().alu_rr(ins.op == IROpcode::And ? 4 : 1, 0, 1);
                return store_dest(ins.dest, want);
            }
            case IROpcode::Not: {
                if (ins.extra == "bitwise") {
                    VType t = operand_type(ins.dest);
                    if (!t.known()) t = vt_int(64);
                    if (!ins.ty.empty()) t = type_from_name(ins.ty);
                    if (!load_operand(ins.operands[0], t)) return false;
                    e().not_r(0);
                    if (t.kind == Kind::Int) e().extend_rax(t.width, t.uns);
                    return store_dest(ins.dest, t);
                }
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                e().alu_imm(6, 0, 1); // xor rax,1
                return store_dest(ins.dest, vt_simple(Kind::Bool));
            }
            case IROpcode::Chronos: {
                if (!emit_call("xprt_chronos", {{ins.operands[0], vt_int(64)}}, false)) return false;
                return true;
            }
            case IROpcode::Bypass: case IROpcode::Proc: case IROpcode::Env: {
                // operand/extra is a str value (Bypass/Proc) or env key name (Env)
                std::string sym = ins.op == IROpcode::Bypass ? "xprt_bypass"
                                : ins.op == IROpcode::Proc ? "xprt_proc" : "xprt_env_get";
                if (ins.op == IROpcode::Env) {
                    std::string rsym = e().intern_rodata(ins.extra, true);
                    e().lea_sym(7, rsym);
                    e().externs.insert(sym); e().call_sym(sym);
                } else {
                    if (!load_operand(ins.operands[0], vt_simple(Kind::Str))) return false;
                    stage_rax(0);
                    if (!call_runtime("xprt_str_cstr", {vt_simple(Kind::Str)})) return false;
                    stage_rax(0);
                    if (!call_runtime(sym, {vt_int(64)})) return false;
                }
                if (!ins.dest.empty()) return store_dest(ins.dest, vt_simple(Kind::Str));
                return true;
            }
            case IROpcode::Unreachable: {
                e().bytes({0x0F, 0x0B}); // ud2
                return true;
            }
            case IROpcode::MakeClosure: return emit_make_closure(ins);
            case IROpcode::CallClosure: return emit_call_closure(ins);
            case IROpcode::Spawn: return emit_spawn(ins);
            case IROpcode::GEP: case IROpcode::GEPAddr:
                return emit_gep(ins);
            case IROpcode::EnumMatch: return emit_enum_match(ins);
            case IROpcode::Phi:
                return unsup("phi node (not produced by current IR lowering)");
            case IROpcode::Emit: case IROpcode::Absorb:
                return emit_event(ins);
            case IROpcode::Quantum: case IROpcode::Await: case IROpcode::Yield:
                return unsup("async/quantum construct '" + ir_opcode_name(ins.op) + "'");
            case IROpcode::Trunc: case IROpcode::ZExt: case IROpcode::SExt:
            case IROpcode::FPToI: case IROpcode::IToFP: case IROpcode::Bitcast:
                return unsup("conversion opcode '" + ir_opcode_name(ins.op) + "'");
            default:
                return unsup("opcode '" + ir_opcode_name(ins.op) + "'");
        }
    }

    // emit/absorb: synchronous dispatch through the xprt event
    // bus, matching the transpiler EventBus (handlers run in
    // registration order, before emit returns). The handler
    // function takes no arguments; xprt calls it as
    // handler(event, data), and the extra argument registers
    // are ignored by a zero-parameter callee on SysV/AAPCS64.
    bool emit_event(const IRInstr& ins) {
        if (ins.operands.empty())
            return unsup("event emit/absorb with no event name");
        Literal ev = parse_literal(ins.operands[0]);
        if (!ev.is_literal || ev.type.kind != Kind::Str)
            return unsup("event emit/absorb with a non-literal event name");
        std::string sym = e().intern_rodata(ev.s, true);
        e().lea_sym(7, sym);                 // rdi = event name
        if (ins.op == IROpcode::Absorb) {
            if (!cg.fns.count(ins.extra))
                return unsup("absorb handler '" + ins.extra + "' not found");
            e().lea_sym(6, mangle(ins.extra)); // rsi = handler
            e().externs.insert("xprt_absorb");
            e().call_sym("xprt_absorb");
        } else {
            std::string empty = e().intern_rodata("", true);
            e().lea_sym(6, empty);           // rsi = data ("")
            e().externs.insert("xprt_emit");
            e().call_sym("xprt_emit");
        }
        return true;
    }

    // Tuple / enum-variant construction: zeroed word block,
    // payload words copied in (agg/str cloned, closure retained).
    bool emit_spawn(const IRInstr& ins) {
        VType dt = operand_type(ins.dest);
        if (dt.kind != Kind::Agg)
            return unsup("construction of '" + ins.extra + "'");
        int tag = -1;
        std::vector<std::string> payload_types;
        if (ins.extra != "tuple") {
            size_t cc = ins.extra.rfind("::");
            if (cc == std::string::npos)
                return unsup("construction of '" + ins.extra + "'");
            AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, cc));
            std::string var = ins.extra.substr(cc + 2);
            if (!L.enm)
                return unsup("enum construction '" + ins.extra +
                             "' with no enum declaration in the module");
            for (size_t v = 0; v < L.enm->variants.size(); v++)
                if (L.enm->variants[v].name == var) {
                    tag = (int)v;
                    for (auto& pl : L.enm->variants[v].payload)
                        payload_types.push_back(param_type_name(pl));
                }
            if (tag < 0)
                return unsup("enum variant '" + ins.extra + "' not declared");
        } else {
            AggLayout L = agg_layout(cg.mod, dt.name);
            payload_types = L.args;
        }
        if (ins.operands.size() > 20)
            return unsup("construction with more than 20 payload values");
        for (size_t i = 0; i < ins.operands.size(); i++) {
            VType pt = i < payload_types.size()
                ? type_from_name(payload_types[i])
                : operand_type(ins.operands[i]);
            if (!pt.known()) pt = vt_int(64);
            if (!load_operand(ins.operands[i], pt)) return false;
            if (pt.kind == Kind::Float) stage_xmm0((int)i + 1);
            else {
                bool mv = pt.kind == Kind::Agg &&
                          move_eligible(ins.operands[i]);
                if (!mv && !copy_word_rax(pt)) return false;
                stage_rax((int)i + 1);
                if (mv) consume_move(ins.operands[i]);
            }
        }
        int words = agg_block_words(cg.mod, dt.name);
        e().mov_imm32(7, words * 8);
        e().externs.insert("xprt_env_alloc");
        e().call_sym("xprt_env_alloc");            // rax = block
        stage_rax(0);
        int base = tag >= 0 ? 1 : 0;
        if (tag >= 0) {
            e().mov_imm32(1, tag);
            e().load_slot(0, arg_temp(0));
            e().store_ptr_off(0, 0, 1);
        }
        for (size_t i = 0; i < ins.operands.size(); i++) {
            e().load_slot(1, arg_temp((int)i + 1));  // rcx = payload
            e().load_slot(0, arg_temp(0));
            e().store_ptr_off(0, (int32_t)(8 * (base + (int)i)), 1);
        }
        e().load_slot(0, arg_temp(0));
        return store_dest(ins.dest, dt);
    }

    // Field access. GEP dest is a field reference (slot holds
    // &field word); GEPAddr dest holds the field value itself
    // (aggregate method receiver / $collptr receiver).
    bool emit_gep(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("field access with no object");
        VType bt = operand_type(ins.operands[0]);
        if (bt.kind != Kind::Agg)
            return unsup("field access '." + ins.extra + "' on " + type_desc(bt));
        int idx = -1;
        std::string ft = agg_field_type(cg.mod, bt.name, ins.extra, &idx);
        if (idx < 0)
            return unsup("field '." + ins.extra + "' of '" + bt.name +
                         "' (no such field in the module declaration)");
        if (!load_operand(ins.operands[0], bt)) return false;
        // rax = aggregate block; field address = rax + idx*8.
        // Null aggregate (never assigned): panic, never segfault.
        e().test_rr(0, 0);
        std::string l_ok = unique_label("gep_ok");
        e().jcc_label(5, l_ok);
        {
            std::string msg = e().intern_rodata(
                "field access on an empty aggregate value", true);
            e().lea_sym(7, msg);
            e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
            e().mov_rr(7, 0);
            e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
            e().bytes({0x0F, 0x0B});
        }
        e().label(l_ok);
        if (idx > 0) e().alu_imm(0, 0, idx * 8);   // add rax, idx*8
        // GEP and GEPAddr both yield a field reference natively:
        // reads dereference to the field value (aggregate method
        // / $collptr receivers get the aggregate pointer), and a
        // null-aggregate write-back in $coll handling can store
        // the created container into the real field.
        field_refs.insert(reg_name(ins.dest));
        // store the address directly (store_dest would write
        // through the field reference we are creating)
        std::string n = reg_name(ins.dest);
        if (!slot.count(n)) return unsup("field reference with no storage");
        e().store_slot(slot[n], 0);
        return true;
    }

    // probe/diverge on an enum: compare tag, extract payload
    // binding (copied: agg/str cloned, closure retained).
    bool emit_enum_match(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("enum probe with no subject");
        size_t dot = ins.extra.rfind('.');
        if (dot == std::string::npos)
            return unsup("enum probe '" + ins.extra + "'");
        AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, dot));
        std::string var = ins.extra.substr(dot + 1);
        if (!L.enm)
            return unsup("enum probe '" + ins.extra +
                         "' with no enum declaration in the module");
        int tag = -1;
        std::vector<std::string> payload_types;
        for (size_t v = 0; v < L.enm->variants.size(); v++)
            if (L.enm->variants[v].name == var) {
                tag = (int)v;
                for (auto& pl : L.enm->variants[v].payload)
                    payload_types.push_back(param_type_name(pl));
            }
        if (tag < 0) return unsup("enum variant '" + ins.extra + "' not declared");
        VType st = operand_type(ins.operands[0]);
        if (!load_operand(ins.operands[0],
                          st.kind == Kind::Agg ? st : vt_int(64)))
            return false;
        stage_rax(0);                               // subject block
        e().test_rr(0, 0);
        std::string l_null = unique_label("enm_null");
        std::string l_done = unique_label("enm_done");
        e().jcc_label(4, l_null);                   // je: empty -> no match
        e().load_ptr(0, 0);                         // rax = tag
        e().alu_imm(7, 0, tag);                     // cmp rax, tag
        e().setcc(4, 0); e().movzx_byte(0);         // sete
        stage_rax(1);                               // match flag
        // Payload binding extraction, only on a tag match: the
        // payload word of a different variant has a different
        // type, so cloning it as this variant's payload would
        // dereference garbage (Result<Listener, MyErr> probing
        // Err first cloned the Listener block as an MyErr).
        std::string l_skip = unique_label("enm_skip");
        if (ins.operands.size() >= 3 && !ins.operands[1].empty()) {
            e().load_slot(0, arg_temp(1));
            e().test_rr(0, 0);
            e().jcc_label(4, l_skip);               // je: no match
            long idx = std::strtol(ins.operands[2].c_str(), nullptr, 10);
            VType pt = idx >= 0 && idx < (long)payload_types.size()
                ? type_from_name(payload_types[idx]) : vt_int(64);
            e().load_slot(0, arg_temp(0));
            e().load_ptr_off(0, 0, (int32_t)(8 * (1 + idx)));
            if (pt.kind == Kind::Float) e().movq_xmm_rax(0);
            else if (!copy_word_rax(pt)) return false;
            if (!store_dest(ins.operands[1], pt)) return false;
            e().label(l_skip);
        }
        e().load_slot(0, arg_temp(1));
        e().jmp_label(l_done);
        e().label(l_null);
        e().mov_imm32(0, 0);
        e().label(l_done);
        return store_dest(ins.dest, vt_simple(Kind::Bool));
    }

    // Closure value: a refcounted box {fn ptr, env ptr} plus a
    // refcounted env block holding the captures (both allocated
    // via xprt_env_alloc). Copies share the box (shared-box
    // capture semantics); captures are snapshot at creation and
    // retained into the env.
    bool emit_make_closure(const IRInstr& ins) {
        size_t n1 = ins.extra.find('\n');
        size_t n2 = n1 == std::string::npos ? n1 : ins.extra.find('\n', n1 + 1);
        if (n1 == std::string::npos)
            return unsup("closure with malformed MakeClosure metadata");
        std::string lifted = ins.extra.substr(0, n1);
        std::string ft = ins.extra.substr(n1 + 1,
            n2 == std::string::npos ? std::string::npos : n2 - n1 - 1);
        std::string caps_str = n2 == std::string::npos ? "" : ins.extra.substr(n2 + 1);
        auto caps = xphage::fntype::parse_captures(caps_str);
        if (caps.size() != ins.operands.size())
            return unsup("closure capture count mismatch");
        if (!cg.fns.count(lifted))
            return unsup("closure body '" + lifted + "' not found");
        for (size_t i = 0; i < caps.size(); i++) {
            VType ct = type_from_name(caps[i].second);
            if (!scalar_kind(ct.kind))
                return unsup("closure capturing a value of type '" + caps[i].second +
                             "' (native closures capture scalar/str/closure/aggregate values only)");
            if (!load_operand(ins.operands[i], ct)) return false;
            if (ct.kind == Kind::Float) stage_xmm0((int)i);
            else {
                // Captures snapshot: aggregates are copied (a
                // fresh single-use temp moves instead).
                bool mv = ct.kind == Kind::Agg &&
                          move_eligible(ins.operands[i]);
                if (ct.kind == Kind::Agg && !mv &&
                    !clone_agg_rax(ct.name))
                    return false;
                stage_rax((int)i);
                if (mv) consume_move(ins.operands[i]);
            }
        }
        // Copy str/closure captures into the env (str snapshot:
        // the clone is stored back to the staging temp).
        for (size_t i = 0; i < caps.size(); i++) {
            VType ct = type_from_name(caps[i].second);
            if (!owned_kind(ct.kind)) continue;
            e().load_slot(0, arg_temp((int)i));
            copy_in_rax(ct.kind);
            e().store_slot(arg_temp((int)i), 0);
        }
        // env = xprt_env_alloc(8*ncaptures)
        e().mov_imm32(7, (int32_t)(8 * caps.size()));
        e().externs.insert("xprt_env_alloc");
        e().call_sym("xprt_env_alloc");                    // rax = env
        stage_rax(29);
        for (size_t i = 0; i < caps.size(); i++) {
            e().load_slot(1, arg_temp((int)i));            // rcx = capture
            e().load_slot(0, arg_temp(29));
            e().store_ptr_off(0, (int32_t)(8 * i), 1);
        }
        // box = xprt_env_alloc(16)  {fn, env}
        e().mov_imm32(7, 16);
        e().call_sym("xprt_env_alloc");                    // rax = box
        stage_rax(30);
        e().lea_sym(1, mangle(lifted));                    // rcx = fn ptr
        e().load_slot(0, arg_temp(30));
        e().store_ptr_off(0, 0, 1);                        // box[0] = fn
        e().load_slot(1, arg_temp(29));                    // rcx = env
        e().load_slot(0, arg_temp(30));
        e().store_ptr_off(0, 8, 1);                        // box[1] = env
        e().load_slot(0, arg_temp(30));                    // rax = box
        return store_dest(ins.dest, vt_closure(ft));
    }
    bool emit_call_closure(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("closure call with no callee");
        std::vector<std::string> ps; std::string r;
        if (!xphage::fntype::split_fn_type(ins.extra, ps, r))
            return unsup("call through a value of non-function type '" + ins.extra + "'");
        if (ins.operands.size() - 1 != ps.size())
            return unsup("closure call arity mismatch");
        std::vector<VType> arg_types;
        arg_types.push_back(vt_simple(Kind::Ptr)); // env
        std::vector<char> ps_ref;
        for (auto& pt : ps) {
            ps_ref.push_back(pt.compare(0, 4, "ref ") == 0 ? 1
                             : pt.compare(0, 8, "mut_ref ") == 0 ? 2 : 0);
            VType vt = type_from_name(pt);
            if (!scalar_kind(vt.kind))
                return unsup("closure parameter of type '" + pt +
                             "' (native closures take scalar/str/closure/aggregate parameters only)");
            arg_types.push_back(ps_ref.back() ? vt_int(64) : vt);
        }
        VType rt = type_from_name(r.empty() ? "void" : r);
        if (rt.kind != Kind::Void && !scalar_kind(rt.kind))
            return unsup("closure returning '" + r +
                         "' (native closures return scalar/str/closure/aggregate values only)");
        // callee box, empty guard, fn/env extraction
        if (!load_operand(ins.operands[0], vt_closure(ins.extra))) return false;
        stage_rax(29);                                     // box
        e().test_rr(0, 0);
        std::string l_ok = unique_label("clo_ok");
        e().jcc_label(5, l_ok);                            // jne ok
        {
            std::string msg = e().intern_rodata(
                "called an empty closure (it was never assigned a value)", true);
            e().lea_sym(7, msg);
            e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
            e().mov_rr(7, 0);
            e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
            e().bytes({0x0F, 0x0B});
        }
        e().label(l_ok);
        e().load_slot(0, arg_temp(29));
        e().load_ptr_off(1, 0, 8);                         // rcx = env
        e().store_slot(arg_temp(0), 1);
        e().load_ptr_off(1, 0, 0);                         // rcx = fn ptr
        e().store_slot(arg_temp(30), 1);
        for (size_t i = 0; i < ps.size(); i++) {
            VType vt = type_from_name(ps[i]);
            if (ps_ref[i]) {
                if (!stage_ref_arg(ins.operands[i + 1], vt, (int)i + 1))
                    return false;
                continue;
            }
            if (!load_operand(ins.operands[i + 1], vt)) return false;
            if (vt.kind == Kind::Float) stage_xmm0((int)i + 1);
            else stage_rax((int)i + 1);
        }
        if (!emit_call_staged("", arg_types, false, 30)) return false;
        if (!ins.dest.empty()) {
            if (rt.kind == Kind::Int) e().extend_rax(rt.width, rt.uns);
            if (rt.kind == Kind::Bool) e().alu_imm(4, 0, 1);
            if (rt.kind == Kind::Void) e().mov_imm32(0, 0);
            return store_dest(ins.dest, rt.known() ? rt : vt_int(64), false, owned_kind(rt.kind));
        }
        return true;
    }

    bool emit_ret(const IRInstr& ins) {
        VType ret = sig.ret;
        if (ins.operands.empty() || ins.operands[0] == "void") {
            // Bare `return` in a value pulse returns the type's
            // default: 0, "", or a zeroed aggregate block. (The
            // aggregate/str cases used to return a null word,
            // which panicked as an empty aggregate at the caller.)
            if (ret.kind == Kind::Agg) {
                int words = agg_block_words(cg.mod, ret.name);
                e().mov_imm32(7, words * 8);
                e().externs.insert("xprt_env_alloc");
                e().call_sym("xprt_env_alloc");   // rax = zeroed block
                stage_rax(31);
                release_all_owned_slots();
                release_lit_temps();
                e().load_slot(0, arg_temp(31));
            } else if (ret.kind == Kind::Str) {
                std::string empty = e().intern_rodata("", true);
                e().lea_sym(7, empty);
                e().externs.insert("xprt_str_new");
                e().call_sym("xprt_str_new");
                stage_rax(31);
                release_all_owned_slots();
                release_lit_temps();
                e().load_slot(0, arg_temp(31));
            } else {
                release_all_owned_slots();
                release_lit_temps();
                if (fn.name == "main" || ret.kind == Kind::Int ||
                    ret.kind == Kind::Bool || ret.kind == Kind::Char)
                    e().mov_imm32(0, 0);
                if (ret.kind == Kind::Float) {
                    e().mov_imm32(0, 0);
                    stage_rax(31);
                    e().movsd_load_slot(0, arg_temp(31));
                }
            }
            emit_epilogue();
            return true;
        }
        VType want = ret.known() && ret.kind != Kind::Void ? ret : operand_type(ins.operands[0]);
        if (fn.name == "main") want = vt_int(32);
        if (!load_operand(ins.operands[0], want)) return false;
        if (want.kind == Kind::Float) {
            stage_xmm0(31);
            release_all_owned_slots();
            e().movsd_load_slot(0, arg_temp(31));
        } else {
            // The returned str/closure carries one owned word to
            // the caller (str cloned, closure retained) before
            // frame slots release.
            if (owned_kind(want.kind)) copy_in_rax(want.kind);
            bool mv = want.kind == Kind::Agg &&
                      move_eligible(ins.operands[0]);
            if (want.kind == Kind::Agg && !mv &&
                !clone_agg_rax(want.name))
                return false;
            stage_rax(31);
            if (mv) consume_move(ins.operands[0]);
            release_all_owned_slots();
            release_lit_temps();
            e().load_slot(0, arg_temp(31));
        }
        emit_epilogue();
        return true;
    }

    bool emit_beam(const IRInstr& ins) {
        if (ins.operands.size() != 1) return unsup("beam with bad operands");
        VType t = operand_type(ins.operands[0]);
        if (t.kind == Kind::Unsupported) return unsup("beam of " + t.name);
        if (!t.known()) return unsup("beam of value '" + ins.operands[0] +
                                     "' whose type cannot be inferred");
        std::string sym;
        VType argt = t;
        switch (t.kind) {
            case Kind::Str: sym = "xprt_beam_str"; break;
            case Kind::Float: sym = "xprt_beam_float"; break;
            case Kind::Bool: sym = "xprt_beam_bool"; argt = vt_int(32); break;
            case Kind::Char: sym = "xprt_beam_char"; argt = vt_int(32); break;
            case Kind::Int:
                sym = (t.uns && t.width == 64) ? "xprt_beam_uint" : "xprt_beam_int";
                argt = vt_int(64);
                break;
            default: return unsup("beam of " + type_desc(t));
        }
        return emit_call(sym, {{ins.operands[0], argt}}, false);
    }

    // dst += src in place; a literal src appends from rodata
    // (xprt_str_append_cstr) with no temporary XpStr allocation.
    bool emit_str_append_store(const std::string& src,
                               const std::string& dst) {
        Literal lit = parse_literal(src);
        if (lit.is_literal && lit.type.kind == Kind::Str &&
            lit.s.find('\0') == std::string::npos) {
            if (!load_operand(dst, vt_simple(Kind::Str))) return false;
            stage_rax(0);
            std::string sym = e().intern_rodata(lit.s, true);
            e().lea_sym(0, sym);
            stage_rax(1);
            e().mov_imm64(0, (uint64_t)lit.s.size());
            stage_rax(2);
            if (!call_runtime("xprt_str_append_cstr",
                              {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
            return store_dest(dst, vt_simple(Kind::Str), true);
        }
        if (!load_operand(src, vt_simple(Kind::Str))) return false;
        stage_rax(1);
        if (!load_operand(dst, vt_simple(Kind::Str))) return false;
        stage_rax(0);
        if (!call_runtime("xprt_str_append_assign",
                          {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
            return false;
        return store_dest(dst, vt_simple(Kind::Str), true);
    }
    bool emit_store(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("store with bad operands");
        const std::string& src = ins.operands[0];
        const std::string& dst = ins.operands[1];
        VType dt = operand_type(dst);
        if (dt.kind == Kind::Unsupported) return unsup("store to " + dt.name);
        std::string op = ins.extra;
        if (op == "str_append") {
            // s += rhs / s = s + rhs (ir_lower): append in place
            // on the slot's own buffer (amortized growth); the
            // slot keeps owning the same word, stored plainly.
            return emit_str_append_store(src, dst);
        }
        bool compound = op == "+=" || op == "-=" || op == "*=" || op == "/=" ||
                        op == "%=" || op == "&=" || op == "|=" || op == "^=" ||
                        op == "<<=" || op == ">>=";
        if (!compound) {
            // plain store; extra is "=" or the variable/field name
            if (!dt.known()) dt = operand_type(src);
            if (!dt.known()) return unsup("store to '" + dst + "' of unknown type");
            // `self = value`: dst is the receiver place. The
            // caller's block keeps its identity and takes a deep
            // copy of the value; writing the receiver's own slot
            // instead silently left the caller unchanged.
            if (dst == "%self" && dt.kind == Kind::Agg) {
                if (!load_operand(src, dt)) return false;
                stage_rax(0);
                if (!load_operand(dst, dt)) return false;
                stage_rax(1);
                e().load_slot(7, arg_temp(1));       // rdi = dst block
                e().load_slot(6, arg_temp(0));       // rsi = src
                std::string rsym = e().intern_rodata(
                    agg_descriptor(cg.mod, dt.name), true);
                e().lea_sym(2, rsym);                // rdx = desc
                e().externs.insert("xprt_agg_assign");
                e().call_sym("xprt_agg_assign");
                return true;
            }
            // destination may be a pointer register (AddrOf result)
            VType dst_reg_type = is_reg(dst) ? operand_type(dst) : VType{};
            (void)dst_reg_type;
            if (!load_operand(src, dt)) return false;
            // Assignment copies aggregates (value semantics):
            // q = p then q.x = 9 leaves p unchanged. A fresh
            // single-use temp moves instead of cloning (Phase 5
            // move elision): it has no other observer.
            bool mv = dt.kind == Kind::Agg && move_eligible(src);
            // Store into storage outside the capsule (outer
            // slot/global, or a field whose object may be
            // outer): the copy allocates on the heap.
            bool heap_copy = !mv &&
                (slot_outside_capsule(reg_name(dst)) ||
                 (!capsule_slots_.empty() &&
                  field_refs.count(reg_name(dst))));
            if (heap_copy) heap_push_rax();
            if (dt.kind == Kind::Agg && !mv && !clone_agg_rax(dt.name))
                return false;
            if (!store_dest(dst, dt)) return false;
            if (heap_copy) heap_pop_rax();
            if (mv) consume_move(src);
            return true;
        }
        // compound: dst = dst <op> src, computed in ins.ty if given
        VType ct = !ins.ty.empty() ? type_from_name(ins.ty) : dt;
        if (!ct.known()) ct = operand_type(src);
        if (ct.kind == Kind::Str && op == "+=")
            return emit_str_append_store(src, dst);
        IRInstr fake;
        fake.dest = dst;
        fake.operands = {dst, src};
        fake.ty = ins.ty;
        if (op == "+=") { fake.op = IROpcode::Add; fake.extra = "+"; }
        else if (op == "-=") { fake.op = IROpcode::Sub; fake.extra = "-"; }
        else if (op == "*=") { fake.op = IROpcode::Mul; fake.extra = "*"; }
        else if (op == "/=") { fake.op = IROpcode::Div; fake.extra = "/"; }
        else if (op == "%=") { fake.op = IROpcode::Mod; fake.extra = "%"; }
        else { fake.op = IROpcode::Add; fake.extra = op.substr(0, op.size() - 1); }
        return emit_arith(fake);
    }

    bool emit_arith(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("arithmetic with bad operands");
        std::string op = ins.extra;
        // bitwise/shift ops are encoded as Add with operator in extra
        bool bitwise = op == "&" || op == "|" || op == "^" || op == "<<" || op == ">>";
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        VType rt = operand_type(ins.dest);
        if (!ins.ty.empty()) rt = type_from_name(ins.ty);
        // string concatenation
        if (ins.op == IROpcode::Add && op == "+" &&
            (a.kind == Kind::Str || b.kind == Kind::Str || rt.kind == Kind::Str)) {
            if (!load_operand(ins.operands[0], vt_simple(Kind::Str))) return false;
            stage_rax(0);
            if (!load_operand(ins.operands[1], vt_simple(Kind::Str))) return false;
            stage_rax(1);
            if (!call_runtime("xprt_str_concat", {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
                return false;
            return store_dest(ins.dest, vt_simple(Kind::Str), false, true);
        }
        bool is_float = !bitwise &&
            (a.kind == Kind::Float || b.kind == Kind::Float || rt.kind == Kind::Float);
        if (is_float) {
            VType ft = rt.kind == Kind::Float ? rt : vt_float(a.f32 || b.f32);
            if (ins.op == IROpcode::Mod) {
                // fmod via libm (transpiler rejects float % in C++;
                // native defines it as fmod — noted limitation)
                if (!load_operand(ins.operands[0], ft)) return false;
                stage_xmm0(0);
                if (!load_operand(ins.operands[1], ft)) return false;
                stage_xmm0(1);
                if (!call_runtime("fmod", {vt_float(), vt_float()})) return false;
                if (ft.f32) { e().cvtsd2ss_xmm0(); e().cvtss2sd_xmm0(); }
                return store_dest(ins.dest, ft);
            }
            if (!load_operand(ins.operands[0], ft)) return false;
            stage_xmm0(0);
            if (!load_operand(ins.operands[1], ft)) return false;
            e().movsd_rr(1, 0);                    // xmm1 = rhs
            e().movsd_load_slot(0, arg_temp(0));   // xmm0 = lhs
            uint8_t opc = ins.op == IROpcode::Add ? 0x58
                        : ins.op == IROpcode::Sub ? 0x5C
                        : ins.op == IROpcode::Mul ? 0x59 : 0x5E;
            e().sse_rr(opc, 0, 1);
            if (ft.f32) { e().cvtsd2ss_xmm0(); e().cvtss2sd_xmm0(); }
            return store_dest(ins.dest, ft);
        }
        // integer path
        VType it = rt.kind == Kind::Int ? rt
                 : a.kind == Kind::Int ? a
                 : b.kind == Kind::Int ? b : vt_int(64);
        if (rt.kind == Kind::Char) it = vt_int(64);
        {
            // Immediate rhs: one instruction, no staging round
            // trip. Div/mod by a constant use magic multiplication
            // (signed 64-bit; 0 and -1 keep the hardware path so
            // the panic contract is unchanged).
            Literal rb = parse_literal(ins.operands[1]);
            bool imm = rb.is_literal && rb.type.kind == Kind::Int;
            VType store_t0 = rt.known() ? rt : it;
            if (imm && (ins.op == IROpcode::Div || ins.op == IROpcode::Mod) &&
                it.width == 64 && !it.uns && rb.i != 0 && rb.i != 1 &&
                rb.i != -1) {
                if (!load_operand(ins.operands[0], it)) return false;
                e().mov_rr(6, 0);                  // rsi = n
                DivMagic mg = div_magic_for(rb.i);
                e().mov_imm64(1, (uint64_t)mg.m);  // rcx = M
                e().imul_r(1);                     // rdx:rax = n*M
                e().mov_rr(0, 2);                  // rax = mulhi
                if (rb.i > 0 && mg.m < 0) e().alu_rr(0, 0, 6);
                if (rb.i < 0 && mg.m > 0) e().alu_rr(5, 0, 6);
                if (mg.s > 0) e().shift_imm(7, 0, mg.s); // sar
                e().mov_rr(1, 0);
                e().shift_imm(5, 1, 63);           // sign correction
                e().alu_rr(0, 0, 1);               // q
                if (ins.op == IROpcode::Mod) {
                    e().mov_rr(1, 0);              // rcx = q
                    if (rb.i >= INT32_MIN && rb.i <= INT32_MAX)
                        e().imul_imm(1, 1, (int32_t)rb.i);
                    else {
                        e().mov_imm64(2, (uint64_t)rb.i);
                        e().imul_rr(1, 2);
                    }
                    e().mov_rr(0, 6);              // rax = n
                    e().alu_rr(5, 0, 1);           // r = n - q*d
                }
                return store_dest(ins.dest, store_t0);
            }
            if (imm && rb.i >= INT32_MIN && rb.i <= INT32_MAX &&
                (ins.op == IROpcode::Add || ins.op == IROpcode::Sub ||
                 ins.op == IROpcode::Mul || bitwise)) {
                if (!load_operand(ins.operands[0], it)) return false;
                int32_t v = (int32_t)rb.i;
                if (bitwise) {
                    if (op == "&") e().alu_imm(4, 0, v);
                    else if (op == "|") e().alu_imm(1, 0, v);
                    else if (op == "^") e().alu_imm(6, 0, v);
                    else {
                        int cnt = (int)(rb.i & (it.width < 64
                                                    ? it.width - 1 : 63));
                        e().shift_imm(op == "<<" ? 4
                                      : (it.uns ? 5 : 7), 0, cnt);
                    }
                } else if (ins.op == IROpcode::Add) e().alu_imm(0, 0, v);
                else if (ins.op == IROpcode::Sub) e().alu_imm(5, 0, v);
                else e().imul_imm(0, 0, v);
                if (store_t0.kind == Kind::Int)
                    e().extend_rax(store_t0.width, store_t0.uns);
                return store_dest(ins.dest, store_t0);
            }
        }
        if (!load_operand(ins.operands[0], it)) return false;
        stage_rax(0);
        if (!load_operand(ins.operands[1], it)) return false;
        e().mov_rr(1, 0);                          // rcx = rhs
        e().load_slot(0, arg_temp(0));             // rax = lhs
        if (bitwise) {
            if (op == "&") e().alu_rr(4, 0, 1);
            else if (op == "|") e().alu_rr(1, 0, 1);
            else if (op == "^") e().alu_rr(6, 0, 1);
            else if (op == "<<" || op == ">>") {
                // sized shifts mask the count to the type width
                if (it.width < 64) e().alu_imm(4, 1, it.width - 1); // and rcx, width-1
                e().shift_cl(op == "<<" ? 4 : (it.uns ? 5 : 7), 0);
            }
        } else if (ins.op == IROpcode::Add) e().alu_rr(0, 0, 1);
        else if (ins.op == IROpcode::Sub) e().alu_rr(5, 0, 1);
        else if (ins.op == IROpcode::Mul) {
            if (it.uns && it.width == 64) { e().rex(true,0,1); e().b(0xF7); e().b(0xE1); } // mul rcx
            else e().imul_rr(0, 1);
        } else if (ins.op == IROpcode::Div || ins.op == IROpcode::Mod) {
            // Division by zero: language panics (exit 101) rather than SIGFPE.
            // INT_MIN / -1 also panics instead of trapping.
            std::string l_ok = unique_label("div_ok");
            std::string l_panic = unique_label("div_zero");
            std::string l_overflow = unique_label("div_overflow");
            e().test_rr(1, 1);
            e().jcc_label(4, l_panic);             // je
            if (!it.uns) {
                std::string l_notmin = unique_label("div_notmin");
                e().alu_imm(7, 1, -1);             // cmp rcx,-1 (flags only; rcx unchanged? cmp is fine)
                e().jcc_label(5, l_notmin);        // jne
                // rhs == -1: check lhs == INT64_MIN (width-aware below via extend)
                e().mov_rr(2, 0);
                uint64_t minv = it.width == 64 ? 0x8000000000000000ULL
                              : (uint64_t)(-(1LL << (it.width - 1)));
                e().mov_imm64(0, minv);
                e().alu_rr(7, 2, 0);               // cmp rdx, rax(min)
                e().mov_rr(0, 2);                  // restore lhs
                e().jcc_label(4, l_overflow);      // je -> overflow panic
                e().label(l_notmin);
            }
            e().jmp_label(l_ok);
            e().label(l_panic);
            {
                std::string msg = e().intern_rodata("division by zero", true);
                e().lea_sym(7, msg);
                e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
                e().mov_rr(7, 0);
                e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
                e().bytes({0x0F, 0x0B});
            }
            e().label(l_overflow);
            {
                std::string msg = e().intern_rodata("division overflow", true);
                e().lea_sym(7, msg);
                e().externs.insert("xprt_str_new"); e().call_sym("xprt_str_new");
                e().mov_rr(7, 0);
                e().externs.insert("xprt_panic"); e().call_sym("xprt_panic");
                e().bytes({0x0F, 0x0B});
            }
            e().label(l_ok);
            if (it.uns) { e().mov_imm32(2, 0); e().div_r(1); }  // xor edx; div rcx
            else { e().cqo(); e().idiv_r(1); }
            if (ins.op == IROpcode::Mod) e().mov_rr(0, 2);      // remainder in rdx
        }
        VType store_t = rt.known() ? rt : it;
        if (store_t.kind == Kind::Int) e().extend_rax(store_t.width, store_t.uns);
        return store_dest(ins.dest, store_t);
    }

    bool emit_compare(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("comparison with bad operands");
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        if (a.kind == Kind::Agg || b.kind == Kind::Agg) {
            VType at = a.kind == Kind::Agg ? a : b;
            if (!load_operand(ins.operands[0], at)) return false;
            stage_rax(0);
            if (!load_operand(ins.operands[1], at)) return false;
            stage_rax(1);
            e().load_slot(7, arg_temp(0));           // rdi = lhs
            e().load_slot(6, arg_temp(1));           // rsi = rhs
            std::string rsym = e().intern_rodata(
                agg_descriptor(cg.mod, at.name), true);
            e().lea_sym(2, rsym);                    // rdx = desc
            bool eq_op = ins.op == IROpcode::Eq || ins.op == IROpcode::Ne;
            std::string sym = eq_op ? "xprt_agg_eq" : "xprt_agg_cmp";
            e().externs.insert(sym);
            e().call_sym(sym);
            e().extend_rax(32, false);
            if (eq_op) {
                if (ins.op == IROpcode::Ne) e().alu_imm(6, 0, 1);
            } else {
                e().alu_imm(7, 0, 0); // cmp rax,0
                int cc = ins.op == IROpcode::Lt ? 12 : ins.op == IROpcode::Le ? 14
                       : ins.op == IROpcode::Gt ? 15 : 13;
                e().setcc(cc, 0); e().movzx_byte(0);
            }
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        // string comparison via xprt_str_cmp
        if (a.kind == Kind::Str || b.kind == Kind::Str) {
            // probe patterns carry the literal unquoted (diverge "b" -> operand b)
            auto norm = [](const std::string& o) {
                if (!o.empty() && o[0] != '%' && !parse_literal(o).is_literal)
                    return std::string("std::string(\"") + o + "\")";
                return o;
            };
            std::string lhs = norm(ins.operands[0]);
            std::string rhs = norm(ins.operands[1]);
            if (!load_operand(lhs, vt_simple(Kind::Str))) return false;
            stage_rax(0);
            if (!load_operand(rhs, vt_simple(Kind::Str))) return false;
            stage_rax(1);
            if (!call_runtime("xprt_str_cmp", {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
                return false;
            e().extend_rax(32, false); // int return: sign-extend eax
            e().alu_imm(7, 0, 0); // cmp rax,0
            int cc = ins.op == IROpcode::Eq ? 4 : ins.op == IROpcode::Ne ? 5
                   : ins.op == IROpcode::Lt ? 12 : ins.op == IROpcode::Le ? 14
                   : ins.op == IROpcode::Gt ? 15 : 13;
            e().setcc(cc, 0); e().movzx_byte(0);
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        bool is_float = a.kind == Kind::Float || b.kind == Kind::Float;
        if (is_float) {
            VType ft = vt_float(a.f32 || b.f32);
            if (!load_operand(ins.operands[0], ft)) return false;
            stage_xmm0(0);
            if (!load_operand(ins.operands[1], ft)) return false;
            e().movsd_rr(1, 0);
            e().movsd_load_slot(0, arg_temp(0));
            e().comisd(0, 1); // flags like unsigned compare; NaN sets PF+CF+ZF
            // Eq: sete AND not PF; Ne: setne OR PF; ordered: ja/jb family
            // (CF/ZF from comisd: a<b CF=1; a>b CF=0,ZF=0; equal ZF=1; NaN ZF=PF=CF=1)
            if (ins.op == IROpcode::Eq) {
                e().setcc(4, 0); e().movzx_byte(0);       // sete
                e().setcc(11, 1);                          // setnp cl
                e().bytes({0x0F, 0xB6, 0xC9});             // movzx ecx, cl
                e().alu_rr(4, 0, 1);                       // and
            } else if (ins.op == IROpcode::Ne) {
                e().setcc(5, 0); e().movzx_byte(0);       // setne
                e().setcc(10, 1);                          // setp cl
                e().bytes({0x0F, 0xB6, 0xC9});
                e().alu_rr(1, 0, 1);                       // or
            } else {
                int cc = ins.op == IROpcode::Lt ? 2   // jb
                       : ins.op == IROpcode::Le ? 6   // jbe (but NaN: CF=ZF=1 -> true; fix below)
                       : ins.op == IROpcode::Gt ? 7   // ja
                       : 3;                            // jae (NaN -> true; fix below)
                e().setcc(cc, 0); e().movzx_byte(0);
                if (ins.op == IROpcode::Lt || ins.op == IROpcode::Le || ins.op == IROpcode::Ge) {
                    e().setcc(11, 1);                      // setnp cl
                    e().bytes({0x0F, 0xB6, 0xC9});
                    e().alu_rr(4, 0, 1);
                }
            }
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        VType it = a.kind == Kind::Int ? a : b.kind == Kind::Int ? b : vt_int(64);
        if (!load_operand(ins.operands[0], it)) return false;
        stage_rax(0);
        if (!load_operand(ins.operands[1], it)) return false;
        e().mov_rr(1, 0);
        e().load_slot(0, arg_temp(0));
        e().alu_rr(7, 0, 1); // cmp rax, rcx
        int cc;
        if (it.uns) {
            cc = ins.op == IROpcode::Eq ? 4 : ins.op == IROpcode::Ne ? 5
               : ins.op == IROpcode::Lt ? 2 : ins.op == IROpcode::Le ? 6
               : ins.op == IROpcode::Gt ? 7 : 3;
        } else {
            cc = ins.op == IROpcode::Eq ? 4 : ins.op == IROpcode::Ne ? 5
               : ins.op == IROpcode::Lt ? 12 : ins.op == IROpcode::Le ? 14
               : ins.op == IROpcode::Gt ? 15 : 13;
        }
        e().setcc(cc, 0); e().movzx_byte(0);
        return store_dest(ins.dest, vt_simple(Kind::Bool));
    }


    // Vec/Map/Set method ($coll:/$collptr:) via xprt containers.
    // Elements/values are copied in (agg clone, str/closure
    // retain); a null receiver (uninitialised aggregate field,
    // which other backends default-construct) is created empty
    // and written back to the receiver slot/field.
    bool emit_coll(const IRInstr& ins) {
        std::string method = ins.extra.substr(ins.extra.find(':') + 1);
        if (ins.operands.empty()) return unsup("collection method with no receiver");
        VType rt = operand_type(ins.operands[0]);
        if (rt.kind != Kind::Agg)
            return unsup("collection method '" + method + "' on " + type_desc(rt));
        AggLayout L = agg_layout(cg.mod, rt.name);
        if (L.kind != "Vec" && L.kind != "Map" && L.kind != "Set")
            return unsup("collection method '" + method + "' on '" + rt.name + "'");
        // argument types by method shape
        std::vector<VType> arg_types;
        auto elem_t = [&] { return L.args.empty() ? vt_int(64)
                                                  : type_from_name(L.args[0]); };
        auto val_t = [&] { return L.args.size() < 2 ? vt_int(64)
                                                    : type_from_name(L.args[1]); };
        bool copy_arg2 = false; // element/value copied into container
        if (method == "push" || method == "add") {
            arg_types = {elem_t()}; copy_arg2 = true;
        } else if (method == "get" || method == "at" ||
                   method == "get_unchecked" || method == "at_unchecked" ||
                   method == "remove_at") {
            arg_types = {L.kind == "Map" ? elem_t() : vt_int(64)};
        } else if (method == "set") {
            arg_types = L.kind == "Map" ? std::vector<VType>{elem_t(), val_t()}
                                        : std::vector<VType>{vt_int(64), elem_t()};
            copy_arg2 = true;
        } else if (method == "get_or") {
            arg_types = {elem_t(), val_t()}; copy_arg2 = true;
        } else if (method == "has" || method == "remove") {
            arg_types = {elem_t()};
        } else if (method == "reserve") {
            arg_types = {vt_int(64)};
        }
        if (ins.operands.size() - 1 != arg_types.size() &&
            !(method == "len" || method == "size" || method == "pop" ||
              method == "clear" || method == "is_empty" ||
              method == "first" || method == "last" ||
              method == "keys" || method == "values" || method == "to_vec"))
            return unsup("collection method '" + method + "' with " +
                         std::to_string(ins.operands.size() - 1) + " arguments");
        // receiver, null-ensured
        if (!load_operand(ins.operands[0], rt)) return false;
        e().test_rr(0, 0);
        std::string l_ok = unique_label("coll_ok");
        std::string l_ready = unique_label("coll_ready");
        e().jcc_label(5, l_ok);
        if (!clone_agg_rax(rt.name)) return false;   // empty shape
        stage_rax(20);
        if (is_reg(ins.operands[0])) {
            e().load_slot(0, arg_temp(20));
            if (!store_dest(ins.operands[0], rt)) return false;
        }
        e().jmp_label(l_ready);
        e().label(l_ok);
        stage_rax(20);
        e().label(l_ready);
        // stage arguments into temps 21..
        for (size_t i = 0; i < arg_types.size(); i++) {
            VType at = arg_types[i];
            if (!load_operand(ins.operands[i + 1], at)) return false;
            if (at.kind == Kind::Float) stage_xmm0(21 + (int)i);
            else {
                // Copied into the container: push/add element,
                // set value AND (for Map) set key — a str/agg key
                // stored without retain/clone was freed with the
                // first map copy while a keys() vec still aliased
                // it (double release). Lookup keys (get/has/
                // remove/get_or) are not stored, so not copied.
                bool is_value = copy_arg2 &&
                    ((method == "push" || method == "add") ||
                     (method == "set" && (i == 1 || L.kind == "Map")) ||
                     (method == "get_or" && i == 1));
                bool mv = is_value && at.kind == Kind::Agg &&
                          move_eligible(ins.operands[i + 1]);
                bool heap_copy = is_value && !mv &&
                    slot_outside_capsule(
                        reg_name(ins.operands[0]));
                if (heap_copy) heap_push_rax();
                if (is_value && !mv && !copy_word_rax(at)) return false;
                if (heap_copy) heap_pop_rax();
                stage_rax(21 + (int)i);
                if (mv) consume_move(ins.operands[i + 1]);
            }
        }
        if (L.kind == "Vec" &&
            (method == "push" || method == "get" || method == "at" ||
             method == "get_unchecked" || method == "at_unchecked" ||
             method == "len" || method == "size" || method == "is_empty")) {
            // Inline Vec hot paths (the runtime call per element
            // dominated vec_push): push stores directly when
            // len < cap and falls back to xprt_vec_push to grow;
            // get bounds-checks inline with the shared panic.
            VType dest_t2 = call_ret_type(ins);
            if (method == "len" || method == "size" ||
                method == "is_empty") {
                e().load_slot(0, arg_temp(20));
                e().load_ptr_off(0, 0, 8);       // len
                if (method == "is_empty") {
                    e().test_rr(0, 0); e().setcc(4, 0); e().movzx_byte(0);
                }
            } else if (method == "get" || method == "at" ||
                       method == "get_unchecked" ||
                       method == "at_unchecked") {
                // get_unchecked: the middle-end proof pass
                // (Lysogen Phase 5) proved 0 <= idx < len here,
                // so the compare/branch/panic are eliminated.
                bool unchecked = method == "get_unchecked" ||
                                 method == "at_unchecked";
                std::string l_panic = unique_label("vec_get_oob");
                std::string l_done = unique_label("vec_get_done");
                e().load_slot(1, arg_temp(20));  // rcx = vec
                e().load_slot(2, arg_temp(21));  // rdx = idx
                if (!unchecked) {
                    e().load_ptr_off(0, 1, 8);   // rax = len
                    e().alu_rr(7, 2, 0);         // cmp rdx, rax
                    e().jcc_label(3, l_panic);   // jae (catches < 0)
                }
                e().load_ptr_off(0, 1, 0);       // rax = data
                e().load_indexed(0, 0, 2);       // rax = data[idx]
                if (!unchecked) {
                    e().jmp_label(l_done);
                    e().label(l_panic);
                    emit_panic_msg("Vec.get: index out of range");
                    e().label(l_done);
                }
            } else { // push
                std::string l_slow = unique_label("vec_push_slow");
                std::string l_done = unique_label("vec_push_done");
                e().load_slot(1, arg_temp(20));  // rcx = vec
                e().load_ptr_off(0, 1, 8);       // rax = len
                e().load_ptr_off(2, 1, 16);      // rdx = cap
                e().alu_rr(7, 0, 2);             // cmp rax, rdx
                e().jcc_label(3, l_slow);        // jae: grow
                e().load_ptr_off(6, 1, 0);       // rsi = data
                e().load_slot(7, arg_temp(21));  // rdi = value
                e().store_indexed(6, 0, 7);      // data[len] = value
                e().alu_imm(0, 0, 1);            // len++
                e().store_ptr_off(1, 8, 0);
                e().jmp_label(l_done);
                e().label(l_slow);
                e().load_slot(0, arg_temp(20)); stage_rax(0);
                e().load_slot(0, arg_temp(21)); stage_rax(1);
                if (!call_runtime("xprt_vec_push",
                                  {vt_int(64), vt_int(64)}))
                    return false;
                e().label(l_done);
                e().mov_imm32(0, 0);
            }
            if (!ins.dest.empty()) {
                VType st = dest_t2.known() ? dest_t2 : vt_int(64);
                if (st.kind == Kind::Float) e().movq_xmm_rax(0);
                return store_dest(ins.dest, st);
            }
            return true;
        }
        // move receiver+args to call staging temps 0..
        e().load_slot(0, arg_temp(20)); stage_rax(0);
        for (size_t i = 0; i < arg_types.size(); i++) {
            e().load_slot(0, arg_temp(21 + (int)i));
            stage_rax(1 + (int)i);
        }
        std::vector<VType> call_types(arg_types.size() + 1, vt_int(64));
        VType dest_t = call_ret_type(ins);
        std::string sym;
        bool void_result = false;
        bool returns_arg = false; // set returns the stored value
        if (L.kind == "Vec") {
            if (method == "push") { sym = "xprt_vec_push"; void_result = true; }
            else if (method == "get" || method == "at") sym = "xprt_vec_get";
            else if (method == "set") { sym = "xprt_vec_set"; returns_arg = true; }
            else if (method == "len" || method == "size") sym = "xprt_vec_len";
            else if (method == "pop") sym = "xprt_vec_pop";
            else if (method == "clear") { sym = "xprt_vec_clear"; void_result = true; }
            else if (method == "reserve") { sym = "xprt_vec_reserve"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_vec_len";
            else if (method == "remove_at") sym = "xprt_vec_remove_at";
            else if (method == "first" || method == "last") {
                // index = 0 / len-1, then vec_get (bounds panic
                // on empty, matching get's contract)
                if (!call_runtime("xprt_vec_len", {vt_int(64)})) return false;
                if (method == "last") e().alu_imm(5, 0, 1); // sub rax,1
                else e().mov_imm32(0, 0);
                stage_rax(1);
                sym = "xprt_vec_get";
                call_types = {vt_int(64), vt_int(64)};
            }
        } else if (L.kind == "Map") {
            if (method == "set") { sym = "xprt_hmap_set"; returns_arg = true; }
            else if (method == "get") sym = "xprt_hmap_get";
            else if (method == "get_or") sym = "xprt_hmap_get_or";
            else if (method == "has") sym = "xprt_hmap_has";
            else if (method == "remove") sym = "xprt_hmap_remove";
            else if (method == "len" || method == "size") sym = "xprt_hmap_len";
            else if (method == "clear") { sym = "xprt_hmap_clear"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_hmap_len";
            else if (method == "keys") sym = "xprt_hmap_keys";
            else if (method == "values") sym = "xprt_hmap_values";
        } else { // Set
            if (method == "add") sym = "xprt_hset_add";
            else if (method == "has") sym = "xprt_hset_has";
            else if (method == "remove") sym = "xprt_hset_remove";
            else if (method == "len" || method == "size") sym = "xprt_hset_len";
            else if (method == "clear") { sym = "xprt_hset_clear"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_hset_len";
            else if (method == "to_vec") sym = "xprt_hset_to_vec";
        }
        if (sym.empty())
            return unsup("collection method '" + method + "' on '" + rt.name + "'");
        // Displaced-element freeing: set/clear/remove/add-duplicate
        // free the word the container stops owning, per descriptor
        // (xprt *_free variants), instead of leaking it.
        {
            std::vector<std::string> descs;
            auto elem_desc = [&] {
                return agg_descriptor(cg.mod,
                                      L.args.empty() ? "int" : L.args[0]);
            };
            auto val_desc = [&] {
                return agg_descriptor(cg.mod,
                                      L.args.size() < 2 ? "int" : L.args[1]);
            };
            if (sym == "xprt_vec_set") { sym = "xprt_vec_set_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_vec_clear") { sym = "xprt_vec_clear_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hmap_set") { sym = "xprt_hmap_set_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hmap_remove") { sym = "xprt_hmap_remove_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hmap_clear") { sym = "xprt_hmap_clear_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hset_add") { sym = "xprt_hset_add_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hset_remove") { sym = "xprt_hset_remove_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hset_clear") { sym = "xprt_hset_clear_free"; descs = {elem_desc()}; }
            for (auto& d : descs) {
                std::string rsym = e().intern_rodata(d, true);
                e().lea_sym(0, rsym);
                stage_rax((int)call_types.size());
                call_types.push_back(vt_int(64));
            }
        }
        if (!call_runtime(sym, call_types)) return false;
        if (method == "is_empty") {
            e().test_rr(0, 0); e().setcc(4, 0); e().movzx_byte(0);
        }
        if (dest_t.kind == Kind::Bool && method != "is_empty") {
            e().extend_rax(32, false);
            e().test_rr(0, 0); e().setcc(5, 0); e().movzx_byte(0);
        }
        if (returns_arg) e().load_slot(0, arg_temp(2));
        if (void_result) e().mov_imm32(0, 0);
        if (!ins.dest.empty()) {
            VType st = dest_t.known() ? dest_t : vt_int(64);
            if (st.kind == Kind::Float) e().movq_xmm_rax(0);
            return store_dest(ins.dest, st);
        }
        return true;
    }


    // Stage the address of a ref/mut_ref argument into arg
    // temp `i` (the callee dereferences it). Addressable
    // operands (slot, field reference, global, capture, ref
    // parameter) pass their real address so mutation reaches
    // the caller; a temporary value is materialised in arg
    // temp 32+i and its address passed.
    bool stage_ref_arg(const std::string& o, VType pt, int i) {
        if (is_reg(o)) {
            std::string n = reg_name(o);
            auto cap_it = captures_.find(n);
            if (cap_it != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                e().load_slot(0, slot[env_param_]);
                if (cap_it->second.first) e().alu_imm(0, 0, cap_it->second.first);
                stage_rax(i);
                return true;
            }
            if (field_refs.count(n) && slot.count(n)) {
                e().load_slot(0, slot[n]); // already an address
                stage_rax(i);
                return true;
            }
            auto git = cg.globals.find(n);
            if (git != cg.globals.end() && !slot.count(n)) {
                e().lea_sym(0, git->second.sym);
                stage_rax(i);
                return true;
            }
            if (slot.count(n)) {
                e().lea_slot(0, slot[n]);
                stage_rax(i);
                return true;
            }
            return unsup("ref/mut_ref argument '" + o + "' with no storage");
        }
        if (!load_operand(o, pt)) return false;
        if (pt.kind == Kind::Float) stage_xmm0(32 + i);
        else stage_rax(32 + i);
        e().lea_slot(0, arg_temp(32 + i));
        stage_rax(i);
        return true;
    }
    // v[i] += rhs / v[i] = v[i] + rhs (ir_lower $str_append_at):
    // append in place on the element word. The receiver is a
    // Vec<str> value or a field reference to one (the _ptr form);
    // both load/store through the same paths as emit_coll.
    bool emit_str_append_at(const IRInstr& ins) {
        if (ins.operands.size() != 3)
            return unsup("string append-at with bad operands");
        VType rt = operand_type(ins.operands[0]);
        if (rt.kind != Kind::Agg)
            return unsup("string append-at on " + type_desc(rt));
        if (!load_operand(ins.operands[0], rt)) return false;
        e().test_rr(0, 0);
        std::string l_ok = unique_label("append_at_ok");
        std::string l_ready = unique_label("append_at_ready");
        e().jcc_label(5, l_ok);
        if (!clone_agg_rax(rt.name)) return false;   // empty shape
        stage_rax(20);
        if (is_reg(ins.operands[0])) {
            e().load_slot(0, arg_temp(20));
            if (!store_dest(ins.operands[0], rt)) return false;
        }
        e().jmp_label(l_ready);
        e().label(l_ok);
        stage_rax(20);
        e().label(l_ready);
        if (!load_operand(ins.operands[1], vt_int(64))) return false;
        stage_rax(21);
        if (!load_operand(ins.operands[2], vt_simple(Kind::Str)))
            return false;
        stage_rax(22);
        // bounds check (Vec.set contract: this is an assignment)
        std::string l_panic = unique_label("append_at_oob");
        std::string l_in = unique_label("append_at_in");
        e().load_slot(1, arg_temp(20));  // rcx = vec
        e().load_slot(2, arg_temp(21));  // rdx = idx
        e().load_ptr_off(0, 1, 8);       // rax = len
        e().alu_rr(7, 2, 0);
        e().jcc_label(3, l_panic);
        e().jmp_label(l_in);
        e().label(l_panic);
        emit_panic_msg("Vec.set: index out of range");
        e().label(l_in);
        e().load_slot(1, arg_temp(20));
        e().load_slot(2, arg_temp(21));
        e().load_ptr_off(0, 1, 0);       // data
        e().load_indexed(0, 0, 2);       // element word
        stage_rax(0);
        e().load_slot(0, arg_temp(22)); stage_rax(1);
        if (!call_runtime("xprt_str_append_assign",
                          {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
            return false;
        // store the (possibly reallocated) word back to the element
        stage_rax(23);
        e().load_slot(1, arg_temp(20));
        e().load_slot(2, arg_temp(21));
        e().load_ptr_off(6, 1, 0);       // rsi = data
        e().load_slot(7, arg_temp(23));  // rdi = word
        e().store_indexed(6, 2, 7);
        e().load_slot(0, arg_temp(23));
        if (!ins.dest.empty())
            return store_dest(ins.dest, vt_simple(Kind::Str));
        return true;
    }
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
                                 const std::string& sym) {
        auto classes_of = [](const FfiLayout& L) {
            std::vector<int> cls; // 0 INTEGER, 1 SSE
            int words = (L.size + 7) / 8;
            for (int w = 0; w < words; w++) {
                bool any = false, all_float = true;
                for (auto& f : L.fields) {
                    if (f.off / 8 != w) continue;
                    any = true;
                    if (!f.is_float) all_float = false;
                }
                cls.push_back(any && all_float ? 1 : 0);
            }
            return cls;
        };
        std::vector<FfiLayout> layouts(csig.params.size());
        for (size_t i = 0; i < csig.params.size(); i++) {
            if (csig.params[i].kind != Kind::Agg) continue;
            layouts[i] = ffi_layout(cg.mod, csig.params[i].name);
            if (!layouts[i].ok)
                return unsup("extern pulse '" + ins.extra +
                             "' taking aggregate parameter of type '" +
                             csig.params[i].name + "' (no C ABI layout)");
        }
        bool ret_agg = csig.ret.kind == Kind::Agg;
        FfiLayout ret_layout;
        if (ret_agg) {
            ret_layout = ffi_layout(cg.mod, csig.ret.name);
            if (!ret_layout.ok)
                return unsup("extern pulse '" + ins.extra +
                             "' returning aggregate of type '" +
                             csig.ret.name + "' (no C ABI layout)");
        }
        auto alloc_buf = [&](int size, int temp) {
            e().mov_imm32(7, (size + 7) / 8 * 8);
            e().externs.insert("xprt_env_alloc");
            e().call_sym("xprt_env_alloc");
            stage_rax(temp);
        };
        auto free_buf = [&](int temp) {
            e().load_slot(7, arg_temp(temp));
            e().externs.insert("xprt_env_release");
            e().call_sym("xprt_env_release");
        };
        // Marshal struct arguments; allocate the return buffer.
        for (size_t i = 0; i < csig.params.size(); i++) {
            if (csig.params[i].kind != Kind::Agg) continue;
            alloc_buf(layouts[i].size, 48 + (int)i);
            if (!load_operand(ins.operands[i], csig.params[i]))
                return false;
            stage_rax(0);
            std::string dsym = e().intern_rodata(layouts[i].desc, true);
            e().lea_sym(0, dsym);
            stage_rax(1);
            e().load_slot(0, arg_temp(48 + (int)i));
            stage_rax(2);
            if (!call_runtime("xprt_ffi_pack",
                              {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
        }
        bool ret_memory = ret_agg && ret_layout.size > 16;
        if (ret_agg) alloc_buf(ret_layout.size, 60);
        // Stage the expanded argument list.
        std::vector<VType> arg_types;
        std::vector<bool> force_stack;
        int stage = 0;
        int n_int = 0, n_float = 0;
        auto push_stage = [&](VType t, bool force) {
            arg_types.push_back(t);
            force_stack.push_back(force);
            stage++;
        };
        if (ret_memory) {
            e().load_slot(0, arg_temp(60));
            stage_rax(stage);
            push_stage(vt_int(64), false);
            n_int++;
        }
        for (size_t i = 0; i < csig.params.size(); i++) {
            VType pt = csig.params[i];
            bool is_ref = i < csig.param_ref.size() && csig.param_ref[i];
            if (pt.kind == Kind::Agg && !is_ref) {
                auto cls = classes_of(layouts[i]);
                int need_int = 0, need_float = 0;
                for (int c : cls) (c ? need_float : need_int)++;
                bool memory = layouts[i].size > 16 ||
                              n_int + need_int > 6 ||
                              n_float + need_float > 8;
                if (!memory) { n_int += need_int; n_float += need_float; }
                for (size_t w = 0; w < cls.size(); w++) {
                    if (stage > 30)
                        return unsup("extern call with too many "
                                     "expanded struct arguments");
                    e().load_slot(0, arg_temp(48 + (int)i));
                    e().load_ptr_off(0, 0, (int32_t)(w * 8));
                    if (cls[w] == 1 && !memory) {
                        e().movq_xmm_rax(0);
                        stage_xmm0(stage);
                        push_stage(vt_float(), false);
                    } else {
                        stage_rax(stage);
                        push_stage(vt_int(64), memory);
                    }
                }
            } else if (is_ref) {
                if (pt.kind == Kind::Str || pt.kind == Kind::Agg ||
                    pt.kind == Kind::Closure)
                    return unsup("extern pulse '" + ins.extra +
                                 "' taking a ref/mut_ref parameter of "
                                 "type '" + cfn.params[i].type_name +
                                 "' (no C ABI)");
                if (!stage_ref_arg(ins.operands[i], pt, stage))
                    return false;
                push_stage(vt_int(64), false);
                n_int++;
            } else if (pt.kind == Kind::Str) {
                if (!load_operand(ins.operands[i], pt)) return false;
                e().mov_rr(7, 0);
                e().externs.insert("xprt_str_cstr");
                e().call_sym("xprt_str_cstr");
                stage_rax(stage);
                push_stage(vt_int(64), false);
                n_int++;
            } else {
                if (!load_operand(ins.operands[i], pt)) return false;
                if (pt.kind == Kind::Float) {
                    if (pt.f32) e().cvtsd2ss_xmm0();
                    stage_xmm0(stage);
                    push_stage(pt, false);
                    n_float++;
                } else {
                    stage_rax(stage);
                    push_stage(pt, false);
                    n_int++;
                }
            }
            if (stage > 31)
                return unsup("extern call with too many expanded "
                             "struct arguments");
        }
        if (!emit_call_staged(sym, arg_types, true, -1, force_stack))
            return false;
        auto free_params = [&]() {
            for (size_t i = 0; i < csig.params.size(); i++)
                if (csig.params[i].kind == Kind::Agg) free_buf(48 + (int)i);
        };
        if (ret_agg) {
            if (!ret_memory) {
                auto cls = classes_of(ret_layout);
                // Return registers are assigned per class: INTEGER
                // eightbytes in rax then rdx, SSE eightbytes in
                // xmm0 then xmm1 (a lone SSE second eightbyte is
                // in xmm0, not xmm1). Save rax/xmm0 first: capturing
                // one eightbyte must not clobber the other.
                stage_rax(62);
                e().movq_rax_xmm(0);
                stage_rax(63);
                int int_idx = 0, sse_idx = 0;
                for (size_t w = 0; w < cls.size(); w++) {
                    if (cls[w] == 1) {
                        if (sse_idx == 0) e().load_slot(0, arg_temp(63));
                        else { e().movsd_rr(0, 1); e().movq_rax_xmm(0); }
                        sse_idx++;
                    } else {
                        if (int_idx == 0) e().load_slot(0, arg_temp(62));
                        else e().mov_rr(0, 2); // rdx
                        int_idx++;
                    }
                    stage_rax(62 + 2); // temp 64: value to store
                    e().load_slot(1, arg_temp(60));
                    e().load_slot(0, arg_temp(64));
                    e().store_ptr_off(1, (int32_t)(w * 8), 0);
                }
            }
            // Fresh empty forge block, unpack into it.
            e().mov_imm32(7, 0);
            std::string adesc = agg_descriptor(cg.mod, csig.ret.name);
            std::string asym = e().intern_rodata(adesc, true);
            e().lea_sym(6, asym);
            e().externs.insert("xprt_agg_clone");
            e().call_sym("xprt_agg_clone");
            stage_rax(61);
            e().load_slot(0, arg_temp(60));
            stage_rax(0);
            std::string dsym = e().intern_rodata(ret_layout.desc, true);
            e().lea_sym(0, dsym);
            stage_rax(1);
            e().load_slot(0, arg_temp(61));
            stage_rax(2);
            if (!call_runtime("xprt_ffi_unpack",
                              {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
            free_buf(60);
            free_params();
            if (ins.dest.empty()) {
                e().load_slot(0, arg_temp(61));
                free_agg_rax(csig.ret.name);
                return true;
            }
            e().load_slot(0, arg_temp(61));
            return store_dest(ins.dest, csig.ret, false, true);
        }
        // Scalar/void/str return: preserve it across buffer frees.
        VType rt = csig.ret;
        if (rt.kind == Kind::Str) {
            stage_rax(0);
            if (!call_runtime("xprt_str_new", {vt_int(64)})) return false;
        }
        if (rt.kind == Kind::Float && rt.f32) e().cvtss2sd_xmm0();
        if (rt.kind == Kind::Float) stage_xmm0(62);
        else stage_rax(62);
        free_params();
        if (ins.dest.empty()) return true;
        if (rt.kind == Kind::Float) e().movsd_load_slot(0, arg_temp(62));
        else e().load_slot(0, arg_temp(62));
        if (rt.kind == Kind::Int) e().extend_rax(rt.width, rt.uns);
        if (rt.kind == Kind::Bool) { e().alu_imm(4, 0, 1); }
        if (rt.kind == Kind::Void) e().mov_imm32(0, 0);
        return store_dest(ins.dest, rt.known() ? rt : vt_int(64),
                          false, owned_kind(rt.kind));
    }
    bool emit_call_instr(const IRInstr& ins) {
        const std::string& callee = ins.extra;
        if (callee == "$str_append_at" || callee == "$str_append_at_ptr")
            return emit_str_append_at(ins);
        if (callee.rfind("$coll", 0) == 0) return emit_coll(ins);
        if (callee.rfind("$tuple", 0) == 0)
            return unsup("tuple operation '" + callee + "'");
        if (callee == "$cast") {
            if (ins.operands.size() != 1) return unsup("cast with bad operands");
            VType target = type_from_name(ins.ty);
            if (!target.known() || target.kind == Kind::Unsupported)
                return unsup("cast to '" + ins.ty + "'");
            VType from = !ins.from_ty.empty() ? type_from_name(ins.from_ty)
                                              : operand_type(ins.operands[0]);
            // load as source type, then convert (saturating float->int,
            // wrapping int->int, exact int->float)
            if (!load_operand(ins.operands[0], from)) return false;
            if (!convert(from, target)) return false;
            return store_dest(ins.dest, target);
        }
        if (callee == "xp_to_string") {
            if (ins.operands.size() != 1) return unsup("f-string conversion with bad operands");
            VType t = operand_type(ins.operands[0]);
            if (!t.known()) return unsup("f-string interpolation of value '" +
                                         ins.operands[0] + "' whose type cannot be inferred");
            if (t.kind == Kind::Str) {
                if (!load_operand(ins.operands[0], t)) return false;
                return store_dest(ins.dest, t);
            }
            std::string sym; VType argt = t;
            switch (t.kind) {
                case Kind::Float: sym = "xprt_str_from_float"; break;
                case Kind::Bool: sym = "xprt_str_from_bool"; argt = vt_int(32); break;
                case Kind::Char: sym = "xprt_str_from_char"; argt = vt_int(32); break;
                case Kind::Int:
                    sym = (t.uns && t.width == 64) ? "xprt_str_from_uint" : "xprt_str_from_int";
                    argt = vt_int(64); break;
                default: return unsup("f-string interpolation of " + type_desc(t));
            }
            if (!emit_call(sym, {{ins.operands[0], argt}}, false)) return false;
            return store_dest(ins.dest, vt_simple(Kind::Str), false, true);
        }
        if (callee.rfind("xp_str_", 0) == 0) {
            // str primitives lowered to xp_str_* helpers; xprt has
            // the identical operations (same bounds-panic contract).
            std::string sym = "xprt_" + callee.substr(3);
            std::vector<std::pair<std::string, VType>> args;
            args.push_back({ins.operands[0], vt_simple(Kind::Str)});
            for (size_t i = 1; i < ins.operands.size(); i++)
                args.push_back({ins.operands[i], vt_int(64)});
            if (!emit_call(sym, args, false)) return false;
            VType rt = call_ret_type(ins);
            if (rt.kind == Kind::Int) e().extend_rax(rt.width, rt.uns);
            return store_dest(ins.dest, rt, false, rt.kind == Kind::Str);
        }
        if (callee == "iter_has_next") {
            if (ins.operands.size() != 2) return unsup("for-loop bound check with bad operands");
            IRInstr fake; fake.op = IROpcode::Lt; fake.dest = ins.dest;
            fake.operands = ins.operands; fake.extra = "<";
            return emit_compare(fake);
        }
        if (callee == "panic") {
            if (ins.operands.size() != 1) return unsup("panic with bad operands");
            if (!emit_call("xprt_panic", {{ins.operands[0], vt_simple(Kind::Str)}}, false))
                return false;
            e().bytes({0x0F, 0x0B});
            if (!ins.dest.empty()) {
                e().mov_imm32(0, 0);
                VType t = operand_type(ins.dest);
                return store_dest(ins.dest, t.known() ? t : vt_int(64));
            }
            return true;
        }
        auto it = cg.fns.find(callee);
        if (it == cg.fns.end())
            return unsup("call to unknown pulse '" + callee + "'");
        const FnSig& csig = it->second;
        const IRFunction& cfn = *csig.fn;
        if (csig.ret.kind == Kind::Unsupported)
            return unsup("call to pulse '" + callee + "' returning '" + csig.ret.name + "'");
        if (ins.operands.size() != csig.params.size())
            return unsup("call to pulse '" + callee + "' with " +
                         std::to_string(ins.operands.size()) + " arguments but it takes " +
                         std::to_string(csig.params.size()));
        for (size_t i = 0; i < csig.params.size(); i++)
            if (csig.params[i].kind == Kind::Unsupported)
                return unsup("call to pulse '" + callee + "' whose parameter '" +
                             cfn.params[i].name + "' has type '" + csig.params[i].name + "'");
        std::string sym;
        bool extern_str_wrap = false;
        if (!cfn.blocks.empty()) {
            sym = mangle(callee);
        } else if (cfn.is_extern) {
            sym = callee; // real C symbol
            extern_str_wrap = true;
            // A `pulse() -> int` parameter crosses as the closure
            // box pointer native closures already are; any other
            // closure shape has no C ABI (same rule as LLVM/XIL).
            if (csig.ret.kind == Kind::Closure)
                return unsup("extern pulse '" + callee +
                             "' returning a closure (no C ABI)");
            for (size_t i = 0; i < csig.params.size(); i++)
                if (csig.params[i].kind == Kind::Closure &&
                    !xphage::fntype::is_c_callback_type(csig.params[i].name))
                    return unsup("extern pulse '" + callee +
                                 "' taking a closure parameter of type '" +
                                 csig.params[i].name +
                                 "' (only pulse() -> int crosses, as a task box)");
        } else if (Codegen::is_libm_helper(callee)) {
            sym = callee;
        } else {
            return unsup("call to signature-only pulse '" + callee +
                         "' (no native implementation mapped)");
        }
        // Struct-by-value extern call: SysV classification path.
        if (callee.rfind("xp_agg_box__", 0) == 0 ||
            callee.rfind("xp_agg_unbox__", 0) == 0 ||
            callee.rfind("xp_agg_box_free__", 0) == 0) {
            // EchoAgg<T> intrinsics: the aggregate already is a
            // heap block word here, so box/unbox are descriptor
            // deep clones and the handle is the block pointer.
            if (!load_operand(ins.operands[0],
                              callee.rfind("xp_agg_box__", 0) == 0
                                  ? csig.params[0] : vt_int(64)))
                return false;
            if (callee.rfind("xp_agg_box_free__", 0) == 0) {
                free_agg_rax(csig.params[1].name);
                e().mov_imm64(0, 0);
                if (!ins.dest.empty())
                    return store_dest(ins.dest, vt_int(64), false);
                return true;
            }
            std::string t = callee.rfind("xp_agg_unbox__", 0) == 0
                ? csig.ret.name : csig.params[0].name;
            if (!clone_agg_rax(t)) return false;
            if (!ins.dest.empty()) {
                if (callee.rfind("xp_agg_unbox__", 0) == 0)
                    return store_dest(ins.dest, csig.ret, false, true);
                return store_dest(ins.dest, vt_int(64), false);
            }
            return true;
        }
        if (cfn.is_extern) {
            bool any_agg = csig.ret.kind == Kind::Agg;
            for (auto& pt : csig.params)
                if (pt.kind == Kind::Agg) any_agg = true;
            if (any_agg)
                return emit_extern_struct_call(ins, csig, cfn, sym);
        }
        // stage arguments (extern str params pass const char*)
        if ((int)ins.operands.size() > 24)
            return unsup("call with more than 24 arguments");
        std::vector<VType> arg_types;
        for (size_t i = 0; i < ins.operands.size(); i++) {
            VType pt = csig.params[i];
            bool is_ref = i < csig.param_ref.size() && csig.param_ref[i];
            if (is_ref && cfn.is_extern &&
                (pt.kind == Kind::Str || pt.kind == Kind::Agg ||
                 pt.kind == Kind::Closure))
                return unsup("extern pulse '" + callee +
                             "' taking a ref/mut_ref parameter of type '" +
                             cfn.params[i].type_name + "' (no C ABI)");
            if (is_ref) {
                if (!stage_ref_arg(ins.operands[i], pt, (int)i)) return false;
                arg_types.push_back(vt_int(64));
            } else if (extern_str_wrap && pt.kind == Kind::Str) {
                if (!load_operand(ins.operands[i], pt)) return false;
                e().mov_rr(7, 0); // rdi = XpStr*
                e().externs.insert("xprt_str_cstr");
                e().call_sym("xprt_str_cstr"); // rax = const char*
                stage_rax((int)i);
                arg_types.push_back(vt_int(64));
            } else {
                if (!load_operand(ins.operands[i], pt)) return false;
                if (pt.kind == Kind::Float) {
                    // Extern f32 crosses as single-precision bits
                    // in xmm; the native word holds a double.
                    if (cfn.is_extern && pt.f32) e().cvtsd2ss_xmm0();
                    stage_xmm0((int)i);
                } else stage_rax((int)i);
                arg_types.push_back(pt);
            }
        }
        if (!emit_call_staged(sym, arg_types, cfn.is_extern)) return false;
        if (!ins.dest.empty()) {
            VType rt = csig.ret;
            if (extern_str_wrap && rt.kind == Kind::Str) {
                stage_rax(0);
                if (!call_runtime("xprt_str_new", {vt_int(64)})) return false;
            }
            if (cfn.is_extern && rt.kind == Kind::Float && rt.f32)
                e().cvtss2sd_xmm0();
            if (rt.kind == Kind::Int) e().extend_rax(rt.width, rt.uns);
            if (rt.kind == Kind::Bool) { e().alu_imm(4, 0, 1); }
            if (rt.kind == Kind::Void) e().mov_imm32(0, 0);
            return store_dest(ins.dest, rt.known() ? rt : vt_int(64), false, owned_kind(rt.kind));
        }
        return true;
    }
};

} // namespace

// ── AArch64 emitter ───────────────────────────────────────────
// Real AArch64 ELF emission at parity with the x86_64 native
// backend: scalars (sized int/float/bool/char), str (XpStr* via
// xprt, retain/release like x86_64), aggregates (Vec/Map/Set,
// forge, enum probe, tuples — one-word heap pointers with the
// same descriptor clone/eq/free runtime), closures (boxed
// {fn, env} with snapshot captures), ref/mut_ref parameters
// (caller-address passing), flux/scalar/str/aggregate globals,
// control flow, user/extern/libm calls and beam. Unsupported
// constructs (event emit/absorb, async/quantum, phi) are hard
// errors naming the construct — never a silent fallback.
// AAPCS64: x0-x7 / d0-d7 arguments, stack args at [sp], 16-byte
// stack alignment, x29/x30 frame. Extern declarations have no
// variadic syntax in XPhage, so extern calls use the ordinary
// register convention; a C variadic function declared with a
// fixed prototype is the caller's responsibility, as in C.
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
    bool move_eligible(const std::string& operand) {
        if (!is_reg(operand)) return false;
        std::string n = reg_name(operand);
        auto it = move_def_at_.find(n);
        return move_eligible_.count(n) && it != move_def_at_.end() &&
               it->second.first == cur_block_ &&
               it->second.second < cur_instr_;
    }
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

    FnGenArm(Codegen& c, const IRFunction& f, const FnSig& s) : cg(c), fn(f), sig(s) {}

    void compute_regalloc() {
        if (std::getenv("XPHAGE_NO_REGALLOC")) return;
        auto candidates = regalloc_candidates(
            cg, fn, reg_type, slot, field_refs, captures_,
            ref_params_, env_param_);
        auto alloc = linear_scan_allocate(fn, candidates, 8);
        std::set<int> used;
        for (auto& [n, r] : alloc) {
            alloc_regs_[n] = 19 + r;
            used.insert(19 + r);
        }
        alloc_save_regs_.assign(used.begin(), used.end());
        if (!alloc_save_regs_.empty())
            frame_size += (int32_t)(
                (alloc_save_regs_.size() * 8 + 15) / 16 * 16);
    }
    Emitter& e() { return cg.e; }
    bool fail(const std::string& m) { if (err.empty()) err = m; return false; }
    bool unsup(const std::string& what) {
        return fail(cg.unsupported(fn.name, what));
    }
    std::string unique_label(const std::string& hint) {
        return ".L" + mangle(fn.name) + "_arm_" + hint + "_" +
               std::to_string(label_counter++);
    }

    // ── instruction helpers (x0 = accumulator, x1 = tmp,
    //    x9 = tmp2, x16/x17 = scratch, d0 = float accumulator)
    void w(uint32_t v) { e().word(v); }
    void mov_r(int d, int s) { if (d != s) w(0xAA0003E0u | (s << 16) | d); }
    void mov_imm64(int d, uint64_t v) {
        bool first = true;
        for (int hw = 0; hw < 4; hw++) {
            uint64_t chunk = (v >> (16 * hw)) & 0xffff;
            if (!first && chunk == 0) continue;
            w((first ? 0xD2800000u : 0xF2800000u) | (hw << 21) |
              ((uint32_t)chunk << 5) | d);
            first = false;
        }
    }
    void add_imm(int d, int n, int32_t imm) {
        if (imm >= 0 && imm < 4096) w(0x91000000u | (imm << 10) | (n << 5) | d);
        else if (imm < 0 && imm > -4096) w(0xD1000000u | ((-imm) << 10) | (n << 5) | d);
        else { mov_imm64(16, (uint64_t)(int64_t)imm);
               w(0x8B000000u | (16 << 16) | (n << 5) | d); }
    }
    void alu_r(uint32_t base, int d, int n, int m) {
        w(base | (m << 16) | (n << 5) | d);
    }
    void cmp_r(int n, int m) { w(0xEB00001Fu | (m << 16) | (n << 5)); }
    void cmp_imm0(int n) { w(0xF100001Fu | (n << 5)); }
    void cset(int d, int cond) { // cond: AArch64 condition code
        w(0x9A800400u | (31 << 16) | ((cond ^ 1) << 12) | (31 << 5) | d);
    }
    void extend_x0(int width, bool uns) {
        if (width >= 64) return;
        if (uns) {
            if (width == 8) w(0x53001C00u);       // uxtb w0, w0
            else if (width == 16) w(0x53003C00u); // uxth w0, w0
            else w(0x2A0003E0u);                  // mov w0, w0
        } else {
            uint32_t imms = width == 8 ? 7 : width == 16 ? 15 : 31;
            w(0x93400000u | (imms << 10));        // sxt* x0, w0
        }
    }
    void slot_addr_x16(int32_t off) { add_imm(16, 29, off); }
    void load_slot(int d, int32_t off) {
        if (off >= -256 && off <= 255)
            w(0xF8400000u | (((uint32_t)off & 0x1ff) << 12) | (29 << 5) | d);
        else { slot_addr_x16(off); w(0xF9400000u | (16 << 5) | d); }
    }
    void store_slot(int32_t off, int s) {
        if (off >= -256 && off <= 255)
            w(0xF8000000u | (((uint32_t)off & 0x1ff) << 12) | (29 << 5) | s);
        else { slot_addr_x16(off); w(0xF9000000u | (16 << 5) | s); }
    }
    void consume_move_body(const std::string& operand) {
        std::string n = reg_name(operand);
        if (slot.count(n)) store_slot(slot[n], 31); // xzr
    }
    void load_slot_d(int d, int32_t off) {
        if (off >= -256 && off <= 255)
            w(0xFC400000u | (((uint32_t)off & 0x1ff) << 12) | (29 << 5) | d);
        else { slot_addr_x16(off); w(0xFD400000u | (16 << 5) | d); }
    }
    void store_slot_d(int32_t off, int s) {
        if (off >= -256 && off <= 255)
            w(0xFC000000u | (((uint32_t)off & 0x1ff) << 12) | (29 << 5) | s);
        else { slot_addr_x16(off); w(0xFD000000u | (16 << 5) | s); }
    }
    // ldr/str xD, [xBase, #off]
    void load_ptr_off(int d, int base, int32_t off) {
        if (off >= 0 && off % 8 == 0 && off / 8 < 4096)
            w(0xF9400000u | ((off / 8) << 10) | (base << 5) | d);
        else { add_imm(16, base, off); w(0xF9400000u | (16 << 5) | d); }
    }
    void store_ptr_off(int base, int32_t off, int s) {
        if (off >= 0 && off % 8 == 0 && off / 8 < 4096)
            w(0xF9000000u | ((off / 8) << 10) | (base << 5) | s);
        else { add_imm(16, base, off); w(0xF9000000u | (16 << 5) | s); }
    }
    int32_t arg_temp(int i) const {
        return -(int32_t)(16 + 8 * (slot.size() + 1 + i));
    }
    void stage_x0(int i) { store_slot(arg_temp(i), 0); }
    void stage_d0(int i) { store_slot_d(arg_temp(i), 0); }
    void jmp_label(const std::string& l) {
        e().arm_fixups.push_back({e().pos(), l, 0}); w(0x14000000u);
    }
    void jcc_label(int cond, const std::string& l) {
        e().arm_fixups.push_back({e().pos(), l, 1}); w(0x54000000u | cond);
    }
    void call_sym(const std::string& sym) {
        e().externs.insert(sym);
        e().relocs.push_back({e().pos(), sym, 283, 0}); // R_AARCH64_CALL26
        w(0x94000000u); // bl
    }
    void lea_sym(int d, const std::string& sym) {
        e().relocs.push_back({e().pos(), sym, 275, 0}); // ADR_PREL_PG_HI21
        w(0x90000000u | d);                             // adrp xD, sym
        e().relocs.push_back({e().pos(), sym, 277, 0}); // ADD_ABS_LO12_NC
        w(0x91000000u | (d << 5) | d);                  // add xD, xD, :lo12:
    }
    void load_sym(int d, const std::string& sym) {
        e().relocs.push_back({e().pos(), sym, 275, 0});
        w(0x90000000u | 16);                            // adrp x16, sym
        e().relocs.push_back({e().pos(), sym, 286, 0}); // LDST64_ABS_LO12_NC
        w(0xF9400000u | (16 << 5) | d);                 // ldr xD, [x16, :lo12:]
    }
    void store_sym(const std::string& sym, int s) {
        e().relocs.push_back({e().pos(), sym, 275, 0});
        w(0x90000000u | 16);
        e().relocs.push_back({e().pos(), sym, 286, 0});
        w(0xF9000000u | (16 << 5) | s);                 // str xS, [x16, :lo12:]
    }
    void panic_msg(const std::string& msg) {
        std::string sym = e().intern_rodata(msg, true);
        lea_sym(0, sym);
        call_sym("xprt_str_new");
        call_sym("xprt_panic"); // x0 = XpStr*
        w(0xD4200020u);         // brk #1 (unreachable)
    }

    VType operand_type(const std::string& o) {
        if (is_reg(o)) {
            auto it = reg_type.find(reg_name(o));
            if (it != reg_type.end()) return it->second;
            auto git = cg.globals.find(reg_name(o));
            if (git != cg.globals.end()) return git->second.type;
            return VType{};
        }
        return parse_literal(o).type;
    }
    void note_type(const std::string& dest, VType t) {
        if (dest.empty() || !t.known()) return;
        std::string n = reg_name(dest);
        auto it = reg_type.find(n);
        if (it == reg_type.end() || !it->second.known()) reg_type[n] = t;
    }
    void infer_types() {
        for (size_t i = 0; i < fn.params.size(); i++) {
            reg_type[fn.params[i].name] = sig.params[i];
            if (i < sig.param_ref.size() && sig.param_ref[i]) {
                ref_params_.insert(fn.params[i].name);
                field_refs.insert(fn.params[i].name);
            }
        }
        if (!fn.params.empty() &&
            fn.params[0].type_name.rfind("$env:", 0) == 0)
            env_param_ = fn.params[0].name;
        {
            auto caps = xphage::fntype::parse_captures(fn.captures);
            for (size_t i = 0; i < caps.size(); i++) {
                VType ct = type_from_name(caps[i].second);
                captures_[caps[i].first] = {(int32_t)(8 * i), ct};
                reg_type[caps[i].first] = ct;
            }
        }
        for (auto& [name, gi] : cg.globals) reg_type[name] = gi.type;
        // Field references known before emission (see x86_64:
        // a Ret in an early-layout block can execute after a
        // GEP in a later-layout block via a loop back edge).
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
            if ((ins.op == IROpcode::GEP || ins.op == IROpcode::GEPAddr) &&
                !ins.dest.empty())
                field_refs.insert(reg_name(ins.dest));
        for (int pass = 0; pass < 6; pass++)
            for (auto& blk : fn.blocks)
                for (auto& ins : blk.instrs) infer_instr(ins);
    }
    void infer_instr(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Alloca: {
                if (ins.extra.rfind("struct:", 0) == 0)
                    note_type(ins.dest, vt_agg(ins.extra.substr(7)));
                else if (ins.extra.rfind("flux:", 0) == 0)
                    note_type(ins.dest, vt_unsupported("flux value"));
                else if (ins.extra == "lambda")
                    note_type(ins.dest, vt_unsupported("closure/lambda value"));
                else if (!ins.extra.empty())
                    note_type(ins.dest, type_from_name(ins.extra));
                break;
            }
            case IROpcode::Store: {
                if (ins.operands.size() == 2) {
                    VType vt = operand_type(ins.operands[0]);
                    if (ins.extra == "=" || ins.extra.empty() ||
                        cg.globals.count(reg_name(ins.operands[1])) == 0)
                        note_type(ins.operands[1], vt);
                }
                break;
            }
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod: {
                if (ins.operands.size() != 2) break;
                VType a = operand_type(ins.operands[0]);
                VType b = operand_type(ins.operands[1]);
                if (ins.op == IROpcode::Add && ins.extra == "+" &&
                    (a.kind == Kind::Str || b.kind == Kind::Str)) {
                    note_type(ins.dest, vt_simple(Kind::Str)); break;
                }
                if (!ins.ty.empty()) { note_type(ins.dest, type_from_name(ins.ty)); break; }
                if (a.kind == Kind::Float || b.kind == Kind::Float)
                    note_type(ins.dest, vt_float(a.f32 || b.f32));
                else if (a.kind == Kind::Char && b.is_int_like())
                    note_type(ins.dest, vt_simple(Kind::Char));
                else if (a.is_int_like() || b.is_int_like())
                    note_type(ins.dest, vt_int(64));
                break;
            }
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
            case IROpcode::And: case IROpcode::Or:
                note_type(ins.dest, vt_simple(Kind::Bool)); break;
            case IROpcode::Not:
                note_type(ins.dest, ins.extra == "bitwise"
                    ? operand_type(ins.operands.empty() ? "" : ins.operands[0])
                    : vt_simple(Kind::Bool));
                break;
            case IROpcode::Call: case IROpcode::TailCall:
                note_type(ins.dest, call_ret_type(ins)); break;
            case IROpcode::Load:
                if (!ins.ty.empty()) note_type(ins.dest, type_from_name(ins.ty));
                else if (!ins.operands.empty())
                    note_type(ins.dest, operand_type(ins.operands[0]));
                break;
            case IROpcode::AddrOf:
                note_type(ins.dest, vt_simple(Kind::Ptr)); break;
            case IROpcode::GEP: case IROpcode::GEPAddr: {
                if (!ins.operands.empty()) {
                    VType bt = operand_type(ins.operands[0]);
                    if (bt.kind == Kind::Agg) {
                        std::string ft = agg_field_type(cg.mod, bt.name, ins.extra, nullptr);
                        if (!ft.empty()) note_type(ins.dest, type_from_name(ft));
                    }
                }
                break;
            }
            case IROpcode::Spawn: {
                if (ins.extra == "tuple") {
                    std::string tt = "(";
                    for (size_t i = 0; i < ins.operands.size(); i++) {
                        if (i) tt += ", ";
                        VType ot = operand_type(ins.operands[i]);
                        tt += ot.known() ? type_desc(ot) : "int";
                    }
                    note_type(ins.dest, vt_agg(tt + ")"));
                } else {
                    size_t cc = ins.extra.rfind("::");
                    if (cc != std::string::npos)
                        note_type(ins.dest, vt_agg(ins.extra.substr(0, cc)));
                }
                break;
            }
            case IROpcode::EnumMatch: {
                note_type(ins.dest, vt_simple(Kind::Bool));
                if (ins.operands.size() >= 2 && !ins.operands[1].empty()) {
                    size_t dot = ins.extra.rfind('.');
                    if (dot != std::string::npos) {
                        AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, dot));
                        std::string var = ins.extra.substr(dot + 1);
                        long idx = ins.operands.size() >= 3
                            ? std::strtol(ins.operands[2].c_str(), nullptr, 10) : 0;
                        if (L.enm)
                            for (auto& v : L.enm->variants)
                                if (v.name == var && idx >= 0 &&
                                    idx < (long)v.payload.size())
                                    note_type(ins.operands[1],
                                        type_from_name(param_type_name(v.payload[idx])));
                    }
                }
                break;
            }
            case IROpcode::Proc: case IROpcode::Env:
                note_type(ins.dest, vt_simple(Kind::Str)); break;
            case IROpcode::MakeClosure: {
                size_t n1 = ins.extra.find('\n');
                size_t n2 = n1 == std::string::npos ? n1 : ins.extra.find('\n', n1 + 1);
                std::string ft = n1 == std::string::npos ? ""
                    : ins.extra.substr(n1 + 1, n2 == std::string::npos
                        ? std::string::npos : n2 - n1 - 1);
                std::string caps = n2 == std::string::npos ? ""
                    : ins.extra.substr(n2 + 1);
                bool bad = false; std::string bad_ty;
                for (auto& [cn, ct] : xphage::fntype::parse_captures(caps)) {
                    VType vt = type_from_name(ct);
                    if (!scalar_kind(vt.kind)) { bad = true; bad_ty = ct; break; }
                }
                if (bad)
                    note_type(ins.dest, vt_unsupported(
                        "closure capturing a value of type '" + bad_ty +
                        "' (native closures capture scalar/str/closure/aggregate values only)"));
                else
                    note_type(ins.dest, vt_closure(ft));
                break;
            }
            case IROpcode::CallClosure: {
                std::vector<std::string> ps; std::string r;
                if (xphage::fntype::split_fn_type(ins.extra, ps, r))
                    note_type(ins.dest, type_from_name(r.empty() ? "void" : r));
                break;
            }
            case IROpcode::Phi:
                for (auto& o : ins.operands) {
                    VType t = operand_type(o);
                    if (t.known()) { note_type(ins.dest, t); break; }
                }
                break;
            default: break;
        }
    }
    VType call_ret_type(const IRInstr& ins) {
        const std::string& callee = ins.extra;
        if (callee.rfind("$coll", 0) == 0 && !ins.operands.empty()) {
            std::string method = callee.substr(callee.find(':') + 1);
            VType rt = operand_type(ins.operands[0]);
            AggLayout L = rt.kind == Kind::Agg ? agg_layout(cg.mod, rt.name)
                                               : AggLayout{};
            if (method == "len" || method == "size") return vt_int(64);
            if (method == "has" || method == "is_empty" || method == "add")
                return vt_simple(Kind::Bool);
            if (method == "remove") return vt_int(64);
            if (method == "keys" && L.args.size() == 2)
                return vt_agg("Vec<" + L.args[0] + ">");
            if (method == "values" && L.args.size() == 2)
                return vt_agg("Vec<" + L.args[1] + ">");
            if (method == "to_vec" && L.args.size() == 1)
                return vt_agg("Vec<" + L.args[0] + ">");
            if (L.kind == "Vec" && L.args.size() == 1)
                return type_from_name(L.args[0]);
            if (L.kind == "Map" && L.args.size() == 2)
                return type_from_name(L.args[1]);
            return vt_simple(Kind::Void);
        }
        if (callee == "xp_str_len" || callee == "xp_str_char_len_at") return vt_int(64);
        if (callee == "xp_str_byte_at") return vt_int(8, true);
        if (callee == "xp_str_char_at") return vt_simple(Kind::Char);
        if (callee == "xp_str_slice") return vt_simple(Kind::Str);
        if (callee == "xp_to_string" || callee == "iter_has_next")
            return callee == "xp_to_string" ? vt_simple(Kind::Str) : vt_simple(Kind::Bool);
        if (callee == "$cast") return type_from_name(ins.ty);
        if (callee == "$str_append_at" || callee == "$str_append_at_ptr")
            return vt_simple(Kind::Str);
        if (callee == "panic") return vt_simple(Kind::Void);
        auto it = cg.fns.find(callee);
        if (it != cg.fns.end()) return it->second.ret;
        return VType{};
    }
    void allocate_slots() {
        std::set<std::string> names;
        for (auto& p : fn.params) names.insert(p.name);
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
            if (!ins.dest.empty() && !cg.globals.count(reg_name(ins.dest)))
                names.insert(reg_name(ins.dest));
            if (ins.op == IROpcode::EnumMatch && ins.operands.size() >= 2 &&
                !ins.operands[1].empty())
                names.insert(reg_name(ins.operands[1]));
            for (auto& o : ins.operands)
                if (is_reg(o) && !cg.globals.count(reg_name(o)))
                    names.insert(reg_name(o));
        }
        int32_t idx = 0;
        for (auto& n : names) slot[n] = -(16 + 8 * (idx++ + 1));
        int32_t bytes = 32 + (int32_t)(names.size() + 80) * 8; // 64+ = string-literal temporaries
        frame_size = (bytes + 15) / 16 * 16;
    }

    // Convert x0/d0 from have to want (mirrors x86_64 convert).
    bool convert(VType have, VType want) {
        if (!have.known() || !want.known()) return true;
        if (have.kind == Kind::Unsupported) return unsup("value of type '" + have.name + "'");
        if (want.kind == Kind::Unsupported) return unsup("value of type '" + want.name + "'");
        if (want.kind == Kind::Void) return true;
        if (want.kind == Kind::Float) {
            if (have.kind == Kind::Float) {
                if (want.f32 && !have.f32) {
                    w(0x1E624000u); // fcvt s0, d0
                    w(0x1E22C000u); // fcvt d0, s0
                }
                return true;
            }
            if (have.is_int_like()) {
                bool uns = have.kind == Kind::Int && have.uns;
                w(uns ? 0x9E630000u : 0x9E620000u); // u/scvtf d0, x0
                if (want.f32) { w(0x1E624000u); w(0x1E22C000u); }
                return true;
            }
            return unsup("conversion from " + type_desc(have) + " to float");
        }
        if (want.kind == Kind::Closure) {
            if (have.kind == Kind::Closure || have.kind == Kind::Int) return true;
            return unsup("conversion from " + type_desc(have) + " to closure");
        }
        if (want.kind == Kind::Ptr) {
            if (have.kind == Kind::Ptr || have.kind == Kind::Int ||
                have.kind == Kind::Agg) return true;
            return unsup("conversion from " + type_desc(have) + " to pointer");
        }
        if (want.kind == Kind::Agg) {
            if (have.kind == Kind::Agg || have.kind == Kind::Ptr ||
                have.kind == Kind::Int) return true;
            return unsup("conversion from " + type_desc(have) + " to " + want.name);
        }
        if (have.kind == Kind::Agg)
            return unsup("conversion from " + have.name + " to " + type_desc(want));
        if (have.kind == Kind::Ptr && want.kind == Kind::Int) return true;
        if (have.kind == Kind::Closure || have.kind == Kind::Ptr)
            return unsup("conversion from " + type_desc(have) + " to " + type_desc(want));
        if (want.kind == Kind::Str) {
            if (have.kind == Kind::Str) return true;
            return unsup("conversion from " + type_desc(have) + " to str");
        }
        if (have.kind == Kind::Float) {
            // fcvtz{s,u} saturates to 64 bits and maps NaN to 0.
            // Narrower targets clamp to the target width first
            // (csel), or cast(1.0e30, i32) would wrap to -1.
            bool uns = want.kind == Kind::Int && want.uns;
            w(uns ? 0x9E790000u : 0x9E780000u); // fcvtzu/fcvtzs x0, d0
            if (want.kind == Kind::Int && want.width < 64) {
                auto csel_x0_x9 = [&](int cond) {
                    w(0x9A800120u | (cond << 12)); // csel x0, x9, x0, cond
                };
                if (want.uns) {
                    mov_imm64(9, (1ULL << want.width) - 1);
                    cmp_r(0, 9);
                    csel_x0_x9(8); // hi
                } else {
                    mov_imm64(9, (1ULL << (want.width - 1)) - 1);
                    cmp_r(0, 9);
                    csel_x0_x9(12); // gt
                    mov_imm64(9, (uint64_t)(-(1LL << (want.width - 1))));
                    cmp_r(0, 9);
                    csel_x0_x9(11); // lt
                }
            }
            if (want.kind == Kind::Int) extend_x0(want.width, want.uns);
            if (want.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
            return true;
        }
        if (have.kind == Kind::Str)
            return unsup("conversion from str to " + type_desc(want));
        if (want.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
        else if (want.kind == Kind::Int) extend_x0(want.width, want.uns);
        else if (want.kind == Kind::Char && have.kind != Kind::Char) {
            // int -> char: non-scalar becomes U+FFFD (x86_64).
            std::string l_bad = unique_label("char_bad");
            std::string l_ok = unique_label("char_ok");
            mov_imm64(9, 0xD800);
            alu_r(0xCB000000u, 1, 0, 9);         // sub x1, x0, x9
            mov_imm64(9, 0x7FF);
            cmp_r(1, 9);
            jcc_label(9, l_bad);                 // ls (surrogate)
            mov_imm64(9, 0x10FFFF);
            cmp_r(0, 9);
            jcc_label(9, l_ok);                  // ls (unsigned)
            e().label(l_bad);
            mov_imm64(0, 0xFFFD);
            e().label(l_ok);
        }
        return true;
    }

    bool load_operand(const std::string& o, VType want) {
        VType have = operand_type(o);
        if (have.kind == Kind::Unsupported)
            return unsup("value of type '" + have.name + "'");
        if (!want.known()) want = have;
        if (!want.known())
            return unsup("value '" + o + "' whose type cannot be inferred");
        if (is_reg(o)) {
            std::string n = reg_name(o);
            auto cap_it = captures_.find(n);
            if (cap_it != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                load_slot(0, slot[env_param_]);       // x0 = env/box ptr
                load_ptr_off(0, 0, cap_it->second.first);
                if (have.kind == Kind::Float) w(0x9E670000u); // fmov d0, x0
                return convert(have, want);
            }
            auto git = cg.globals.find(n);
            bool is_global = git != cg.globals.end() && !slot.count(n);
            if (field_refs.count(n) && slot.count(n)) {
                load_slot(0, slot[n]);   // x0 = &field word
                load_ptr_off(0, 0, 0);   // x0 = field value
                if (have.kind == Kind::Float) w(0x9E670000u);
            } else if (have.kind == Kind::Float) {
                if (is_global) { load_sym(0, git->second.sym); w(0x9E670000u); }
                else if (slot.count(n)) load_slot_d(0, slot[n]);
                else return unsup("register '" + o + "' with no storage");
            } else {
                auto ar = alloc_regs_.find(n);
                if (ar != alloc_regs_.end()) mov_r(0, ar->second);
                else if (is_global) load_sym(0, git->second.sym);
                else if (slot.count(n)) load_slot(0, slot[n]);
                else return unsup("register '" + o + "' with no storage");
            }
        } else {
            Literal lit = parse_literal(o);
            if (!lit.is_literal)
                return unsup("operand '" + o + "' (not a register or known literal)");
            if (lit.type.kind == Kind::Str) {
                if (lit.s.find('\0') != std::string::npos)
                    return unsup("string literal containing an embedded NUL");
                std::string sym = e().intern_rodata(lit.s, true);
                lea_sym(0, sym);
                call_sym("xprt_str_new"); // x0 = XpStr*
                if (lit_depth_ > 0 && lit_temps_.size() < 16) {
                    int t = 64 + (int)lit_temps_.size();
                    stage_x0(t);
                    lit_temps_.push_back(t);
                }
                have = vt_simple(Kind::Str);
            } else if (lit.type.kind == Kind::Float) {
                double d = lit.f;
                if (lit.type.f32) d = (float)d;
                uint64_t bits; std::memcpy(&bits, &d, 8);
                mov_imm64(0, bits);
                w(0x9E670000u); // fmov d0, x0
                have = lit.type;
            } else {
                mov_imm64(0, (uint64_t)lit.i);
                if (!have.known()) have = lit.type;
            }
        }
        return convert(have, want);
    }

    static bool owned_kind(Kind k) { return k == Kind::Str || k == Kind::Closure; }
    // Copy a str/closure word in x0 into a fresh owned word:
    // str clones (result in x0), closure retains (same pointer).
    // Identical ownership model to x86_64 (see FnGen::copy_in_rax).
    void copy_in_x0(Kind k) {
        if (k == Kind::Str) {
            call_sym("xprt_str_clone");
        } else {
            stage_x0(31);
            call_sym("xprt_closure_retain");
            load_slot(0, arg_temp(31));
        }
    }
    // ldr/str xD, [xBase, xIdx, lsl #3]
    void load_indexed(int d, int base, int idx) {
        w(0xF8607800u | (idx << 16) | (base << 5) | d);
    }
    void store_indexed(int base, int idx, int src) {
        w(0xF8207800u | (idx << 16) | (base << 5) | src);
    }
    void release_x0(Kind k) {
        call_sym(k == Kind::Str ? "xprt_str_release" : "xprt_closure_release");
    }
    // String-literal temporaries (see x86_64 FnGen): released at
    // the end of the instruction that materialised them.
    std::vector<int> lit_temps_;
    int lit_depth_ = 0;
    void release_lit_temps() {
        for (int t : lit_temps_) {
            load_slot(0, arg_temp(t));
            release_x0(Kind::Str);
        }
        lit_temps_.clear();
    }
    void free_handle_x0() { call_sym("xprt_vec_free"); }
    void free_agg_x0(const std::string& type_name) {
        std::string desc = agg_descriptor(cg.mod, type_name);
        std::string sym = e().intern_rodata(desc, true);
        lea_sym(1, sym); // x1 = desc (x0 = value)
        call_sym("xprt_agg_free");
    }
    bool clone_agg_x0(const std::string& type_name) {
        std::string desc = agg_descriptor(cg.mod, type_name);
        std::string sym = e().intern_rodata(desc, true);
        lea_sym(1, sym);
        call_sym("xprt_agg_clone"); // x0 = copy
        return true;
    }
    bool copy_word_x0(VType t) {
        if (t.kind == Kind::Agg) return clone_agg_x0(t.name);
        if (owned_kind(t.kind)) copy_in_x0(t.kind);
        return true;
    }
    bool slot_outside_capsule(const std::string& name) {
        if (capsule_slots_.empty()) return false;
        for (auto& frame : capsule_slots_)
            if (frame.count(name)) return false;
        return true;
    }
    void heap_push_x0() {
        stage_x0(29);
        e().externs.insert("xprt_alloc_heap_push");
        call_sym("xprt_alloc_heap_push");
        load_slot(0, arg_temp(29));
    }
    void heap_pop_x0() {
        stage_x0(29);
        e().externs.insert("xprt_alloc_heap_pop");
        call_sym("xprt_alloc_heap_pop");
        load_slot(0, arg_temp(29));
    }
    // Which aggregate slots this frame uniquely owns: identical
    // classification to x86_64 (see FnGen::classify_agg_slots).
    void classify_agg_slots() {
        std::unordered_map<std::string, bool> all_owning;
        std::unordered_map<std::string, bool> all_handle;
        auto note_handle = [&](const std::string& name, bool handle) {
            if (name.empty()) return;
            auto it = all_handle.find(name);
            if (it == all_handle.end()) all_handle[name] = handle;
            else it->second = it->second && handle;
        };
        auto note = [&](const std::string& name, bool owning) {
            if (name.empty()) return;
            auto it = all_owning.find(name);
            if (it == all_owning.end()) all_owning[name] = owning;
            else it->second = it->second && owning;
        };
        for (size_t i = 0; i < fn.params.size(); i++) {
            if (sig.params[i].kind != Kind::Agg) continue;
            note(fn.params[i].name, fn.params[i].name != "self" &&
                 !(i < sig.param_ref.size() && sig.param_ref[i]));
        }
        for (auto& blk : fn.blocks) for (auto& ins : blk.instrs) {
            if (!ins.dest.empty()) {
                bool owning = false;
                switch (ins.op) {
                    case IROpcode::Alloca:
                    case IROpcode::Spawn:
                    case IROpcode::CallClosure:
                        owning = true;
                        break;
                    case IROpcode::Call: case IROpcode::TailCall: {
                        auto it = cg.fns.find(ins.extra);
                        owning = it != cg.fns.end() && it->second.fn &&
                                 !it->second.fn->blocks.empty();
                        // An extern forge return is a fresh block
                        // this backend allocates and unpacks into
                        // (struct-by-value FFI): uniquely owned.
                        if (it != cg.fns.end() && it->second.fn &&
                            it->second.fn->is_extern &&
                            it->second.ret.kind == Kind::Agg)
                            owning = true;
                        // pop/remove_at transfer the element out of
                        // the container: this slot is its unique
                        // owner now (every escape copies/retains).
                        // get/first/last alias a live element and
                        // stay non-owning.
                        if (ins.extra == "$coll:pop" ||
                            ins.extra == "$collptr:pop" ||
                            ins.extra == "$coll:remove_at" ||
                            ins.extra == "$collptr:remove_at")
                            owning = true;
                        break;
                    }
                    default: break;
                }
                note(reg_name(ins.dest), owning);
                note_handle(reg_name(ins.dest),
                    ins.op == IROpcode::Call &&
                    (ins.extra == "$coll:keys" || ins.extra == "$coll:values" ||
                     ins.extra == "$coll:to_vec" || ins.extra == "$collptr:keys" ||
                     ins.extra == "$collptr:values" || ins.extra == "$collptr:to_vec"));
            }
            if (ins.op == IROpcode::EnumMatch &&
                ins.operands.size() >= 2 && !ins.operands[1].empty())
                note(reg_name(ins.operands[1]), true);
            if (ins.op == IROpcode::Store && ins.operands.size() == 2 &&
                is_reg(ins.operands[1])) {
                bool compound = ins.extra == "+=" || ins.extra == "-=" ||
                    ins.extra == "*=" || ins.extra == "/=" ||
                    ins.extra == "%=" || ins.extra == "&=" ||
                    ins.extra == "|=" || ins.extra == "^=" ||
                    ins.extra == "<<=" || ins.extra == ">>=";
                note(reg_name(ins.operands[1]), !compound);
                note_handle(reg_name(ins.operands[1]), false);
            }
        }
        for (auto& [name, owning] : all_owning) {
            if (!owning || !slot.count(name) || captures_.count(name))
                continue;
            auto it = reg_type.find(name);
            if (it != reg_type.end() && it->second.kind == Kind::Agg)
                agg_owned_slots.insert(name);
        }
        for (auto& [name, handle] : all_handle) {
            if (!handle || !slot.count(name) || captures_.count(name))
                continue;
            auto it = reg_type.find(name);
            if (it != reg_type.end() && it->second.kind == Kind::Agg &&
                !agg_owned_slots.count(name))
                agg_handle_slots.insert(name);
        }
        // Move-elision candidates (identical to x86_64).
        {
            std::unordered_map<std::string, int> uses, defs;
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
                for (auto& o : ins.operands)
                    if (is_reg(o)) uses[reg_name(o)]++;
            for (int bi = 0; bi < (int)fn.blocks.size(); bi++)
                for (int ii = 0; ii < (int)fn.blocks[bi].instrs.size(); ii++) {
                    const auto& ins = fn.blocks[bi].instrs[ii];
                    if (ins.dest.empty() || !is_reg(ins.dest)) continue;
                    std::string n = reg_name(ins.dest);
                    defs[n]++;
                    bool fresh = false;
                    switch (ins.op) {
                        case IROpcode::Alloca:
                        case IROpcode::Spawn:
                        case IROpcode::CallClosure:
                            fresh = true;
                            break;
                        case IROpcode::Call: case IROpcode::TailCall: {
                            auto it = cg.fns.find(ins.extra);
                            fresh = it != cg.fns.end() && it->second.fn &&
                                    !it->second.fn->blocks.empty();
                            if (it != cg.fns.end() && it->second.fn &&
                                it->second.fn->is_extern &&
                                it->second.ret.kind == Kind::Agg)
                                fresh = true;
                            if (ins.extra == "$coll:pop" ||
                                ins.extra == "$collptr:pop" ||
                                ins.extra == "$coll:remove_at" ||
                                ins.extra == "$collptr:remove_at")
                                fresh = true;
                            break;
                        }
                        default: break;
                    }
                    if (fresh) move_def_at_[n] = {bi, ii};
                    else move_def_at_.erase(n);
                }
            for (auto& [n, at] : move_def_at_) {
                (void)at;
                if (defs[n] != 1 || uses[n] != 1) continue;
                if (!slot.count(n) || captures_.count(n) ||
                    field_refs.count(n) || cg.globals.count(n))
                    continue;
                auto it = reg_type.find(n);
                if (it == reg_type.end() || it->second.kind != Kind::Agg)
                    continue;
                move_eligible_.insert(n);
            }
        }
    }
    void release_all_owned_slots() {
        for (auto& [n, off] : slot) {
            auto it = reg_type.find(n);
            if (it == reg_type.end()) continue;
            if (captures_.count(n)) continue;
            if (field_refs.count(n)) continue;
            if (owned_kind(it->second.kind)) {
                load_slot(0, off);
                release_x0(it->second.kind);
            } else if (it->second.kind == Kind::Agg &&
                       agg_owned_slots.count(n)) {
                load_slot(0, off);
                free_agg_x0(it->second.name);
            } else if (it->second.kind == Kind::Agg &&
                       agg_handle_slots.count(n)) {
                load_slot(0, off);
                free_handle_x0();
            } else continue;
            store_slot(off, 31); // xzr
        }
    }
    // Store x0/d0 (converted to t) into dest register/global.
    // plain=true: word as-is, no copy-in/release (append path).
    bool store_dest(const std::string& dest, VType t, bool plain = false,
                    bool fresh = false) {
        std::string n = reg_name(dest);
        if (field_refs.count(n) && slot.count(n)) {
            // Displaced field value freed/released (see x86_64).
            if (!plain && !fresh && owned_kind(t.kind)) copy_in_x0(t.kind);
            if (t.kind == Kind::Float) w(0x9E660000u); // fmov x0, d0
            if (!plain && (owned_kind(t.kind) || t.kind == Kind::Agg)) {
                stage_x0(31);
                load_slot(0, slot[n]);          // x0 = &field
                load_ptr_off(0, 0, 0);          // x0 = old value
                if (t.kind == Kind::Agg) free_agg_x0(t.name);
                else release_x0(t.kind);
                load_slot(0, arg_temp(31));
            }
            mov_r(1, 0);                        // x1 = value
            load_slot(0, slot[n]);              // x0 = &field
            store_ptr_off(0, 0, 1);
            return true;
        }
        if (!plain && owned_kind(t.kind)) {
            if (!fresh) {
            // Copy in first, then release displaced (see x86_64).
            copy_in_x0(t.kind);
            }
            stage_x0(31);
            auto cap0 = captures_.find(n);
            if (cap0 != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                load_slot(0, slot[env_param_]);
                load_ptr_off(0, 0, cap0->second.first);
                release_x0(t.kind);
            } else {
                auto git0 = cg.globals.find(n);
                if (git0 != cg.globals.end() && !slot.count(n)) {
                    load_sym(0, git0->second.sym);
                    release_x0(t.kind);
                } else if (slot.count(n)) {
                    load_slot(0, slot[n]);
                    release_x0(t.kind);
                }
            }
            load_slot(0, arg_temp(31));
        }
        if (!plain && t.kind == Kind::Agg) {
            // Displaced aggregate freed (see x86_64 store_dest).
            auto cap0 = captures_.find(n);
            auto git0 = cg.globals.find(n);
            bool owned_slot = agg_owned_slots.count(n) && slot.count(n) &&
                              !captures_.count(n) && !field_refs.count(n);
            bool handle_slot = agg_handle_slots.count(n) && slot.count(n) &&
                               !captures_.count(n) && !field_refs.count(n);
            if (owned_slot || handle_slot || cap0 != captures_.end() ||
                (git0 != cg.globals.end() && !slot.count(n))) {
                stage_x0(31);
                if (cap0 != captures_.end()) {
                    if (env_param_.empty() || !slot.count(env_param_))
                        return unsup("closure capture '" + n +
                                     "' without an environment");
                    load_slot(0, slot[env_param_]);
                    load_ptr_off(0, 0, cap0->second.first);
                } else if (owned_slot || handle_slot) {
                    load_slot(0, slot[n]);
                } else {
                    load_sym(0, git0->second.sym);
                }
                if (handle_slot && !owned_slot && cap0 == captures_.end())
                    free_handle_x0();
                else
                    free_agg_x0(t.name);
                load_slot(0, arg_temp(31));
            }
        }
        auto cap_it = captures_.find(n);
        if (cap_it != captures_.end()) {
            if (env_param_.empty() || !slot.count(env_param_))
                return unsup("closure capture '" + n + "' without an environment");
            if (t.kind == Kind::Float) w(0x9E660000u);
            mov_r(1, 0);
            load_slot(0, slot[env_param_]);
            store_ptr_off(0, cap_it->second.first, 1);
            return true;
        }
        auto git = cg.globals.find(n);
        if (git != cg.globals.end() && !slot.count(n)) {
            if (t.kind == Kind::Float) w(0x9E660000u);
            store_sym(git->second.sym, 0);
            return true;
        }
        auto sit = slot.find(n);
        if (sit == slot.end()) return unsup("register '" + dest + "' with no storage");
        if (t.kind == Kind::Float) store_slot_d(sit->second, 0);
        else {
            store_slot(sit->second, 0);
            auto ar = alloc_regs_.find(n);
            if (ar != alloc_regs_.end()) mov_r(ar->second, 0);
        }
        return true;
    }
    // Call with args staged in arg temps 0..n-1 (types given);
    // indirect_temp >= 0 calls through the fn pointer staged there.
    bool call_staged(const std::string& sym, const std::vector<VType>& arg_types,
                     int indirect_temp = -1,
                     const std::vector<bool>& force_stack = {}) {
        int n_int = 0, n_float = 0, stack_bytes = 0;
        struct Place { bool is_float; int reg; int stack_off; };
        std::vector<Place> places;
        for (size_t ai = 0; ai < arg_types.size(); ai++) {
            auto& t = arg_types[ai];
            if (ai < force_stack.size() && force_stack[ai]) {
                places.push_back({t.kind == Kind::Float, -1, stack_bytes});
                stack_bytes += 8;
            } else if (t.kind == Kind::Float) {
                if (n_float < 8) places.push_back({true, n_float++, -1});
                else { places.push_back({true, -1, stack_bytes}); stack_bytes += 8; }
            } else {
                if (n_int < 8) places.push_back({false, n_int++, -1});
                else { places.push_back({false, -1, stack_bytes}); stack_bytes += 8; }
            }
        }
        int stack_alloc = (stack_bytes + 15) / 16 * 16;
        if (stack_alloc) add_imm(31, 31, -stack_alloc); // sub sp, sp, #n
        for (size_t i = 0; i < arg_types.size(); i++) {
            auto& pl = places[i];
            if (pl.stack_off >= 0) {
                load_slot(9, arg_temp((int)i));
                w(0xF9000000u | ((pl.stack_off / 8) << 10) | (31 << 5) | 9);
            } else if (pl.is_float) {
                load_slot_d(pl.reg, arg_temp((int)i));
            } else {
                load_slot(pl.reg, arg_temp((int)i));
            }
        }
        if (indirect_temp >= 0) {
            load_slot(9, arg_temp(indirect_temp));
            w(0xD63F0000u | (9 << 5)); // blr x9
        } else {
            call_sym(sym);
        }
        if (stack_alloc) add_imm(31, 31, stack_alloc);
        return true;
    }
    bool emit_call(const std::string& sym,
                   const std::vector<std::pair<std::string, VType>>& args) {
        if ((int)args.size() > 24) return unsup("call with more than 24 arguments");
        for (size_t i = 0; i < args.size(); i++) {
            if (!load_operand(args[i].first, args[i].second)) return false;
            if (args[i].second.kind == Kind::Float) stage_d0((int)i);
            else stage_x0((int)i);
        }
        std::vector<VType> ts;
        for (auto& a : args) ts.push_back(a.second);
        return call_staged(sym, ts);
    }
    bool stage_ref_arg(const std::string& o, VType pt, int i) {
        if (is_reg(o)) {
            std::string n = reg_name(o);
            auto cap_it = captures_.find(n);
            if (cap_it != captures_.end()) {
                if (env_param_.empty() || !slot.count(env_param_))
                    return unsup("closure capture '" + n + "' without an environment");
                load_slot(0, slot[env_param_]);
                if (cap_it->second.first) add_imm(0, 0, cap_it->second.first);
                stage_x0(i);
                return true;
            }
            if (field_refs.count(n) && slot.count(n)) {
                load_slot(0, slot[n]);
                stage_x0(i);
                return true;
            }
            auto git = cg.globals.find(n);
            if (git != cg.globals.end() && !slot.count(n)) {
                lea_sym(0, git->second.sym);
                stage_x0(i);
                return true;
            }
            if (slot.count(n)) {
                add_imm(0, 29, slot[n]);
                stage_x0(i);
                return true;
            }
            return unsup("ref/mut_ref argument '" + o + "' with no storage");
        }
        if (!load_operand(o, pt)) return false;
        if (pt.kind == Kind::Float) stage_d0(32 + i);
        else stage_x0(32 + i);
        add_imm(0, 29, arg_temp(32 + i));
        stage_x0(i);
        return true;
    }

    bool emit() {
        infer_types();
        allocate_slots();
        classify_agg_slots();
        compute_regalloc();
        std::string sym = mangle(fn.name);
        size_t start = e().pos();
        e().label(".Lfn_" + sym);
        w(0xA9BF7BFDu);            // stp x29, x30, [sp, #-16]!
        w(0x910003FDu);            // mov x29, sp
        if (frame_size > 16) add_imm(31, 31, -(frame_size - 16));
        for (size_t i = 0; i < alloc_save_regs_.size(); i++)
            store_slot(arg_temp(80 + (int)i), alloc_save_regs_[i]);
        // Zero the slots that need it via xzr (see x86_64):
        // x0 still holds the first argument (or main's argc),
        // stored into its slot below.
        {
            std::unordered_set<std::string> must_zero;
            for (auto& [n, t] : reg_type)
                if (owned_kind(t.kind) ||
                    (t.kind == Kind::Agg && (agg_owned_slots.count(n) || agg_handle_slots.count(n))))
                    must_zero.insert(n);
            auto need = slots_needing_zero(fn, must_zero);
            for (auto& [n, off] : slot)
                if (need.count(n)) store_slot(off, 31);
        }
        if (fn.name == "main") {
            store_slot(arg_temp(0), 0);
            store_slot(arg_temp(1), 1);
            if (!call_staged("xprt_args_init", {vt_int(32), vt_int(64)}))
                return false;
            for (auto& [gsym, tname] : cg.agg_globals) {
                mov_imm64(0, 0);
                if (!clone_agg_x0(tname)) return false; // empty shape
                store_sym(gsym, 0);
            }
            for (auto& [gsym, text] : cg.str_globals) {
                std::string rsym = e().intern_rodata(text, true);
                lea_sym(0, rsym);
                call_sym("xprt_str_new");
                store_sym(gsym, 0);
            }
        } else {
            int n_int = 0, n_float = 0, stack_off = 16; // [x29+16] first stack arg
            for (size_t i = 0; i < fn.params.size(); i++) {
                VType t = sig.params[i];
                if (t.kind == Kind::Unsupported)
                    return unsup("parameter '" + fn.params[i].name +
                                 "' of type '" + t.name + "'");
                bool is_ref = i < sig.param_ref.size() && sig.param_ref[i];
                int32_t off = slot[fn.params[i].name];
                if (t.kind == Kind::Float && !is_ref) {
                    if (n_float < 8) store_slot_d(off, n_float++);
                    else {
                        add_imm(16, 29, stack_off); stack_off += 8;
                        w(0xF9400000u | (16 << 5) | 9);
                        store_slot(off, 9);
                    }
                } else {
                    if (n_int < 8) store_slot(off, n_int++);
                    else {
                        add_imm(16, 29, stack_off); stack_off += 8;
                        w(0xF9400000u | (16 << 5) | 9);
                        store_slot(off, 9);
                    }
                }
            }
            for (size_t i = 0; i < fn.params.size(); i++) {
                if (!owned_kind(sig.params[i].kind)) continue;
                if (i < sig.param_ref.size() && sig.param_ref[i]) continue;
                load_slot(0, slot[fn.params[i].name]);
                copy_in_x0(sig.params[i].kind);
                store_slot(slot[fn.params[i].name], 0);
            }
            // Aggregate parameters are copies (value semantics),
            // except implicit self and ref/mut_ref parameters,
            // whose mutation must reach the caller.
            for (size_t i = 0; i < fn.params.size(); i++) {
                VType t = sig.params[i];
                if (t.kind != Kind::Agg) continue;
                if (fn.params[i].name == "self") continue;
                if (i < sig.param_ref.size() && sig.param_ref[i]) continue;
                load_slot(0, slot[fn.params[i].name]);
                if (!clone_agg_x0(t.name)) return false;
                store_slot(slot[fn.params[i].name], 0);
            }
        }
        for (auto& prm : fn.params) {
            auto ar = alloc_regs_.find(prm.name);
            if (ar != alloc_regs_.end())
                load_slot(ar->second, slot[prm.name]);
        }
        {
            // Compare+branch fusion (identical to x86_64).
            std::unordered_map<std::string, int> uses;
            for (auto& blk : fn.blocks) for (auto& ins : blk.instrs)
                for (auto& o : ins.operands)
                    if (is_reg(o)) uses[reg_name(o)]++;
            for (size_t bi = 0; bi < fn.blocks.size(); bi++) {
                const auto& blk = fn.blocks[bi];
                cur_block_ = (int)bi;
                e().label(".L" + sym + "_" + blk.label);
                for (size_t ii = 0; ii < blk.instrs.size(); ii++) {
                    cur_instr_ = (int)ii;
                    const auto& ins = blk.instrs[ii];
                    bool is_cmp = ins.op == IROpcode::Eq ||
                        ins.op == IROpcode::Ne || ins.op == IROpcode::Lt ||
                        ins.op == IROpcode::Le || ins.op == IROpcode::Gt ||
                        ins.op == IROpcode::Ge;
                    if (is_cmp && ii + 1 < blk.instrs.size() &&
                        blk.instrs[ii + 1].op == IROpcode::BrCond &&
                        blk.instrs[ii + 1].operands.size() == 3 &&
                        blk.instrs[ii + 1].operands[0] == ins.dest &&
                        uses[reg_name(ins.dest)] == 1) {
                        if (emit_compare_branch(ins, blk.instrs[ii + 1],
                                                sym)) {
                            if (!err.empty()) return false;
                            ii++;
                            continue;
                        }
                    }
                    if (!emit_instr(ins)) return false;
                }
            }
        }
        e().defined.push_back({sym, 1, start, e().pos() - start, true});
        return true;
    }
    // Compare + conditional branch fused (integer operands only;
    // identical contract to x86_64).
    bool emit_compare_branch(const IRInstr& ins, const IRInstr& br,
                             const std::string& sym) {
        if (ins.operands.size() != 2) return false;
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        auto int_like = [](VType t) {
            return t.kind == Kind::Int || t.kind == Kind::Bool ||
                   t.kind == Kind::Char;
        };
        if (!int_like(a) && !int_like(b)) return false;
        if (a.kind == Kind::Float || b.kind == Kind::Float ||
            a.kind == Kind::Str || b.kind == Kind::Str ||
            a.kind == Kind::Agg || b.kind == Kind::Agg)
            return false;
        VType it = a.kind == Kind::Int ? a : b.kind == Kind::Int ? b
                                                                : vt_int(64);
        Literal rb = parse_literal(ins.operands[1]);
        if (!load_operand(ins.operands[0], it)) return true;
        if (rb.is_literal && rb.type.kind == Kind::Int) {
            mov_imm64(1, (uint64_t)rb.i);
        } else {
            mov_r(3, 0);                   // x3 = lhs
            if (!load_operand(ins.operands[1], it)) return true;
            mov_r(1, 0);                   // x1 = rhs
            mov_r(0, 3);
        }
        cmp_r(0, 1);
        int cond;
        if (it.uns) {
            cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                 : ins.op == IROpcode::Lt ? 3 : ins.op == IROpcode::Le ? 9
                 : ins.op == IROpcode::Gt ? 8 : 2;
        } else {
            cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                 : ins.op == IROpcode::Lt ? 11 : ins.op == IROpcode::Le ? 13
                 : ins.op == IROpcode::Gt ? 12 : 10;
        }
        jcc_label(cond, ".L" + sym + "_" + br.operands[1]);
        jmp_label(".L" + sym + "_" + br.operands[2]);
        return true;
    }
    void epilogue() {
        for (size_t i = 0; i < alloc_save_regs_.size(); i++)
            load_slot(alloc_save_regs_[i], arg_temp(80 + (int)i));
        if (frame_size > 16) add_imm(31, 31, frame_size - 16);
        w(0xA8C17BFDu); // ldp x29, x30, [sp], #16
        w(0xD65F03C0u); // ret
    }

    bool emit_instr(const IRInstr& ins) {
        lit_temps_.clear();
        lit_depth_++;
        bool ok = emit_instr_inner(ins);
        lit_depth_--;
        // Capsule arena: a str/agg/closure temporary produced
        // inside a capsule holds an arena pointer; record its
        // slot so capsule exit nulls it before bulk release
        // (otherwise the frame-exit release frees arena memory).
        if (ok && !capsule_slots_.empty() && !ins.dest.empty()) {
            auto it = reg_type.find(reg_name(ins.dest));
            if (it != reg_type.end() &&
                (it->second.kind == Kind::Str ||
                 it->second.kind == Kind::Agg ||
                 it->second.kind == Kind::Closure)) {
                capsule_slots_.back().insert(reg_name(ins.dest));
                if (it->second.kind == Kind::Closure &&
                    (ins.op == IROpcode::MakeClosure ||
                     ins.op == IROpcode::Call ||
                     ins.op == IROpcode::TailCall ||
                     ins.op == IROpcode::CallClosure))
                    capsule_closure_owned_.back().insert(
                        reg_name(ins.dest));
            }
        }
        if (ok && ins.op != IROpcode::Ret) release_lit_temps();
        else lit_temps_.clear();
        return ok;
    }
    bool emit_instr_inner(const IRInstr& ins) {
        switch (ins.op) {
            case IROpcode::Nop:
                if (ins.extra == "unknown_stmt")
                    return unsup("statement the IR lowering could not represent (unknown_stmt)");
                return true;
            case IROpcode::Alloca: {
                VType t = operand_type(ins.dest);
                if (t.kind == Kind::Unsupported) return unsup(t.name);
                std::string n = reg_name(ins.dest);
                if (!capsule_slots_.empty()) capsule_slots_.back().insert(n);
                if (owned_kind(t.kind) && slot.count(n) && !captures_.count(n)) {
                    load_slot(0, slot[n]);
                    release_x0(t.kind);
                }
                if (ins.extra.rfind("struct:", 0) != 0 &&
                    t.kind == Kind::Agg && agg_owned_slots.count(n) &&
                    slot.count(n) && !captures_.count(n)) {
                    load_slot(0, slot[n]);
                    free_agg_x0(t.name);
                    store_slot(slot[n], 31);
                }
                if (ins.extra.rfind("struct:", 0) == 0 && t.kind == Kind::Agg) {
                    AggLayout L = agg_layout(cg.mod, t.name);
                    if (L.kind == "Vec") {
                        call_sym("xprt_vec_new");
                    } else if (L.kind == "Map" || L.kind == "Set") {
                        bool is_map = L.kind == "Map";
                        std::string key_t = L.args.empty() ? "int" : L.args[0];
                        VType kt = type_from_name(key_t);
                        if (kt.kind == Kind::Agg) {
                            std::string rsym = e().intern_rodata(
                                key_descriptor(cg.mod, key_t), true);
                            lea_sym(0, rsym);
                            call_sym(is_map ? "xprt_hmap_new_blob_desc"
                                            : "xprt_hset_new_blob_desc");
                        } else {
                            mov_imm64(0, kt.kind == Kind::Str ? 1 : 0);
                            call_sym(is_map ? "xprt_hmap_new" : "xprt_hset_new");
                        }
                    } else {
                        mov_imm64(0, (uint64_t)(agg_block_words(cg.mod, t.name) * 8));
                        call_sym("xprt_env_alloc");
                    }
                    return store_dest(ins.dest, t);
                }
                mov_imm64(0, 0);
                return store_dest(ins.dest, vt_int(64));
            }
            case IROpcode::Load: {
                if (ins.operands.size() != 1) return unsup("load with bad operands");
                VType t = operand_type(ins.dest);
                if (!t.known()) t = vt_int(64);
                VType ot = operand_type(ins.operands[0]);
                // Self snapshot: see the x86_64 emitter.
                if (ins.ty.empty() && ot.kind == Kind::Agg) {
                    if (!load_operand(ins.operands[0], ot)) return false;
                    return store_dest(ins.dest, ot);
                }
                VType want = (ot.kind == Kind::Agg || ot.kind == Kind::Ptr ||
                              ot.kind == Kind::Str || ot.kind == Kind::Closure)
                                 ? ot : vt_int(64);
                if (!load_operand(ins.operands[0], want)) return false;
                load_ptr_off(0, 0, 0);
                if (t.kind == Kind::Float) w(0x9E670000u);
                else if (t.kind == Kind::Int) extend_x0(t.width, t.uns);
                return store_dest(ins.dest, t);
            }
            case IROpcode::AddrOf: {
                if (ins.operands.size() != 1 || !is_reg(ins.operands[0]))
                    return unsup("address-of a non-variable");
                std::string n = reg_name(ins.operands[0]);
                // Aggregate receiver first (see x86_64 AddrOf):
                // a ref aggregate parameter dereferences to the
                // aggregate pointer; the slot address is not self.
                VType ot = operand_type(ins.operands[0]);
                if (ot.kind == Kind::Agg) {
                    if (!load_operand(ins.operands[0], ot)) return false;
                    return store_dest(ins.dest, ot);
                }
                if (ref_params_.count(n) && slot.count(n)) {
                    load_slot(0, slot[n]);
                    return store_dest(ins.dest, vt_int(64));
                }
                auto cap_it = captures_.find(n);
                if (cap_it != captures_.end()) {
                    if (env_param_.empty() || !slot.count(env_param_))
                        return unsup("closure capture '" + n + "' without an environment");
                    load_slot(0, slot[env_param_]);
                    if (cap_it->second.first) add_imm(0, 0, cap_it->second.first);
                    return store_dest(ins.dest, vt_int(64));
                }
                auto git = cg.globals.find(n);
                if (git != cg.globals.end() && !slot.count(n))
                    lea_sym(0, git->second.sym);
                else if (slot.count(n)) add_imm(0, 29, slot[n]);
                else return unsup("address-of unknown register '" + ins.operands[0] + "'");
                return store_dest(ins.dest, vt_int(64));
            }
            case IROpcode::Store: return emit_store(ins);
            case IROpcode::Br:
                jmp_label(".L" + mangle(fn.name) + "_" + ins.operands[0]);
                return true;
            case IROpcode::BrCond: {
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                cmp_imm0(0);
                jcc_label(1, ".L" + mangle(fn.name) + "_" + ins.operands[1]); // ne
                jmp_label(".L" + mangle(fn.name) + "_" + ins.operands[2]);
                return true;
            }
            case IROpcode::Ret: return emit_ret(ins);
            case IROpcode::Beam: return emit_beam(ins);
            case IROpcode::CapsuleEnter:
                capsule_slots_.emplace_back();
                capsule_closure_owned_.emplace_back();
                return emit_call("xprt_capsule_enter", {});
            case IROpcode::CapsuleExit: {
                if (!capsule_slots_.empty()) {
                    for (auto& n : capsule_slots_.back()) {
                        if (!slot.count(n) || captures_.count(n)) continue;
                        if (capsule_closure_owned_.back()
                                .count(n)) {
                            load_slot(0, slot[n]);
                            release_x0(Kind::Closure);
                        }
                        store_slot(slot[n], 31); // xzr
                    }
                    if (!ins.extra.empty()) {
                        capsule_slots_.pop_back();
                        capsule_closure_owned_.pop_back();
                    }
                }
                return emit_call("xprt_capsule_exit", {});
            }
            case IROpcode::Call: case IROpcode::TailCall:
                return emit_call_instr(ins);
            case IROpcode::Add: case IROpcode::Sub: case IROpcode::Mul:
            case IROpcode::Div: case IROpcode::Mod:
                return emit_arith(ins);
            case IROpcode::Eq: case IROpcode::Ne: case IROpcode::Lt:
            case IROpcode::Le: case IROpcode::Gt: case IROpcode::Ge:
                return emit_compare(ins);
            case IROpcode::And: case IROpcode::Or: {
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                stage_x0(0);
                if (!load_operand(ins.operands[1], vt_simple(Kind::Bool))) return false;
                load_slot(1, arg_temp(0));
                alu_r(ins.op == IROpcode::And ? 0x8A000000u : 0xAA000000u, 0, 0, 1);
                return store_dest(ins.dest, vt_simple(Kind::Bool));
            }
            case IROpcode::Not: {
                if (ins.extra == "bitwise") {
                    VType t = operand_type(ins.dest);
                    if (!t.known()) t = vt_int(64);
                    if (!ins.ty.empty()) t = type_from_name(ins.ty);
                    if (!load_operand(ins.operands[0], t)) return false;
                    w(0xAA2003E0u); // mvn x0, x0
                    if (t.kind == Kind::Int) extend_x0(t.width, t.uns);
                    return store_dest(ins.dest, t);
                }
                if (!load_operand(ins.operands[0], vt_simple(Kind::Bool))) return false;
                mov_imm64(1, 1);
                alu_r(0xCA000000u, 0, 0, 1); // eor x0, x0, x1
                return store_dest(ins.dest, vt_simple(Kind::Bool));
            }
            case IROpcode::Chronos:
                return emit_call("xprt_chronos", {{ins.operands[0], vt_int(64)}});
            case IROpcode::Bypass: case IROpcode::Proc: case IROpcode::Env: {
                std::string sym = ins.op == IROpcode::Bypass ? "xprt_bypass"
                                : ins.op == IROpcode::Proc ? "xprt_proc" : "xprt_env_get";
                if (ins.op == IROpcode::Env) {
                    std::string rsym = e().intern_rodata(ins.extra, true);
                    lea_sym(0, rsym);
                    call_sym(sym);
                } else {
                    if (!load_operand(ins.operands[0], vt_simple(Kind::Str))) return false;
                    stage_x0(0);
                    if (!call_staged("xprt_str_cstr", {vt_simple(Kind::Str)})) return false;
                    stage_x0(0);
                    if (!call_staged(sym, {vt_int(64)})) return false;
                }
                if (!ins.dest.empty())
                    return store_dest(ins.dest, vt_simple(Kind::Str));
                return true;
            }
            case IROpcode::Unreachable:
                w(0xD4200020u); // brk #1
                return true;
            case IROpcode::Spawn: return emit_spawn(ins);
            case IROpcode::GEP: case IROpcode::GEPAddr:
                return emit_gep(ins);
            case IROpcode::EnumMatch: return emit_enum_match(ins);
            case IROpcode::MakeClosure: return emit_make_closure(ins);
            case IROpcode::CallClosure: return emit_call_closure(ins);
            case IROpcode::Phi:
                return unsup("phi node (not produced by current IR lowering)");
            case IROpcode::Emit: case IROpcode::Absorb:
                return emit_event(ins);
            case IROpcode::Quantum: case IROpcode::Await: case IROpcode::Yield:
                return unsup("async/quantum construct '" + ir_opcode_name(ins.op) + "'");
            case IROpcode::Trunc: case IROpcode::ZExt: case IROpcode::SExt:
            case IROpcode::FPToI: case IROpcode::IToFP: case IROpcode::Bitcast:
                return unsup("conversion opcode '" + ir_opcode_name(ins.op) + "'");
            default:
                return unsup("opcode '" + ir_opcode_name(ins.op) + "'");
        }
    }

// emit/absorb: see the x86_64 emitter — synchronous xprt
    // event-bus dispatch, registration order.
    bool emit_event(const IRInstr& ins) {
        if (ins.operands.empty())
            return unsup("event emit/absorb with no event name");
        Literal ev = parse_literal(ins.operands[0]);
        if (!ev.is_literal || ev.type.kind != Kind::Str)
            return unsup("event emit/absorb with a non-literal event name");
        std::string sym = e().intern_rodata(ev.s, true);
        lea_sym(0, sym);                     // x0 = event name
        if (ins.op == IROpcode::Absorb) {
            if (!cg.fns.count(ins.extra))
                return unsup("absorb handler '" + ins.extra + "' not found");
            lea_sym(1, mangle(ins.extra));   // x1 = handler
            call_sym("xprt_absorb");
        } else {
            std::string empty = e().intern_rodata("", true);
            lea_sym(1, empty);               // x1 = data ("")
            call_sym("xprt_emit");
        }
        return true;
    }

    bool emit_spawn(const IRInstr& ins) {
        VType dt = operand_type(ins.dest);
        if (dt.kind != Kind::Agg)
            return unsup("construction of '" + ins.extra + "'");
        int tag = -1;
        std::vector<std::string> payload_types;
        if (ins.extra != "tuple") {
            size_t cc = ins.extra.rfind("::");
            if (cc == std::string::npos)
                return unsup("construction of '" + ins.extra + "'");
            AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, cc));
            std::string var = ins.extra.substr(cc + 2);
            if (!L.enm)
                return unsup("enum construction '" + ins.extra +
                             "' with no enum declaration in the module");
            for (size_t v = 0; v < L.enm->variants.size(); v++)
                if (L.enm->variants[v].name == var) {
                    tag = (int)v;
                    for (auto& pl : L.enm->variants[v].payload)
                        payload_types.push_back(param_type_name(pl));
                }
            if (tag < 0)
                return unsup("enum variant '" + ins.extra + "' not declared");
        } else {
            AggLayout L = agg_layout(cg.mod, dt.name);
            payload_types = L.args;
        }
        if (ins.operands.size() > 20)
            return unsup("construction with more than 20 payload values");
        for (size_t i = 0; i < ins.operands.size(); i++) {
            VType pt = i < payload_types.size()
                ? type_from_name(payload_types[i])
                : operand_type(ins.operands[i]);
            if (!pt.known()) pt = vt_int(64);
            if (!load_operand(ins.operands[i], pt)) return false;
            if (pt.kind == Kind::Float) stage_d0((int)i + 1);
            else {
                bool mv = pt.kind == Kind::Agg &&
                          move_eligible(ins.operands[i]);
                if (!mv && !copy_word_x0(pt)) return false;
                stage_x0((int)i + 1);
                if (mv) consume_move_body(ins.operands[i]);
            }
        }
        int words = agg_block_words(cg.mod, dt.name);
        mov_imm64(0, (uint64_t)(words * 8));
        call_sym("xprt_env_alloc");            // x0 = block
        stage_x0(0);
        int base = tag >= 0 ? 1 : 0;
        if (tag >= 0) {
            mov_imm64(1, (uint64_t)tag);
            load_slot(0, arg_temp(0));
            store_ptr_off(0, 0, 1);
        }
        for (size_t i = 0; i < ins.operands.size(); i++) {
            load_slot(1, arg_temp((int)i + 1));  // x1 = payload
            load_slot(0, arg_temp(0));
            store_ptr_off(0, (int32_t)(8 * (base + (int)i)), 1);
        }
        load_slot(0, arg_temp(0));
        return store_dest(ins.dest, dt);
    }

    bool emit_gep(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("field access with no object");
        VType bt = operand_type(ins.operands[0]);
        if (bt.kind != Kind::Agg)
            return unsup("field access '." + ins.extra + "' on " + type_desc(bt));
        int idx = -1;
        std::string ft = agg_field_type(cg.mod, bt.name, ins.extra, &idx);
        if (idx < 0)
            return unsup("field '." + ins.extra + "' of '" + bt.name +
                         "' (no such field in the module declaration)");
        if (!load_operand(ins.operands[0], bt)) return false;
        cmp_imm0(0);
        std::string l_ok = unique_label("gep_ok");
        jcc_label(1, l_ok); // ne
        panic_msg("field access on an empty aggregate value");
        e().label(l_ok);
        if (idx > 0) add_imm(0, 0, idx * 8);
        field_refs.insert(reg_name(ins.dest));
        std::string n = reg_name(ins.dest);
        if (!slot.count(n)) return unsup("field reference with no storage");
        store_slot(slot[n], 0);
        return true;
    }

    bool emit_enum_match(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("enum probe with no subject");
        size_t dot = ins.extra.rfind('.');
        if (dot == std::string::npos)
            return unsup("enum probe '" + ins.extra + "'");
        AggLayout L = agg_layout(cg.mod, ins.extra.substr(0, dot));
        std::string var = ins.extra.substr(dot + 1);
        if (!L.enm)
            return unsup("enum probe '" + ins.extra +
                         "' with no enum declaration in the module");
        int tag = -1;
        std::vector<std::string> payload_types;
        for (size_t v = 0; v < L.enm->variants.size(); v++)
            if (L.enm->variants[v].name == var) {
                tag = (int)v;
                for (auto& pl : L.enm->variants[v].payload)
                    payload_types.push_back(param_type_name(pl));
            }
        if (tag < 0) return unsup("enum variant '" + ins.extra + "' not declared");
        VType st = operand_type(ins.operands[0]);
        if (!load_operand(ins.operands[0],
                          st.kind == Kind::Agg ? st : vt_int(64)))
            return false;
        stage_x0(0);                               // subject block
        cmp_imm0(0);
        std::string l_null = unique_label("enm_null");
        std::string l_done = unique_label("enm_done");
        jcc_label(0, l_null);                      // eq: empty -> no match
        load_ptr_off(0, 0, 0);                     // x0 = tag
        mov_imm64(1, (uint64_t)tag);
        cmp_r(0, 1);
        cset(0, 0);                                // eq
        stage_x0(1);                               // match flag
        // Payload extraction only on a tag match (see x86_64).
        std::string l_skip = unique_label("enm_skip");
        if (ins.operands.size() >= 2 && !ins.operands[1].empty()) {
            load_slot(0, arg_temp(1));
            cmp_imm0(0);
            jcc_label(0, l_skip);                  // eq: no match
            long idx = ins.operands.size() >= 3
                ? std::strtol(ins.operands[2].c_str(), nullptr, 10) : 0;
            VType pt = idx >= 0 && idx < (long)payload_types.size()
                ? type_from_name(payload_types[idx]) : vt_int(64);
            load_slot(0, arg_temp(0));
            load_ptr_off(0, 0, (int32_t)(8 * (1 + idx)));
            if (pt.kind == Kind::Float) w(0x9E670000u);
            else if (!copy_word_x0(pt)) return false;
            if (!store_dest(ins.operands[1], pt)) return false;
            e().label(l_skip);
        }
        load_slot(0, arg_temp(1));
        jmp_label(l_done);
        e().label(l_null);
        mov_imm64(0, 0);
        e().label(l_done);
        return store_dest(ins.dest, vt_simple(Kind::Bool));
    }

    bool emit_make_closure(const IRInstr& ins) {
        size_t n1 = ins.extra.find('\n');
        size_t n2 = n1 == std::string::npos ? n1 : ins.extra.find('\n', n1 + 1);
        if (n1 == std::string::npos)
            return unsup("closure with malformed MakeClosure metadata");
        std::string lifted = ins.extra.substr(0, n1);
        std::string ft = ins.extra.substr(n1 + 1,
            n2 == std::string::npos ? std::string::npos : n2 - n1 - 1);
        std::string caps_str = n2 == std::string::npos ? "" : ins.extra.substr(n2 + 1);
        auto caps = xphage::fntype::parse_captures(caps_str);
        if (caps.size() != ins.operands.size())
            return unsup("closure capture count mismatch");
        if (!cg.fns.count(lifted))
            return unsup("closure body '" + lifted + "' not found");
        for (size_t i = 0; i < caps.size(); i++) {
            VType ct = type_from_name(caps[i].second);
            if (!scalar_kind(ct.kind))
                return unsup("closure capturing a value of type '" + caps[i].second +
                             "' (native closures capture scalar/str/closure/aggregate values only)");
            if (!load_operand(ins.operands[i], ct)) return false;
            if (ct.kind == Kind::Float) stage_d0((int)i);
            else {
                bool mv = ct.kind == Kind::Agg &&
                          move_eligible(ins.operands[i]);
                if (ct.kind == Kind::Agg && !mv &&
                    !clone_agg_x0(ct.name))
                    return false;
                stage_x0((int)i);
                if (mv) consume_move_body(ins.operands[i]);
            }
        }
        for (size_t i = 0; i < caps.size(); i++) {
            VType ct = type_from_name(caps[i].second);
            if (!owned_kind(ct.kind)) continue;
            load_slot(0, arg_temp((int)i));
            copy_in_x0(ct.kind);
            store_slot(arg_temp((int)i), 0);
        }
        mov_imm64(0, (uint64_t)(8 * caps.size()));
        call_sym("xprt_env_alloc");                    // x0 = env
        stage_x0(29);
        for (size_t i = 0; i < caps.size(); i++) {
            load_slot(1, arg_temp((int)i));
            load_slot(0, arg_temp(29));
            store_ptr_off(0, (int32_t)(8 * i), 1);
        }
        mov_imm64(0, 16);
        call_sym("xprt_env_alloc");                    // x0 = box
        stage_x0(30);
        lea_sym(1, mangle(lifted));                    // x1 = fn ptr
        load_slot(0, arg_temp(30));
        store_ptr_off(0, 0, 1);                        // box[0] = fn
        load_slot(1, arg_temp(29));                    // x1 = env
        load_slot(0, arg_temp(30));
        store_ptr_off(0, 8, 1);                        // box[1] = env
        load_slot(0, arg_temp(30));
        return store_dest(ins.dest, vt_closure(ft));
    }
    bool emit_call_closure(const IRInstr& ins) {
        if (ins.operands.empty()) return unsup("closure call with no callee");
        std::vector<std::string> ps; std::string r;
        if (!xphage::fntype::split_fn_type(ins.extra, ps, r))
            return unsup("call through a value of non-function type '" + ins.extra + "'");
        if (ins.operands.size() - 1 != ps.size())
            return unsup("closure call arity mismatch");
        std::vector<VType> arg_types;
        arg_types.push_back(vt_simple(Kind::Ptr)); // env
        std::vector<char> ps_ref;
        for (auto& pt : ps) {
            ps_ref.push_back(pt.compare(0, 4, "ref ") == 0 ? 1
                             : pt.compare(0, 8, "mut_ref ") == 0 ? 2 : 0);
            VType vt = type_from_name(pt);
            if (!scalar_kind(vt.kind))
                return unsup("closure parameter of type '" + pt +
                             "' (native closures take scalar/str/closure/aggregate parameters only)");
            arg_types.push_back(ps_ref.back() ? vt_int(64) : vt);
        }
        VType rt = type_from_name(r.empty() ? "void" : r);
        if (rt.kind != Kind::Void && !scalar_kind(rt.kind))
            return unsup("closure returning '" + r +
                         "' (native closures return scalar/str/closure/aggregate values only)");
        if (!load_operand(ins.operands[0], vt_closure(ins.extra))) return false;
        stage_x0(29);                                     // box
        cmp_imm0(0);
        std::string l_ok = unique_label("clo_ok");
        jcc_label(1, l_ok);                               // ne ok
        panic_msg("called an empty closure (it was never assigned a value)");
        e().label(l_ok);
        load_slot(0, arg_temp(29));
        load_ptr_off(1, 0, 8);                            // x1 = env
        store_slot(arg_temp(0), 1);
        load_ptr_off(1, 0, 0);                            // x1 = fn ptr
        store_slot(arg_temp(30), 1);
        for (size_t i = 0; i < ps.size(); i++) {
            VType vt = type_from_name(ps[i]);
            if (ps_ref[i]) {
                if (!stage_ref_arg(ins.operands[i + 1], vt, (int)i + 1))
                    return false;
                continue;
            }
            if (!load_operand(ins.operands[i + 1], vt)) return false;
            if (vt.kind == Kind::Float) stage_d0((int)i + 1);
            else stage_x0((int)i + 1);
        }
        if (!call_staged("", arg_types, 30)) return false;
        if (!ins.dest.empty()) {
            if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
            if (rt.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
            if (rt.kind == Kind::Void) mov_imm64(0, 0);
            return store_dest(ins.dest, rt.known() ? rt : vt_int(64), false, owned_kind(rt.kind));
        }
        return true;
    }

    bool emit_ret(const IRInstr& ins) {
        VType ret = sig.ret;
        if (ins.operands.empty() || ins.operands[0] == "void") {
            // Bare `return` default (see the x86_64 emitter):
            // zeroed aggregate block / empty str, never null.
            if (ret.kind == Kind::Agg) {
                mov_imm64(0, (uint64_t)(agg_block_words(cg.mod, ret.name) * 8));
                call_sym("xprt_env_alloc");
                stage_x0(31);
                release_all_owned_slots();
                release_lit_temps();
                load_slot(0, arg_temp(31));
            } else if (ret.kind == Kind::Str) {
                std::string empty = e().intern_rodata("", true);
                lea_sym(0, empty);
                call_sym("xprt_str_new");
                stage_x0(31);
                release_all_owned_slots();
                release_lit_temps();
                load_slot(0, arg_temp(31));
            } else {
                release_all_owned_slots();
                release_lit_temps();
                mov_imm64(0, 0);
                if (ret.kind == Kind::Float) {
                    stage_x0(31);
                    load_slot_d(0, arg_temp(31));
                }
            }
            epilogue();
            return true;
        }
        VType want = ret.known() && ret.kind != Kind::Void
            ? ret : operand_type(ins.operands[0]);
        if (fn.name == "main") want = vt_int(32);
        if (!load_operand(ins.operands[0], want)) return false;
        if (want.kind == Kind::Float) {
            stage_d0(31);
            release_all_owned_slots();
            load_slot_d(0, arg_temp(31));
        } else {
            if (owned_kind(want.kind)) copy_in_x0(want.kind);
            bool mv = want.kind == Kind::Agg &&
                      move_eligible(ins.operands[0]);
            if (want.kind == Kind::Agg && !mv &&
                !clone_agg_x0(want.name))
                return false;
            stage_x0(31);
            if (mv) consume_move_body(ins.operands[0]);
            release_all_owned_slots();
            release_lit_temps();
            load_slot(0, arg_temp(31));
        }
        epilogue();
        return true;
    }
    bool emit_beam(const IRInstr& ins) {
        if (ins.operands.size() != 1) return unsup("beam with bad operands");
        VType t = operand_type(ins.operands[0]);
        if (t.kind == Kind::Unsupported) return unsup("beam of " + t.name);
        if (!t.known())
            return unsup("beam of value '" + ins.operands[0] +
                         "' whose type cannot be inferred");
        std::string sym; VType argt = t;
        switch (t.kind) {
            case Kind::Str: sym = "xprt_beam_str"; break;
            case Kind::Float: sym = "xprt_beam_float"; break;
            case Kind::Bool: sym = "xprt_beam_bool"; argt = vt_int(32); break;
            case Kind::Char: sym = "xprt_beam_char"; argt = vt_int(32); break;
            case Kind::Int:
                sym = (t.uns && t.width == 64) ? "xprt_beam_uint" : "xprt_beam_int";
                argt = vt_int(64);
                break;
            default: return unsup("beam of " + type_desc(t));
        }
        return emit_call(sym, {{ins.operands[0], argt}});
    }
    // dst += src in place (identical to x86_64).
    bool emit_str_append_store(const std::string& src,
                               const std::string& dst) {
        Literal lit = parse_literal(src);
        if (lit.is_literal && lit.type.kind == Kind::Str &&
            lit.s.find('\0') == std::string::npos) {
            if (!load_operand(dst, vt_simple(Kind::Str))) return false;
            stage_x0(0);
            std::string sym = e().intern_rodata(lit.s, true);
            lea_sym(0, sym);
            stage_x0(1);
            mov_imm64(0, (uint64_t)lit.s.size());
            stage_x0(2);
            if (!call_staged("xprt_str_append_cstr",
                             {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
            return store_dest(dst, vt_simple(Kind::Str), true);
        }
        if (!load_operand(src, vt_simple(Kind::Str))) return false;
        stage_x0(1);
        if (!load_operand(dst, vt_simple(Kind::Str))) return false;
        stage_x0(0);
        if (!call_staged("xprt_str_append_assign",
                         {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
            return false;
        return store_dest(dst, vt_simple(Kind::Str), true);
    }
    bool emit_store(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("store with bad operands");
        const std::string& src = ins.operands[0];
        const std::string& dst = ins.operands[1];
        VType dt = operand_type(dst);
        if (dt.kind == Kind::Unsupported) return unsup("store to " + dt.name);
        std::string op = ins.extra;
        if (op == "str_append") {
            // Append in place on the slot's own buffer (x86_64).
            return emit_str_append_store(src, dst);
        }
        bool compound = op == "+=" || op == "-=" || op == "*=" || op == "/=" ||
                        op == "%=" || op == "&=" || op == "|=" || op == "^=" ||
                        op == "<<=" || op == ">>=";
        if (!compound) {
            if (!dt.known()) dt = operand_type(src);
            if (!dt.known()) return unsup("store to '" + dst + "' of unknown type");
            // `self = value`: assign into the caller's block in
            // place (see the x86_64 emit_store).
            if (dst == "%self" && dt.kind == Kind::Agg) {
                if (!load_operand(src, dt)) return false;
                stage_x0(0);
                if (!load_operand(dst, dt)) return false;
                stage_x0(1);
                load_slot(0, arg_temp(1));           // x0 = dst block
                load_slot(1, arg_temp(0));           // x1 = src
                std::string rsym = e().intern_rodata(
                    agg_descriptor(cg.mod, dt.name), true);
                lea_sym(2, rsym);                    // x2 = desc
                call_sym("xprt_agg_assign");
                return true;
            }
            if (!load_operand(src, dt)) return false;
            bool mv = dt.kind == Kind::Agg && move_eligible(src);
            bool heap_copy = !mv &&
                (slot_outside_capsule(reg_name(dst)) ||
                 (!capsule_slots_.empty() &&
                  field_refs.count(reg_name(dst))));
            if (heap_copy) heap_push_x0();
            if (dt.kind == Kind::Agg && !mv && !clone_agg_x0(dt.name))
                return false;
            if (!store_dest(dst, dt)) return false;
            if (heap_copy) heap_pop_x0();
            if (mv) consume_move_body(src);
            return true;
        }
        VType ct = !ins.ty.empty() ? type_from_name(ins.ty) : dt;
        if (!ct.known()) ct = operand_type(src);
        if (ct.kind == Kind::Str && op == "+=")
            return emit_str_append_store(src, dst);
        IRInstr fake;
        fake.dest = dst;
        fake.operands = {dst, src};
        fake.ty = ins.ty;
        if (op == "+=") { fake.op = IROpcode::Add; fake.extra = "+"; }
        else if (op == "-=") { fake.op = IROpcode::Sub; fake.extra = "-"; }
        else if (op == "*=") { fake.op = IROpcode::Mul; fake.extra = "*"; }
        else if (op == "/=") { fake.op = IROpcode::Div; fake.extra = "/"; }
        else if (op == "%=") { fake.op = IROpcode::Mod; fake.extra = "%"; }
        else { fake.op = IROpcode::Add; fake.extra = op.substr(0, op.size() - 1); }
        return emit_arith(fake);
    }
    bool emit_arith(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("arithmetic with bad operands");
        std::string op = ins.extra;
        bool bitwise = op == "&" || op == "|" || op == "^" || op == "<<" || op == ">>";
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        VType rt = operand_type(ins.dest);
        if (!ins.ty.empty()) rt = type_from_name(ins.ty);
        if (ins.op == IROpcode::Add && op == "+" &&
            (a.kind == Kind::Str || b.kind == Kind::Str || rt.kind == Kind::Str)) {
            if (!load_operand(ins.operands[0], vt_simple(Kind::Str))) return false;
            stage_x0(0);
            if (!load_operand(ins.operands[1], vt_simple(Kind::Str))) return false;
            stage_x0(1);
            if (!call_staged("xprt_str_concat",
                             {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
                return false;
            return store_dest(ins.dest, vt_simple(Kind::Str), false, true);
        }
        bool is_float = !bitwise &&
            (a.kind == Kind::Float || b.kind == Kind::Float || rt.kind == Kind::Float);
        if (is_float) {
            VType ft = rt.kind == Kind::Float ? rt : vt_float(a.f32 || b.f32);
            if (ins.op == IROpcode::Mod) {
                if (!load_operand(ins.operands[0], ft)) return false;
                stage_d0(0);
                if (!load_operand(ins.operands[1], ft)) return false;
                stage_d0(1);
                if (!call_staged("fmod", {vt_float(), vt_float()})) return false;
                if (ft.f32) { w(0x1E624000u); w(0x1E22C000u); }
                return store_dest(ins.dest, ft);
            }
            if (!load_operand(ins.operands[0], ft)) return false;
            stage_d0(0);
            if (!load_operand(ins.operands[1], ft)) return false;
            w(0x1E604001u);              // fmov d1, d0 (rhs)
            load_slot_d(0, arg_temp(0)); // d0 = lhs
            uint32_t base = ins.op == IROpcode::Add ? 0x1E602800u
                          : ins.op == IROpcode::Sub ? 0x1E603800u
                          : ins.op == IROpcode::Mul ? 0x1E600800u
                                                    : 0x1E601800u;
            w(base | (1 << 16) | (0 << 5) | 0); // fop d0, d0, d1
            if (ft.f32) { w(0x1E624000u); w(0x1E22C000u); }
            return store_dest(ins.dest, ft);
        }
        VType it = rt.kind == Kind::Int ? rt
                 : a.kind == Kind::Int ? a
                 : b.kind == Kind::Int ? b : vt_int(64);
        if (rt.kind == Kind::Char) it = vt_int(64);
        {
            // Immediate rhs + magic div/mod (identical to x86_64).
            Literal rb = parse_literal(ins.operands[1]);
            bool imm = rb.is_literal && rb.type.kind == Kind::Int;
            VType store_t0 = rt.known() ? rt : it;
            if (imm && (ins.op == IROpcode::Div || ins.op == IROpcode::Mod) &&
                it.width == 64 && !it.uns && rb.i != 0 && rb.i != 1 &&
                rb.i != -1) {
                if (!load_operand(ins.operands[0], it)) return false;
                mov_r(3, 0);                       // x3 = n
                DivMagic mg = div_magic_for(rb.i);
                mov_imm64(1, (uint64_t)mg.m);      // x1 = M
                w(0x9B407C00u | (1 << 16) | (0 << 5) | 0); // smulh x0,x0,x1
                if (rb.i > 0 && mg.m < 0) alu_r(0x8B000000u, 0, 0, 3);
                if (rb.i < 0 && mg.m > 0) alu_r(0xCB000000u, 0, 0, 3);
                if (mg.s > 0)
                    w(0x93400000u | (mg.s << 16) | (63 << 10) | 0);
                // asr x0, x0, #s (SBFM)
                w(0xD3400000u | (63 << 16) | (63 << 10) | (0 << 5) | 1);
                // lsr x1, x0, #63 (UBFM) — sign correction
                alu_r(0x8B000000u, 0, 0, 1);       // q
                if (ins.op == IROpcode::Mod) {
                    mov_r(1, 0);                   // x1 = q
                    mov_imm64(2, (uint64_t)rb.i);  // x2 = d
                    alu_r(0x9B007C00u, 1, 1, 2);   // x1 = q*d
                    alu_r(0xCB000000u, 0, 3, 1);   // r = n - q*d
                }
                return store_dest(ins.dest, store_t0);
            }
            if (imm && (ins.op == IROpcode::Add || ins.op == IROpcode::Sub ||
                        ins.op == IROpcode::Mul || bitwise)) {
                if (!load_operand(ins.operands[0], it)) return false;
                if (bitwise && (op == "<<" || op == ">>")) {
                    int cnt = (int)(rb.i & (it.width < 64
                                                ? it.width - 1 : 63));
                    if (op == "<<")
                        w(0xD3400000u | (((-cnt) & 63) << 16) |
                          ((63 - cnt) << 10) | 0); // lsl (UBFM)
                    else if (it.uns)
                        w(0xD3400000u | (cnt << 16) | (63 << 10) | 0);
                    else
                        w(0x93400000u | (cnt << 16) | (63 << 10) | 0);
                } else if (ins.op == IROpcode::Add && !bitwise) {
                    if (rb.i >= INT32_MIN && rb.i <= INT32_MAX)
                        add_imm(0, 0, (int32_t)rb.i);
                    else {
                        mov_imm64(1, (uint64_t)rb.i);
                        alu_r(0x8B000000u, 0, 0, 1);
                    }
                } else if (ins.op == IROpcode::Sub) {
                    if (rb.i >= INT32_MIN + 1 && rb.i <= INT32_MAX)
                        add_imm(0, 0, -(int32_t)rb.i);
                    else {
                        mov_imm64(1, (uint64_t)rb.i);
                        alu_r(0xCB000000u, 0, 0, 1);
                    }
                } else {
                    mov_imm64(1, (uint64_t)rb.i);
                    if (bitwise) {
                        if (op == "&") alu_r(0x8A000000u, 0, 0, 1);
                        else if (op == "|") alu_r(0xAA000000u, 0, 0, 1);
                        else alu_r(0xCA000000u, 0, 0, 1);
                    } else alu_r(0x9B007C00u, 0, 0, 1); // mul
                }
                if (store_t0.kind == Kind::Int)
                    extend_x0(store_t0.width, store_t0.uns);
                return store_dest(ins.dest, store_t0);
            }
        }
        if (!load_operand(ins.operands[0], it)) return false;
        stage_x0(0);
        if (!load_operand(ins.operands[1], it)) return false;
        mov_r(1, 0);                 // x1 = rhs
        load_slot(0, arg_temp(0));   // x0 = lhs
        if (bitwise) {
            if (op == "&") alu_r(0x8A000000u, 0, 0, 1);
            else if (op == "|") alu_r(0xAA000000u, 0, 0, 1);
            else if (op == "^") alu_r(0xCA000000u, 0, 0, 1);
            else {
                if (it.width < 64) {
                    mov_imm64(9, (uint64_t)(it.width - 1));
                    alu_r(0x8A000000u, 1, 1, 9); // and x1, x1, x9
                }
                uint32_t base = op == "<<" ? 0x9AC02000u
                              : it.uns ? 0x9AC02400u : 0x9AC02800u;
                alu_r(base, 0, 0, 1);
            }
        } else if (ins.op == IROpcode::Add) alu_r(0x8B000000u, 0, 0, 1);
        else if (ins.op == IROpcode::Sub) alu_r(0xCB000000u, 0, 0, 1);
        else if (ins.op == IROpcode::Mul) alu_r(0x9B007C00u, 0, 0, 1);
        else if (ins.op == IROpcode::Div || ins.op == IROpcode::Mod) {
            std::string l_ok = unique_label("div_ok");
            std::string l_panic = unique_label("div_zero");
            std::string l_overflow = unique_label("div_overflow");
            cmp_imm0(1);
            jcc_label(0, l_panic); // eq
            if (!it.uns) {
                std::string l_notmin = unique_label("div_notmin");
                mov_imm64(9, ~0ULL);
                cmp_r(1, 9);
                jcc_label(1, l_notmin); // ne
                uint64_t minv = it.width == 64 ? 0x8000000000000000ULL
                              : (uint64_t)(-(1LL << (it.width - 1)));
                mov_imm64(9, minv);
                cmp_r(0, 9);
                jcc_label(0, l_overflow); // eq
                e().label(l_notmin);
            }
            jmp_label(l_ok);
            e().label(l_panic);
            panic_msg("division by zero");
            e().label(l_overflow);
            panic_msg("division overflow");
            e().label(l_ok);
            if (ins.op == IROpcode::Div) {
                alu_r(it.uns ? 0x9AC00800u : 0x9AC00C00u, 0, 0, 1);
            } else {
                alu_r(it.uns ? 0x9AC00800u : 0x9AC00C00u, 9, 0, 1);
                w(0x9B008000u | (9 << 16) | (1 << 5) | 0); // msub x0, x1, x9, x0
            }
        }
        if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
        VType dt = rt.known() ? rt : it;
        return store_dest(ins.dest, dt);
    }
    bool emit_compare(const IRInstr& ins) {
        if (ins.operands.size() != 2) return unsup("comparison with bad operands");
        VType a = operand_type(ins.operands[0]);
        VType b = operand_type(ins.operands[1]);
        if (a.kind == Kind::Agg || b.kind == Kind::Agg) {
            VType at = a.kind == Kind::Agg ? a : b;
            if (!load_operand(ins.operands[0], at)) return false;
            stage_x0(0);
            if (!load_operand(ins.operands[1], at)) return false;
            stage_x0(1);
            load_slot(0, arg_temp(0));
            load_slot(1, arg_temp(1));
            std::string rsym = e().intern_rodata(
                agg_descriptor(cg.mod, at.name), true);
            lea_sym(2, rsym);                    // x2 = desc
            bool eq_op = ins.op == IROpcode::Eq || ins.op == IROpcode::Ne;
            call_sym(eq_op ? "xprt_agg_eq" : "xprt_agg_cmp");
            extend_x0(32, false);
            if (eq_op) {
                if (ins.op == IROpcode::Ne) {
                    mov_imm64(1, 1);
                    alu_r(0xCA000000u, 0, 0, 1);     // eor x0, x0, x1
                }
            } else {
                cmp_imm0(0);
                int cond = ins.op == IROpcode::Lt ? 11 : ins.op == IROpcode::Le ? 13
                         : ins.op == IROpcode::Gt ? 12 : 10;
                cset(0, cond);
            }
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        if (a.kind == Kind::Str || b.kind == Kind::Str) {
            auto norm = [](const std::string& o) {
                if (!o.empty() && o[0] != '%' && !parse_literal(o).is_literal)
                    return std::string("std::string(\"") + o + "\")";
                return o;
            };
            if (!load_operand(norm(ins.operands[0]), vt_simple(Kind::Str)))
                return false;
            stage_x0(0);
            if (!load_operand(norm(ins.operands[1]), vt_simple(Kind::Str)))
                return false;
            stage_x0(1);
            if (!call_staged("xprt_str_cmp",
                             {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
                return false;
            extend_x0(32, false);
            cmp_imm0(0);
            int cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                     : ins.op == IROpcode::Lt ? 11 : ins.op == IROpcode::Le ? 13
                     : ins.op == IROpcode::Gt ? 12 : 10;
            cset(0, cond);
            return store_dest(ins.dest, vt_simple(Kind::Bool));
        }
        bool is_float = a.kind == Kind::Float || b.kind == Kind::Float;
        int cond;
        if (is_float) {
            VType ft = vt_float(a.f32 || b.f32);
            if (!load_operand(ins.operands[0], ft)) return false;
            stage_d0(0);
            if (!load_operand(ins.operands[1], ft)) return false;
            w(0x1E604001u);              // fmov d1, d0
            load_slot_d(0, arg_temp(0));
            w(0x1E602000u | (1 << 16));  // fcmp d0, d1
            cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                 : ins.op == IROpcode::Lt ? 4 : ins.op == IROpcode::Le ? 9
                 : ins.op == IROpcode::Gt ? 12 : 10;
        } else {
            VType it = a.kind == Kind::Int ? a : b.kind == Kind::Int ? b : vt_int(64);
            if (!load_operand(ins.operands[0], it)) return false;
            stage_x0(0);
            if (!load_operand(ins.operands[1], it)) return false;
            mov_r(1, 0);
            load_slot(0, arg_temp(0));
            cmp_r(0, 1);
            bool uns = it.uns;
            cond = ins.op == IROpcode::Eq ? 0 : ins.op == IROpcode::Ne ? 1
                 : ins.op == IROpcode::Lt ? (uns ? 3 : 11)
                 : ins.op == IROpcode::Le ? (uns ? 9 : 13)
                 : ins.op == IROpcode::Gt ? (uns ? 8 : 12)
                                          : (uns ? 2 : 10);
        }
        cset(0, cond);
        return store_dest(ins.dest, vt_simple(Kind::Bool));
    }

    bool emit_coll(const IRInstr& ins) {
        std::string method = ins.extra.substr(ins.extra.find(':') + 1);
        if (ins.operands.empty()) return unsup("collection method with no receiver");
        VType rt = operand_type(ins.operands[0]);
        if (rt.kind != Kind::Agg)
            return unsup("collection method '" + method + "' on " + type_desc(rt));
        AggLayout L = agg_layout(cg.mod, rt.name);
        if (L.kind != "Vec" && L.kind != "Map" && L.kind != "Set")
            return unsup("collection method '" + method + "' on '" + rt.name + "'");
        std::vector<VType> arg_types;
        auto elem_t = [&] { return L.args.empty() ? vt_int(64)
                                                  : type_from_name(L.args[0]); };
        auto val_t = [&] { return L.args.size() < 2 ? vt_int(64)
                                                    : type_from_name(L.args[1]); };
        bool copy_arg2 = false;
        if (method == "push" || method == "add") {
            arg_types = {elem_t()}; copy_arg2 = true;
        } else if (method == "get" || method == "at" ||
                   method == "get_unchecked" || method == "at_unchecked" ||
                   method == "remove_at") {
            arg_types = {L.kind == "Map" ? elem_t() : vt_int(64)};
        } else if (method == "set") {
            arg_types = L.kind == "Map" ? std::vector<VType>{elem_t(), val_t()}
                                        : std::vector<VType>{vt_int(64), elem_t()};
            copy_arg2 = true;
        } else if (method == "get_or") {
            arg_types = {elem_t(), val_t()}; copy_arg2 = true;
        } else if (method == "has" || method == "remove") {
            arg_types = {elem_t()};
        } else if (method == "reserve") {
            arg_types = {vt_int(64)};
        }
        if (ins.operands.size() - 1 != arg_types.size() &&
            !(method == "len" || method == "size" || method == "pop" ||
              method == "clear" || method == "is_empty" ||
              method == "first" || method == "last" ||
              method == "keys" || method == "values" || method == "to_vec"))
            return unsup("collection method '" + method + "' with " +
                         std::to_string(ins.operands.size() - 1) + " arguments");
        if (!load_operand(ins.operands[0], rt)) return false;
        cmp_imm0(0);
        std::string l_ok = unique_label("coll_ok");
        std::string l_ready = unique_label("coll_ready");
        jcc_label(1, l_ok); // ne
        if (!clone_agg_x0(rt.name)) return false;   // empty shape
        stage_x0(20);
        if (is_reg(ins.operands[0])) {
            load_slot(0, arg_temp(20));
            if (!store_dest(ins.operands[0], rt)) return false;
        }
        jmp_label(l_ready);
        e().label(l_ok);
        stage_x0(20);
        e().label(l_ready);
        for (size_t i = 0; i < arg_types.size(); i++) {
            VType at = arg_types[i];
            if (!load_operand(ins.operands[i + 1], at)) return false;
            if (at.kind == Kind::Float) stage_d0(21 + (int)i);
            else {
                bool is_value = copy_arg2 &&
                    ((method == "push" || method == "add") ||
                     (method == "set" && (i == 1 || L.kind == "Map")) ||
                     (method == "get_or" && i == 1));
                bool mv = is_value && at.kind == Kind::Agg &&
                          move_eligible(ins.operands[i + 1]);
                bool heap_copy = is_value && !mv &&
                    slot_outside_capsule(
                        reg_name(ins.operands[0]));
                if (heap_copy) heap_push_x0();
                if (is_value && !mv && !copy_word_x0(at)) return false;
                if (heap_copy) heap_pop_x0();
                stage_x0(21 + (int)i);
                if (mv) consume_move_body(ins.operands[i + 1]);
            }
        }
        if (L.kind == "Vec" &&
            (method == "push" || method == "get" || method == "at" ||
             method == "get_unchecked" || method == "at_unchecked" ||
             method == "len" || method == "size" || method == "is_empty")) {
            // Inline Vec hot paths (identical to x86_64).
            VType dest_t2 = call_ret_type(ins);
            if (method == "len" || method == "size" ||
                method == "is_empty") {
                load_slot(0, arg_temp(20));
                load_ptr_off(0, 0, 8);           // len
                if (method == "is_empty") { cmp_imm0(0); cset(0, 0); }
            } else if (method == "get" || method == "at" ||
                       method == "get_unchecked" ||
                       method == "at_unchecked") {
                bool unchecked = method == "get_unchecked" ||
                                 method == "at_unchecked";
                std::string l_panic = unique_label("vec_get_oob");
                std::string l_done = unique_label("vec_get_done");
                load_slot(1, arg_temp(20));      // x1 = vec
                load_slot(2, arg_temp(21));      // x2 = idx
                if (!unchecked) {
                    load_ptr_off(0, 1, 8);       // x0 = len
                    cmp_r(2, 0);
                    jcc_label(2, l_panic);       // hs (catches < 0)
                }
                load_ptr_off(0, 1, 0);           // data
                load_indexed(0, 0, 2);           // data[idx]
                if (!unchecked) {
                    jmp_label(l_done);
                    e().label(l_panic);
                    panic_msg("Vec.get: index out of range");
                    e().label(l_done);
                }
            } else { // push
                std::string l_slow = unique_label("vec_push_slow");
                std::string l_done = unique_label("vec_push_done");
                load_slot(1, arg_temp(20));      // x1 = vec
                load_ptr_off(0, 1, 8);           // x0 = len
                load_ptr_off(2, 1, 16);          // x2 = cap
                cmp_r(0, 2);
                jcc_label(2, l_slow);            // hs: grow
                load_ptr_off(3, 1, 0);           // x3 = data
                load_slot(4, arg_temp(21));      // x4 = value
                store_indexed(3, 0, 4);          // data[len] = value
                add_imm(0, 0, 1);
                store_ptr_off(1, 8, 0);
                jmp_label(l_done);
                e().label(l_slow);
                load_slot(0, arg_temp(20)); stage_x0(0);
                load_slot(0, arg_temp(21)); stage_x0(1);
                if (!call_staged("xprt_vec_push",
                                 {vt_int(64), vt_int(64)}))
                    return false;
                e().label(l_done);
                mov_imm64(0, 0);
            }
            if (!ins.dest.empty()) {
                VType st = dest_t2.known() ? dest_t2 : vt_int(64);
                if (st.kind == Kind::Float) w(0x9E670000u);
                return store_dest(ins.dest, st);
            }
            return true;
        }
        load_slot(0, arg_temp(20)); stage_x0(0);
        for (size_t i = 0; i < arg_types.size(); i++) {
            load_slot(0, arg_temp(21 + (int)i));
            stage_x0(1 + (int)i);
        }
        std::vector<VType> call_types(arg_types.size() + 1, vt_int(64));
        VType dest_t = call_ret_type(ins);
        std::string sym;
        bool void_result = false;
        bool returns_arg = false;
        if (L.kind == "Vec") {
            if (method == "push") { sym = "xprt_vec_push"; void_result = true; }
            else if (method == "get" || method == "at") sym = "xprt_vec_get";
            else if (method == "set") { sym = "xprt_vec_set"; returns_arg = true; }
            else if (method == "len" || method == "size") sym = "xprt_vec_len";
            else if (method == "pop") sym = "xprt_vec_pop";
            else if (method == "clear") { sym = "xprt_vec_clear"; void_result = true; }
            else if (method == "reserve") { sym = "xprt_vec_reserve"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_vec_len";
            else if (method == "remove_at") sym = "xprt_vec_remove_at";
            else if (method == "first" || method == "last") {
                if (!call_staged("xprt_vec_len", {vt_int(64)})) return false;
                if (method == "last") add_imm(0, 0, -1);
                else mov_imm64(0, 0);
                stage_x0(1);
                sym = "xprt_vec_get";
                call_types = {vt_int(64), vt_int(64)};
            }
        } else if (L.kind == "Map") {
            if (method == "set") { sym = "xprt_hmap_set"; returns_arg = true; }
            else if (method == "get") sym = "xprt_hmap_get";
            else if (method == "get_or") sym = "xprt_hmap_get_or";
            else if (method == "has") sym = "xprt_hmap_has";
            else if (method == "remove") sym = "xprt_hmap_remove";
            else if (method == "len" || method == "size") sym = "xprt_hmap_len";
            else if (method == "clear") { sym = "xprt_hmap_clear"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_hmap_len";
            else if (method == "keys") sym = "xprt_hmap_keys";
            else if (method == "values") sym = "xprt_hmap_values";
        } else {
            if (method == "add") sym = "xprt_hset_add";
            else if (method == "has") sym = "xprt_hset_has";
            else if (method == "remove") sym = "xprt_hset_remove";
            else if (method == "len" || method == "size") sym = "xprt_hset_len";
            else if (method == "clear") { sym = "xprt_hset_clear"; void_result = true; }
            else if (method == "is_empty") sym = "xprt_hset_len";
            else if (method == "to_vec") sym = "xprt_hset_to_vec";
        }
        if (sym.empty())
            return unsup("collection method '" + method + "' on '" + rt.name + "'");
        // Displaced-element freeing (identical to x86_64).
        {
            std::vector<std::string> descs;
            auto elem_desc = [&] {
                return agg_descriptor(cg.mod,
                                      L.args.empty() ? "int" : L.args[0]);
            };
            auto val_desc = [&] {
                return agg_descriptor(cg.mod,
                                      L.args.size() < 2 ? "int" : L.args[1]);
            };
            if (sym == "xprt_vec_set") { sym = "xprt_vec_set_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_vec_clear") { sym = "xprt_vec_clear_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hmap_set") { sym = "xprt_hmap_set_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hmap_remove") { sym = "xprt_hmap_remove_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hmap_clear") { sym = "xprt_hmap_clear_free"; descs = {elem_desc(), val_desc()}; }
            else if (sym == "xprt_hset_add") { sym = "xprt_hset_add_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hset_remove") { sym = "xprt_hset_remove_free"; descs = {elem_desc()}; }
            else if (sym == "xprt_hset_clear") { sym = "xprt_hset_clear_free"; descs = {elem_desc()}; }
            for (auto& d : descs) {
                std::string rsym = e().intern_rodata(d, true);
                lea_sym(0, rsym);
                stage_x0((int)call_types.size());
                call_types.push_back(vt_int(64));
            }
        }
        if (!call_staged(sym, call_types)) return false;
        if (method == "is_empty") {
            cmp_imm0(0); cset(0, 0); // eq
        }
        if (dest_t.kind == Kind::Bool && method != "is_empty") {
            extend_x0(32, false);
            cmp_imm0(0); cset(0, 1); // ne
        }
        if (returns_arg) load_slot(0, arg_temp(2));
        if (void_result) mov_imm64(0, 0);
        if (!ins.dest.empty()) {
            VType st = dest_t.known() ? dest_t : vt_int(64);
            if (st.kind == Kind::Float) w(0x9E670000u); // fmov d0, x0
            return store_dest(ins.dest, st);
        }
        return true;
    }

    // v[i] += rhs / v[i] = v[i] + rhs (identical to x86_64).
    bool emit_str_append_at(const IRInstr& ins) {
        if (ins.operands.size() != 3)
            return unsup("string append-at with bad operands");
        VType rt = operand_type(ins.operands[0]);
        if (rt.kind != Kind::Agg)
            return unsup("string append-at on " + type_desc(rt));
        if (!load_operand(ins.operands[0], rt)) return false;
        cmp_imm0(0);
        std::string l_ok = unique_label("append_at_ok");
        std::string l_ready = unique_label("append_at_ready");
        jcc_label(1, l_ok); // ne
        if (!clone_agg_x0(rt.name)) return false;
        stage_x0(20);
        if (is_reg(ins.operands[0])) {
            load_slot(0, arg_temp(20));
            if (!store_dest(ins.operands[0], rt)) return false;
        }
        jmp_label(l_ready);
        e().label(l_ok);
        stage_x0(20);
        e().label(l_ready);
        if (!load_operand(ins.operands[1], vt_int(64))) return false;
        stage_x0(21);
        if (!load_operand(ins.operands[2], vt_simple(Kind::Str)))
            return false;
        stage_x0(22);
        std::string l_panic = unique_label("append_at_oob");
        std::string l_in = unique_label("append_at_in");
        load_slot(1, arg_temp(20));
        load_slot(2, arg_temp(21));
        load_ptr_off(0, 1, 8);
        cmp_r(2, 0);
        jcc_label(2, l_panic); // hs
        jmp_label(l_in);
        e().label(l_panic);
        panic_msg("Vec.set: index out of range");
        e().label(l_in);
        load_slot(1, arg_temp(20));
        load_slot(2, arg_temp(21));
        load_ptr_off(0, 1, 0);
        load_indexed(0, 0, 2);
        stage_x0(0);
        load_slot(0, arg_temp(22)); stage_x0(1);
        if (!call_staged("xprt_str_append_assign",
                         {vt_simple(Kind::Str), vt_simple(Kind::Str)}))
            return false;
        stage_x0(23);
        load_slot(1, arg_temp(20));
        load_slot(2, arg_temp(21));
        load_ptr_off(3, 1, 0);           // x3 = data
        load_slot(4, arg_temp(23));      // x4 = word
        store_indexed(3, 2, 4);
        load_slot(0, arg_temp(23));
        if (!ins.dest.empty())
            return store_dest(ins.dest, vt_simple(Kind::Str));
        return true;
    }
    // Extern call with a forge parameter and/or return
    // (struct-by-value FFI, AAPCS64): HFA in s/d registers,
    // <=16-byte composites in x registers (whole struct on the
    // stack when registers run out), >16 bytes by pointer to a
    // copy, >16-byte return through x8 (sret). Marshal through
    // C-layout buffers like the x86_64 path; buffer pointers in
    // arg temps 48.. (params), 60 (return buffer), 61 (block).
    bool emit_extern_struct_call(const IRInstr& ins, const FnSig& csig,
                                 const IRFunction& cfn,
                                 const std::string& sym) {
        auto is_hfa = [](const FfiLayout& L) {
            if (L.fields.empty() || L.fields.size() > 4) return false;
            for (auto& f : L.fields)
                if (!f.is_float || f.f32 != L.fields[0].f32) return false;
            return true;
        };
        std::vector<FfiLayout> layouts(csig.params.size());
        for (size_t i = 0; i < csig.params.size(); i++) {
            if (csig.params[i].kind != Kind::Agg) continue;
            layouts[i] = ffi_layout(cg.mod, csig.params[i].name);
            if (!layouts[i].ok)
                return unsup("extern pulse '" + ins.extra +
                             "' taking aggregate parameter of type '" +
                             csig.params[i].name + "' (no C ABI layout)");
        }
        bool ret_agg = csig.ret.kind == Kind::Agg;
        FfiLayout ret_layout;
        if (ret_agg) {
            ret_layout = ffi_layout(cg.mod, csig.ret.name);
            if (!ret_layout.ok)
                return unsup("extern pulse '" + ins.extra +
                             "' returning aggregate of type '" +
                             csig.ret.name + "' (no C ABI layout)");
        }
        auto alloc_buf = [&](int size, int temp) {
            mov_imm64(0, (uint64_t)((size + 7) / 8 * 8));
            call_sym("xprt_env_alloc");
            stage_x0(temp);
        };
        auto free_buf = [&](int temp) {
            load_slot(0, arg_temp(temp));
            call_sym("xprt_env_release");
        };
        for (size_t i = 0; i < csig.params.size(); i++) {
            if (csig.params[i].kind != Kind::Agg) continue;
            alloc_buf(layouts[i].size, 48 + (int)i);
            if (!load_operand(ins.operands[i], csig.params[i]))
                return false;
            stage_x0(0);
            std::string dsym = e().intern_rodata(layouts[i].desc, true);
            lea_sym(0, dsym);
            stage_x0(1);
            load_slot(0, arg_temp(48 + (int)i));
            stage_x0(2);
            if (!call_staged("xprt_ffi_pack",
                             {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
        }
        bool ret_sret = ret_agg && ret_layout.size > 16 &&
                        !is_hfa(ret_layout);
        if (ret_agg) alloc_buf(ret_layout.size, 60);
        std::vector<VType> arg_types;
        std::vector<bool> force_stack;
        int stage = 0, n_int = 0, n_float = 0;
        auto push_stage = [&](VType t, bool force) {
            arg_types.push_back(t);
            force_stack.push_back(force);
            stage++;
        };
        for (size_t i = 0; i < csig.params.size(); i++) {
            VType pt = csig.params[i];
            bool is_ref = i < csig.param_ref.size() && csig.param_ref[i];
            if (pt.kind == Kind::Agg && !is_ref) {
                const FfiLayout& L = layouts[i];
                if (is_hfa(L)) {
                    int cnt = (int)L.fields.size();
                    bool memory = n_float + cnt > 8;
                    if (!memory) n_float += cnt;
                    for (int k = 0; k < cnt; k++) {
                        if (stage > 30)
                            return unsup("extern call with too many "
                                         "expanded struct arguments");
                        load_slot(1, arg_temp(48 + (int)i));
                        int off = L.fields[k].off;
                        if (L.fields[k].f32) {
                            // ldr w0, [x1, #off]
                            w(0xB9400000u | ((uint32_t)(off / 4) << 10) |
                              (1 << 5) | 0);
                        } else {
                            load_ptr_off(0, 1, off);
                        }
                        stage_x0(stage);
                        push_stage(vt_float(L.fields[k].f32), memory);
                    }
                } else if (L.size > 16) {
                    load_slot(0, arg_temp(48 + (int)i));
                    stage_x0(stage);
                    push_stage(vt_int(64), false);
                    n_int++;
                } else {
                    int words = (L.size + 7) / 8;
                    bool memory = n_int + words > 8;
                    if (!memory) n_int += words;
                    for (int k = 0; k < words; k++) {
                        if (stage > 30)
                            return unsup("extern call with too many "
                                         "expanded struct arguments");
                        load_slot(1, arg_temp(48 + (int)i));
                        load_ptr_off(0, 1, k * 8);
                        stage_x0(stage);
                        push_stage(vt_int(64), memory);
                    }
                }
            } else if (is_ref) {
                if (pt.kind == Kind::Str || pt.kind == Kind::Agg ||
                    pt.kind == Kind::Closure)
                    return unsup("extern pulse '" + ins.extra +
                                 "' taking a ref/mut_ref parameter of "
                                 "type '" + cfn.params[i].type_name +
                                 "' (no C ABI)");
                if (!stage_ref_arg(ins.operands[i], pt, stage))
                    return false;
                push_stage(vt_int(64), false);
                n_int++;
            } else if (pt.kind == Kind::Str) {
                if (!load_operand(ins.operands[i], pt)) return false;
                call_sym("xprt_str_cstr");
                stage_x0(stage);
                push_stage(vt_int(64), false);
                n_int++;
            } else {
                if (!load_operand(ins.operands[i], pt)) return false;
                if (pt.kind == Kind::Float) {
                    if (pt.f32) w(0x1E624000u); // fcvt s0, d0
                    stage_d0(stage);
                    push_stage(pt, false);
                    n_float++;
                } else {
                    stage_x0(stage);
                    push_stage(pt, false);
                    n_int++;
                }
            }
            if (stage > 31)
                return unsup("extern call with too many expanded "
                             "struct arguments");
        }
        if (ret_sret) load_slot(8, arg_temp(60)); // x8 = sret
        if (!call_staged(sym, arg_types, -1, force_stack)) return false;
        auto free_params = [&]() {
            for (size_t i = 0; i < csig.params.size(); i++)
                if (csig.params[i].kind == Kind::Agg) free_buf(48 + (int)i);
        };
        if (ret_agg) {
            if (!ret_sret) {
                if (is_hfa(ret_layout)) {
                    for (size_t k = 0; k < ret_layout.fields.size(); k++) {
                        load_slot(1, arg_temp(60));
                        int off = ret_layout.fields[k].off;
                        if (ret_layout.fields[k].f32) {
                            // str sK, [x1, #off]
                            w(0xBD000000u | ((uint32_t)(off / 4) << 10) |
                              (1 << 5) | (uint32_t)k);
                        } else {
                            // str dK, [x1, #off]
                            w(0xFD000000u | ((uint32_t)(off / 8) << 10) |
                              (1 << 5) | (uint32_t)k);
                        }
                    }
                } else {
                    int words = (ret_layout.size + 7) / 8;
                    for (int k = 0; k < words; k++) {
                        stage_x0(62 + k); // x0, then x1 via mov below
                        if (k == 0) mov_r(0, 1);
                    }
                    for (int k = 0; k < words; k++) {
                        load_slot(1, arg_temp(60));
                        load_slot(0, arg_temp(62 + k));
                        store_ptr_off(1, k * 8, 0);
                    }
                }
            }
            mov_imm64(0, 0);
            std::string adesc = agg_descriptor(cg.mod, csig.ret.name);
            std::string asym = e().intern_rodata(adesc, true);
            lea_sym(1, asym);
            call_sym("xprt_agg_clone");
            stage_x0(61);
            load_slot(0, arg_temp(60));
            stage_x0(0);
            std::string dsym = e().intern_rodata(ret_layout.desc, true);
            lea_sym(0, dsym);
            stage_x0(1);
            load_slot(0, arg_temp(61));
            stage_x0(2);
            if (!call_staged("xprt_ffi_unpack",
                             {vt_int(64), vt_int(64), vt_int(64)}))
                return false;
            free_buf(60);
            free_params();
            if (ins.dest.empty()) {
                load_slot(0, arg_temp(61));
                // free the fresh block (agg descriptor)
                std::string fdesc = agg_descriptor(cg.mod, csig.ret.name);
                std::string fsym = e().intern_rodata(fdesc, true);
                lea_sym(1, fsym);
                call_sym("xprt_agg_free");
                return true;
            }
            load_slot(0, arg_temp(61));
            return store_dest(ins.dest, csig.ret, false, true);
        }
        VType rt = csig.ret;
        if (rt.kind == Kind::Str) call_sym("xprt_str_new");
        if (rt.kind == Kind::Float && rt.f32) w(0x1E22C000u); // fcvt d0, s0
        if (rt.kind == Kind::Float) stage_d0(62);
        else stage_x0(62);
        free_params();
        if (ins.dest.empty()) return true;
        if (rt.kind == Kind::Float) load_slot_d(0, arg_temp(62));
        else load_slot(0, arg_temp(62));
        if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
        if (rt.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
        if (rt.kind == Kind::Void) mov_imm64(0, 0);
        return store_dest(ins.dest, rt.known() ? rt : vt_int(64),
                          false, owned_kind(rt.kind));
    }
    bool emit_call_instr(const IRInstr& ins) {
        const std::string& callee = ins.extra;
        if (callee == "$str_append_at" || callee == "$str_append_at_ptr")
            return emit_str_append_at(ins);
        if (callee.rfind("$coll", 0) == 0) return emit_coll(ins);
        if (callee.rfind("$tuple", 0) == 0)
            return unsup("tuple operation '" + callee + "'");
        if (callee == "$cast") {
            if (ins.operands.size() != 1) return unsup("cast with bad operands");
            VType target = type_from_name(ins.ty);
            if (!target.known() || target.kind == Kind::Unsupported)
                return unsup("cast to '" + ins.ty + "'");
            VType from = !ins.from_ty.empty() ? type_from_name(ins.from_ty)
                                              : operand_type(ins.operands[0]);
            if (!load_operand(ins.operands[0], from)) return false;
            if (!convert(from, target)) return false;
            return store_dest(ins.dest, target);
        }
        if (callee == "xp_to_string") {
            if (ins.operands.size() != 1) return unsup("f-string conversion with bad operands");
            VType t = operand_type(ins.operands[0]);
            if (!t.known()) return unsup("f-string interpolation of value '" +
                                         ins.operands[0] + "' whose type cannot be inferred");
            if (t.kind == Kind::Str) {
                if (!load_operand(ins.operands[0], t)) return false;
                return store_dest(ins.dest, t);
            }
            std::string sym; VType argt = t;
            switch (t.kind) {
                case Kind::Float: sym = "xprt_str_from_float"; break;
                case Kind::Bool: sym = "xprt_str_from_bool"; argt = vt_int(32); break;
                case Kind::Char: sym = "xprt_str_from_char"; argt = vt_int(32); break;
                case Kind::Int:
                    sym = (t.uns && t.width == 64) ? "xprt_str_from_uint"
                                                   : "xprt_str_from_int";
                    argt = vt_int(64); break;
                default: return unsup("f-string interpolation of " + type_desc(t));
            }
            if (!emit_call(sym, {{ins.operands[0], argt}})) return false;
            return store_dest(ins.dest, vt_simple(Kind::Str), false, true);
        }
        if (callee.rfind("xp_str_", 0) == 0) {
            std::string sym = "xprt_" + callee.substr(3);
            std::vector<std::pair<std::string, VType>> args;
            args.push_back({ins.operands[0], vt_simple(Kind::Str)});
            for (size_t i = 1; i < ins.operands.size(); i++)
                args.push_back({ins.operands[i], vt_int(64)});
            if (!emit_call(sym, args)) return false;
            VType rt = call_ret_type(ins);
            if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
            return store_dest(ins.dest, rt, false, rt.kind == Kind::Str);
        }
        if (callee == "iter_has_next") {
            if (ins.operands.size() != 2) return unsup("for-loop bound check with bad operands");
            IRInstr fake; fake.op = IROpcode::Lt; fake.dest = ins.dest;
            fake.operands = ins.operands; fake.extra = "<";
            return emit_compare(fake);
        }
        if (callee == "panic") {
            if (ins.operands.size() != 1) return unsup("panic with bad operands");
            if (!emit_call("xprt_panic", {{ins.operands[0], vt_simple(Kind::Str)}}))
                return false;
            w(0xD4200020u);
            if (!ins.dest.empty()) {
                mov_imm64(0, 0);
                VType t = operand_type(ins.dest);
                return store_dest(ins.dest, t.known() ? t : vt_int(64));
            }
            return true;
        }
        auto it = cg.fns.find(callee);
        if (it == cg.fns.end())
            return unsup("call to unknown pulse '" + callee + "'");
        const FnSig& csig = it->second;
        const IRFunction& cfn = *csig.fn;
        if (csig.ret.kind == Kind::Unsupported)
            return unsup("call to pulse '" + callee + "' returning '" + csig.ret.name + "'");
        if (ins.operands.size() != csig.params.size())
            return unsup("call to pulse '" + callee + "' with " +
                         std::to_string(ins.operands.size()) + " arguments but it takes " +
                         std::to_string(csig.params.size()));
        for (size_t i = 0; i < csig.params.size(); i++)
            if (csig.params[i].kind == Kind::Unsupported)
                return unsup("call to pulse '" + callee + "' whose parameter '" +
                             cfn.params[i].name + "' has type '" + csig.params[i].name + "'");
        std::string sym;
        bool extern_str_wrap = false;
        if (!cfn.blocks.empty()) {
            sym = mangle(callee);
        } else if (cfn.is_extern) {
            sym = callee;
            extern_str_wrap = true;
            if (csig.ret.kind == Kind::Closure)
                return unsup("extern pulse '" + callee +
                             "' returning a closure (no C ABI)");
            for (size_t i = 0; i < csig.params.size(); i++)
                if (csig.params[i].kind == Kind::Closure &&
                    !xphage::fntype::is_c_callback_type(csig.params[i].name))
                    return unsup("extern pulse '" + callee +
                                 "' taking a closure parameter of type '" +
                                 csig.params[i].name +
                                 "' (only pulse() -> int crosses, as a task box)");
        } else if (Codegen::is_libm_helper(callee)) {
            sym = callee;
        } else {
            return unsup("call to signature-only pulse '" + callee +
                         "' (no native implementation mapped)");
        }
        if (callee.rfind("xp_agg_box__", 0) == 0 ||
            callee.rfind("xp_agg_unbox__", 0) == 0 ||
            callee.rfind("xp_agg_box_free__", 0) == 0) {
            // EchoAgg<T> intrinsics (see x86 path).
            if (!load_operand(ins.operands[0],
                              callee.rfind("xp_agg_box__", 0) == 0
                                  ? csig.params[0] : vt_int(64)))
                return false;
            if (callee.rfind("xp_agg_box_free__", 0) == 0) {
                free_agg_x0(csig.params[1].name);
                mov_imm64(0, 0);
                if (!ins.dest.empty())
                    return store_dest(ins.dest, vt_int(64), false);
                return true;
            }
            std::string t = callee.rfind("xp_agg_unbox__", 0) == 0
                ? csig.ret.name : csig.params[0].name;
            if (!clone_agg_x0(t)) return false;
            if (!ins.dest.empty()) {
                if (callee.rfind("xp_agg_unbox__", 0) == 0)
                    return store_dest(ins.dest, csig.ret, false, true);
                return store_dest(ins.dest, vt_int(64), false);
            }
            return true;
        }
        if (cfn.is_extern) {
            bool any_agg = csig.ret.kind == Kind::Agg;
            for (auto& pt : csig.params)
                if (pt.kind == Kind::Agg) any_agg = true;
            if (any_agg)
                return emit_extern_struct_call(ins, csig, cfn, sym);
        }
        if ((int)ins.operands.size() > 24)
            return unsup("call with more than 24 arguments");
        std::vector<VType> arg_types;
        for (size_t i = 0; i < ins.operands.size(); i++) {
            VType pt = csig.params[i];
            bool is_ref = i < csig.param_ref.size() && csig.param_ref[i];
            if (is_ref && cfn.is_extern &&
                (pt.kind == Kind::Str || pt.kind == Kind::Agg ||
                 pt.kind == Kind::Closure))
                return unsup("extern pulse '" + callee +
                             "' taking a ref/mut_ref parameter of type '" +
                             cfn.params[i].type_name + "' (no C ABI)");
            if (is_ref) {
                if (!stage_ref_arg(ins.operands[i], pt, (int)i)) return false;
                arg_types.push_back(vt_int(64));
            } else if (extern_str_wrap && pt.kind == Kind::Str) {
                if (!load_operand(ins.operands[i], pt)) return false;
                // x0 already holds the XpStr*: call directly.
                // Staging it in arg_temp(0) first (the previous
                // shape) overwrote the already-staged first
                // argument, so an extern with two str parameters
                // (xprt_crypt_hash) received the second handle
                // where the first const char* belonged.
                call_sym("xprt_str_cstr"); // x0 = const char*
                stage_x0((int)i);
                arg_types.push_back(vt_int(64));
            } else {
                if (!load_operand(ins.operands[i], pt)) return false;
                if (pt.kind == Kind::Float) {
                    if (cfn.is_extern && pt.f32) w(0x1E624000u);
                    stage_d0((int)i);
                } else stage_x0((int)i);
                arg_types.push_back(pt);
            }
        }
        if (!call_staged(sym, arg_types)) return false;
        if (!ins.dest.empty()) {
            VType rt = csig.ret;
            if (extern_str_wrap && rt.kind == Kind::Str) {
                call_sym("xprt_str_new"); // x0 = const char* -> XpStr*
            }
            if (cfn.is_extern && rt.kind == Kind::Float && rt.f32)
                w(0x1E22C000u); // fcvt d0, s0
            if (rt.kind == Kind::Int) extend_x0(rt.width, rt.uns);
            if (rt.kind == Kind::Bool) { cmp_imm0(0); cset(0, 1); }
            if (rt.kind == Kind::Void) mov_imm64(0, 0);
            return store_dest(ins.dest, rt.known() ? rt : vt_int(64), false, owned_kind(rt.kind));
        }
        return true;
    }
};

NativeResult compile_ir(const IRModule& mod_in, const std::string& output_obj,
                        const NativeConfig& cfg) {
    NativeResult res;
    res.output_obj = output_obj;
    // Emission is host-independent byte generation for either
    // target; linking/running needs the target toolchain.
    IRModule mod = optimize_ir(canonicalize_ir(mod_in));
    Codegen cg(mod);
    cg.e.aarch64 = cfg.target == NativeTarget::AArch64;
    if (!cg.analyze()) { res.error = cg.err; return res; }
    // Verify the code that will actually be emitted: functions
    // reachable from main. Unreachable stdlib/generic
    // instantiations are dead-code eliminated, so a lowering
    // placeholder inside one must not block a program that never
    // calls it (verify_ir() itself remains strict over a whole
    // module for direct callers).
    {
        IRModule live;
        live.name = mod.name;
        live.globals = mod.globals;
        for (auto& fn : mod.functions)
            if (fn.blocks.empty() || cg.reachable.count(fn.name))
                live.functions.push_back(fn);
        auto verrs = verify_ir(live);
        if (!verrs.empty()) {
            std::ostringstream ss;
            ss << "lysogen: IR verification failed (" << verrs.size() << " error(s)):";
            for (auto& v : verrs) ss << "\n  " << v;
            res.error = ss.str();
            return res;
        }
    }
    if (!cg.emit_globals()) { res.error = cg.err; return res; }
    // emit reachable defined functions (main last is fine; order irrelevant)
    for (auto& fn : mod.functions) {
        if (fn.blocks.empty()) continue;
        if (!cg.reachable.count(fn.name)) continue;
        if (cfg.target == NativeTarget::AArch64) {
            FnGenArm gen(cg, fn, cg.fns[fn.name]);
            if (!gen.emit()) { res.error = gen.err; return res; }
        } else {
            FnGen gen(cg, fn, cg.fns[fn.name]);
            if (!gen.emit()) { res.error = gen.err; return res; }
        }
        if (cfg.verbose) {
            // (kept quiet by default; interface reports the object path)
        }
    }
    std::string err;
    cg.e.resolve_fixups(err);
    if (!err.empty()) { res.error = "lysogen: " + err; return res; }
    bool aarch64 = cfg.target == NativeTarget::AArch64;
    bool wrote = cfg.format == ObjectFormat::Xcu
                     ? write_xcu_obj(output_obj, cg.e, err, aarch64)
                     : write_elf(output_obj, cg.e, err, aarch64 ? 183 : 62);
    if (!wrote) {
        res.error = "lysogen: " + err; return res;
    }
    res.success = true;
    return res;
}

} // namespace xphage::codegen_lysogen
