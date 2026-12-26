#pragma once
// xphage_codegen_transpiler internal: XIL emitter helpers + declaration.
// ============================================================
// XPhage AST-based C++17 Transpiler
// Phase 1-3: Full AST visitor, production-quality output
// AeonCoreX Lab
// ============================================================
#include "codegen_transpiler.hpp"
#include <xphage/enum_shape.hpp>
#include <xphage/fn_type.hpp>
#include "xphage/version.hpp"
#include "xphage/ast.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include <fstream>
#include <sstream>
#include <iostream>
#include <unordered_set>
#include <unordered_map>
#include <regex>
#include <vector>
#include <algorithm>
#include <cctype>

namespace xphage::codegen_transpiler {

using namespace xphage::ir;

namespace detail {

// ── Name/type helpers (mirrors ASTTranspiler's cpp_name/cpp_type
// conventions closely enough to produce compatible output, but
// operates on already-lowered IR types instead of AST type strings) ──

inline std::string xil_cpp_name(const std::string& name) {
    // IR values are frequently carried around with a leading '%'
    // (SSA-style register/global references). A C++ identifier can
    // never start with '%', so normalize it away wherever a name is
    // about to be *declared* or *referenced as an identifier* (as
    // opposed to used as a Call.extra callee, which is handled at
    // the lowering level — see ir_lower.cpp's CallExpr case).
    std::string n = name;
    if (!n.empty() && n[0] == '%') n = n.substr(1);
    // A realm-qualified name (e.g. "Geometry::Vector2",
    // "App::Models::User", "Geometry::length_sq") cannot be declared
    // as a fresh struct/function name with "::" embedded — that
    // syntax is only legal for out-of-line *definitions* of an
    // already-declared namespace/class member, not for introducing a
    // brand-new one. Rather than restructure every emission site
    // (struct decls, forward decls, globals, function bodies) to open
    // and close real nested `namespace Geometry { ... }` blocks
    // consistently, flatten the path into a single valid identifier
    // by replacing "::" with "_" — applied uniformly at every
    // declaration site AND every reference site (calls, spawn, field
    // types), so "Geometry::length_sq(v)" and the function declared
    // for realm member "length_sq" inside "Geometry" always agree on
    // the same mangled name "Geometry_length_sq". This preserves full
    // realm-qualification semantics (distinct realms can't collide)
    // without needing real C++ namespace scoping.
    if (n.find("::") != std::string::npos) {
        std::string mangled;
        mangled.reserve(n.size());
        for (size_t i = 0; i < n.size(); i++) {
            if (n[i] == ':' && i + 1 < n.size() && n[i+1] == ':') { mangled += '_'; i++; }
            else mangled += n[i];
        }
        n = mangled;
    }
    // Reserved-word collisions are rare for XPhage identifiers, but
    // guard the handful of C++ keywords that are common English
    // words a user might plausibly pick as a variable name. `abs`
    // is here for the same reason as in ASTTranspiler::cpp_reserved:
    // the stdlib math pulse `abs(float)` emitted as a global
    // `double abs(double)` collides with macOS libc++'s std::abs
    // noexcept spec; the generated symbol becomes xp_abs while the
    // XPhage-level call stays `abs(...)`. Extern calls bypass this
    // (see the Call emission) and keep the real C symbol. The
    // generated entry point's parameters (_xp_entry_argc/
    // _xp_entry_argv) are renamed here too, so a user variable
    // spelled that way can never collide with the parameter.
    static const std::unordered_map<std::string, std::string> reserved = {
        {"class","xp_class"}, {"struct","xp_struct"}, {"new","xp_new"},
        {"delete","xp_delete"}, {"template","xp_template"}, {"this","xp_this"},
        {"namespace","xp_namespace"}, {"union","xp_union"}, {"friend","xp_friend"},
        {"abs","xp_abs"},
        {"_xp_entry_argc","xp__xp_entry_argc"},
        {"_xp_entry_argv","xp__xp_entry_argv"},
    };
    auto it = reserved.find(n);
    return it != reserved.end() ? it->second : n;
}

std::string xil_cpp_type(IRType t, const std::string& type_name = "");

// Maps a bare element-type string ("int", "str", or anything
// recursive like a tuple "(T, U)" or another "Vec<...>") to its C++
// equivalent. Shared by both the tuple-element mapping and the
// Vec/Map/Set element mapping below, rather than tripling the same
// int/float/bool/str dispatch in three places.

// "ref Vec<int>" / "mut_ref Vec<int>" / "own Vec<int>" -> "Vec<int>". The qualifier
// says how a parameter is passed, not what it is, so anything that classifies a
// value by its type (is it a Vec, a Map, a Set?) must look through it.
static std::string xil_strip_ownership(std::string t) {
    for (;;) {
        if (t.compare(0, 4, "own ") == 0)          t = t.substr(4);
        else if (t.compare(0, 4, "ref ") == 0)     t = t.substr(4);
        else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
        else break;
    }
    return t;
}

// Sized numeric type names -> exact-width C++ types ("" when `n` is not one).
static std::string xil_sized_cpp(const std::string& n) {
    if (n == "i8")    return "int8_t";
    if (n == "i16")   return "int16_t";
    if (n == "i32")   return "int32_t";
    if (n == "isize") return "int64_t";
    if (n == "u8")    return "uint8_t";
    if (n == "u16")   return "uint16_t";
    if (n == "u32")   return "uint32_t";
    if (n == "u64" || n == "usize") return "uint64_t";
    if (n == "f32")   return "float";
    if (n == "char")  return "char32_t";
    return "";
}
static bool xil_is_float_name(const std::string& n) { return n == "float" || n == "f32" || n == "double"; }
static bool xil_is_int_name(const std::string& n) {
    return n == "int" || (!xil_sized_cpp(n).empty() && n != "f32");
}
// "<digits>@<type>" -> a typed C++ literal expression
static bool xil_typed_literal(const std::string& v, std::string& out) {
    size_t at = v.find('@');
    if (at == std::string::npos || at == 0) return false;
    std::string cpp = xil_sized_cpp(v.substr(at + 1));
    if (cpp.empty()) return false;
    std::string val = v.substr(0, at);
    bool is_f = v.substr(at + 1) == "f32" || val.find('.') != std::string::npos ||
                val.find('e') != std::string::npos;
    out = "static_cast<" + cpp + ">(" + val + (is_f ? "" : "ULL") + ")";
    return true;
}

std::string xil_cpp_type_from_string(const std::string& e);

// `pulse(int, str) -> bool` -> `std::function<bool(long long, std::string)>`
inline std::string xil_fn_cpp_type(const std::string& fn_type) {
    std::vector<std::string> ps;
    std::string r;
    if (!fntype::split_fn_type(fn_type, ps, r))
        throw std::runtime_error("malformed closure type '" + fn_type + "'");
    std::string out = "std::function<" + xil_cpp_type_from_string(r) + "(";
    for (size_t i = 0; i < ps.size(); i++) {
        if (i) out += ", ";
        // Borrow qualifiers are part of the closure ABI: a
        // `pulse(mut_ref int) -> void` value must bind to the
        // caller's storage, exactly like a named pulse parameter.
        if (ps[i].compare(0, 8, "mut_ref ") == 0)
            out += xil_cpp_type_from_string(ps[i].substr(8)) + "&";
        else if (ps[i].compare(0, 4, "ref ") == 0)
            out += "const " + xil_cpp_type_from_string(ps[i].substr(4)) + "&";
        else
            out += xil_cpp_type_from_string(ps[i]);
    }
    return out + ")>";
}

// Closure environment: "$env:int;Vec<str>" (capture types in order)
// -> the shared heap tuple every copy of the closure points at.
inline std::string xil_env_cpp_type(const std::string& type_name) {
    std::string out = "std::shared_ptr<std::tuple<";
    std::string rest = type_name.substr(5);  // after "$env:"
    size_t start = 0;
    bool first = true;
    while (start < rest.size()) {
        size_t semi = rest.find(';', start);
        std::string t = rest.substr(
            start, semi == std::string::npos ? std::string::npos
                                             : semi - start);
        if (!first) out += ", ";
        out += xil_cpp_type_from_string(t);
        first = false;
        if (semi == std::string::npos) break;
        start = semi + 1;
    }
    return out + ">>";
}

inline std::string xil_cpp_type_from_string(const std::string& e) {
    std::string s = fntype::strip_qualifiers(e);
    // Raw pointer (FFI): *mut T -> T*, *const T -> const T*, recursively
    // so *mut *mut void is void**. Without this the XIL path spliced the
    // XPhage spelling into generated C++ and extern pointer signatures
    // did not compile at all on --backend=xil.
    if (s.compare(0, 5, "*mut ") == 0)
        return xil_cpp_type_from_string(s.substr(5)) + "*";
    if (s.compare(0, 7, "*const ") == 0)
        return "const " + xil_cpp_type_from_string(s.substr(7)) + "*";
    if (s == "void") return "void";
    if (s.compare(0, 5, "$env:") == 0) return xil_env_cpp_type(s);
    if (fntype::is_fn_type(s)) return xil_fn_cpp_type(s);
    if (auto sc = xil_sized_cpp(s); !sc.empty()) return sc;
    IRType et = s == "int" ? IRType::I64 : s == "float" ? IRType::F64
              : s == "bool" ? IRType::Bool : s == "str" ? IRType::String
              : IRType::Struct;
    return xil_cpp_type(et, et == IRType::Struct ? s : "");
}

// Best-effort mapping from an IRType (+ optional concrete struct
// name) to a C++ type string. Prefer the concrete type_name whenever
// it's populated (IRType::Struct is otherwise lossy — see log §8).
inline std::string xil_cpp_type(IRType t, const std::string& type_name) {
    // Borrow qualifiers win over the bare IRType: `mut_ref int`
    // arrives as I64 + type_name and must become `long long&`,
    // not `long long` (which silently copied).
    if (type_name.compare(0, 8, "mut_ref ") == 0)
        return xil_cpp_type_from_string(type_name.substr(8)) + "&";
    if (type_name.compare(0, 4, "ref ") == 0)
        return "const " + xil_cpp_type_from_string(type_name.substr(4)) + "&";
    switch (t) {
        case IRType::Void:   return "void";
        case IRType::I64:    return "long long";
        case IRType::F64:    return "double";
        case IRType::Bool:   return "bool";
        case IRType::String: return "std::string";
        // type_name may carry a realm-qualified path (e.g.
        // "Geometry::Vector2") — mangle it through xil_cpp_name the
        // same way struct declarations and call targets are, so a
        // type reference and its declaration always agree on the
        // same flattened identifier ("Geometry_Vector2").
        case IRType::Ptr:
            if (type_name.compare(0, 5, "$env:") == 0)
                return xil_env_cpp_type(type_name);
            return type_name.empty() ? "void*" : (xil_cpp_name(type_name) + "*");
        case IRType::Array:  return "_xp_vec<std::string>";
        case IRType::Struct: {
            if (type_name.empty()) return "/*struct*/ auto";
            // Ownership qualifiers are part of the type string (`ref Vec<str>`,
            // `mut_ref Vec<int>`). They say how the value is PASSED, so they map to
            // C++ reference forms of the underlying type instead of reaching the
            // output as a bare `ref` identifier (which did not compile): `ref` is a
            // const reference, `mut_ref` a mutable reference, `own` a plain value.
            if (type_name.compare(0, 4, "ref ") == 0)
                return "const " + xil_cpp_type_from_string(type_name.substr(4)) + "&";
            if (type_name.compare(0, 8, "mut_ref ") == 0)
                return xil_cpp_type_from_string(type_name.substr(8)) + "&";
            if (type_name.compare(0, 4, "own ") == 0)
                return xil_cpp_type(t, type_name.substr(4));
            if (type_name.compare(0, 5, "*mut ") == 0)
                return xil_cpp_type_from_string(type_name.substr(5)) + "*";
            if (type_name.compare(0, 7, "*const ") == 0)
                return "const " + xil_cpp_type_from_string(type_name.substr(7)) + "*";
            if (auto sc = xil_sized_cpp(type_name); !sc.empty()) return sc;
            if (fntype::is_fn_type(type_name)) return xil_fn_cpp_type(type_name);
            // Builtin Vec<T>/Map<K,V>/Set<T> collection: the mangled
            // name monomorphize.cpp produces for these ("Vec__int",
            // "Map__int__str", ...) is what a specialization site
            // carries, but here (a still-generic-shaped reference —
            // e.g. a bare field/param type string before mangling
            // applies, or a direct "Vec<int>" spelling) we recognize
            // the un-mangled "Base<Args>" spelling directly: check
            // whether type_name's base (before the first '<') is
            // Vec/Map/Set, and if so build std::vector<...>/
            // std::set<...>/std::map<K, V> directly via the same
            // bracket-depth-aware comma splitting used for tuples and
            // for generic-type-argument parsing elsewhere in this
            // codebase — instead of falling through to
            // xil_cpp_name(type_name), which would produce a flat,
            // meaningless identifier for a builtin collection.
            {
                size_t lt = type_name.find('<');
                if (lt != std::string::npos && type_name.back() == '>') {
                    std::string base = type_name.substr(0, lt);
                    if (base == "Vec" || base == "Map" || base == "Set") {
                        std::string inner = type_name.substr(lt + 1, type_name.size() - lt - 2);
                        // split_top_level, not a naive depth count:
                        // the '>' of `->` in Map<pulse(int) -> int, str>
                        // is not a closing bracket.
                        std::vector<std::string> elems =
                            fntype::split_top_level(inner);
                        if (base == "Vec" && elems.size() == 1) {
                            return "_xp_vec<" + xil_cpp_type_from_string(elems[0]) + ">";
                        }
                        if (base == "Set" && elems.size() == 1) {
                            return "_xp_set<" + xil_cpp_type_from_string(elems[0]) + ">";
                        }
                        if (base == "Map" && elems.size() == 2) {
                            return "_xp_map<" + xil_cpp_type_from_string(elems[0]) + ", " +
                                   xil_cpp_type_from_string(elems[1]) + ">";
                        }
                        // Arity mismatch — fall through to the generic
                        // xil_cpp_name(type_name) path below rather than
                        // guessing; downstream will surface a clearer error.
                    }
                }
            }
            // Tuple type: "(T, U, ...)" — map_type() classifies this
            // as IRType::Struct (it's non-empty and matches none of
            // the scalar cases), with the flat "(T, U)" string
            // preserved verbatim as type_name — see map_type's own
            // handling. Recognized and mapped to std::tuple<...> the
            // same way the AST transpiler's cpp_type() does (kept
            // deliberately in sync — see that function's own tuple
            // handling for the full comment on the bracket-depth-
            // aware comma split).
            if (type_name.front() == '(' && type_name.back() == ')') {
                std::string inner = type_name.substr(1, type_name.size() - 2);
                std::vector<std::string> elems =
                    fntype::split_top_level(inner);
                std::string out = "std::tuple<";
                for (size_t i = 0; i < elems.size(); i++) {
                    if (i) out += ", ";
                    out += xil_cpp_type_from_string(elems[i]);
                }
                out += ">";
                return out;
            }
            return xil_cpp_name(type_name);
        }
        case IRType::Func:
            if (type_name.empty())
                throw std::runtime_error(
                    "closure value without a function type reached XIL "
                    "emission (semantic analysis should have rejected it)");
            return xil_fn_cpp_type(type_name);
        default:              return ""; // Auto / unresolved — caller decides fallback
    }
}

inline bool is_percent_ref(const std::string& v) { return !v.empty() && v[0] == '%'; }

// Strip a leading '%' from a value reference for use as a bare C++
// identifier (register name or global name).
inline std::string strip_pct(const std::string& v) {
    return is_percent_ref(v) ? v.substr(1) : v;
}

// Is this operand a literal (number/string/bool/null) rather than a
// register/global reference? Used by the pre-declaration pass to
// decide whether a Store's source can inform a destination's type.
inline bool looks_like_string_literal(const std::string& v) {
    // A bare quoted literal (still produced by a couple of
    // lower-priority paths) OR the std::string("...") wrapped form
    // ir_lower.cpp's StringLit/f-string lowering now emits (see that
    // file for why bare `const char[]` literals were a problem for
    // extern "C" call argument wrapping) — both must be recognized
    // here, or type inference would silently stop treating actual
    // string literal operands as strings.
    if (v.size() >= 2 && v.front() == '"' && v.back() == '"') return true;
    static const std::string prefix = "std::string(\"";
    return v.size() > prefix.size() + 1 &&
           v.compare(0, prefix.size(), prefix) == 0 && v.back() == ')';
}
inline bool looks_like_bool_literal(const std::string& v) {
    return v == "true" || v == "false";
}
inline bool looks_like_float_literal(const std::string& v) {
    return v.find('.') != std::string::npos || v.find('e') != std::string::npos
        || v.find('E') != std::string::npos;
}

// A single function's worth of context needed by both emission
// phases: the struct/global registries (shared module-wide) plus the
// per-function register type map built by the pre-declaration pass.
struct StructRegistry {
    // type name -> (field name -> IRParam)
    std::unordered_map<std::string, std::unordered_map<std::string, IRParam>> fields;
    // type name -> declaration order (for struct emission)
    std::unordered_map<std::string, std::vector<std::string>> order;
};

struct EnumRegistry {
    // enum name -> the full IREnumDecl, so both the inference pass
    // (resolving a Spawn/EnumMatch's concrete C++ type) and the
    // emission pass (picking the right variant index / payload type
    // for std::get<N>/std::in_place_index<N>) have everything they
    // need in one lookup.
    std::unordered_map<std::string, IREnumDecl> decls;
    // "EnumName::VariantName" -> index of that variant within its
    // enum's variants vector, matching the Tag enum class /
    // std::variant alternative order emit_enum_decl() generates —
    // both Spawn (construction) and EnumMatch (pattern comparison)
    // need this index.
    std::unordered_map<std::string, size_t> variant_index;
};

struct GlobalRegistry {
    // name (without '%') -> (IRType, type_name)
    std::unordered_map<std::string, std::pair<IRType, std::string>> types;
    // Names declared `flux`: storage is Flux<T>, so a value read /
    // method receiver / field base is `<name>.value`; only a plain
    // whole assignment writes the Flux itself (observer notify).
    std::unordered_set<std::string> flux;
};

struct FunctionRegistry {
    // name -> (ret type, ret type_name)
    std::unordered_map<std::string, std::pair<IRType, std::string>> rets;
    std::unordered_map<std::string, bool> is_signature_only;
    // name -> true for a genuine extern "C"/FFI declaration. Needed
    // at Call emission time so a call to an extern function (a) uses
    // the real, unmangled symbol name (never xil_cpp_name's "::"
    // flattening or keyword rewriting — see the extern forward-decl
    // comment for why) and (b) gets .c_str()/std::string(...)
    // wrapping around any `str`-typed argument/return, matching the
    // const char* ABI the declaration was emitted with.
    std::unordered_map<std::string, bool> is_extern;
    // name -> which parameter positions are str-typed (need .c_str()
    // at the call site).
    std::unordered_map<std::string, std::vector<bool>> extern_str_params;
    // name -> which parameter positions are `pulse() -> int` task
    // closures (boxed with _xp_task_box at the call site).
    std::unordered_map<std::string, std::vector<bool>> extern_closure_params;
    // name -> per-parameter borrow kind: 0 value, 1 ref, 2 mut_ref.
    // A ref/mut_ref argument that is a field access must bind to
    // the real field, not the GEP scratch register holding a copy
    // of it (mutations through the copy were silently lost).
    std::unordered_map<std::string, std::vector<int>> ref_params;
    // name -> parameter type_names (xp_agg_* intrinsic T lookup).
    std::unordered_map<std::string, std::vector<std::string>> param_type_names;
    // Names of impl methods, whose first parameter is the implicit
    // `self` receiver pointer (`T*` — see ir_lower.cpp's ImplDecl
    // lowering). Call emission needs this to tell a receiver
    // argument apart from an ordinary first argument.
    std::unordered_set<std::string> method_self;
};

// A register's inferred C++ type, discovered during the
// pre-declaration pass and consulted during emission.
struct RegType {
    std::string cpp_type = "auto";
    bool        resolved = false; // false => had to fall back to auto
};


class XILFunctionEmitter {
public:
    XILFunctionEmitter(const IRFunction& fn,
                        const StructRegistry& structs,
                        const GlobalRegistry& globals,
                        const FunctionRegistry& funcs,
                        const EnumRegistry& enums);
    std::string emit();
private:
    const IRFunction&       fn_;
    const StructRegistry&   structs_;
    const GlobalRegistry&   globals_;
    const FunctionRegistry& funcs_;
    const EnumRegistry&     enums_;
    std::unordered_map<std::string, RegType> reg_types_;
    std::vector<std::string>                 declare_order_;
    // Registers actually read as an operand somewhere in the function
    // — computed once in emit() and reused by emit_instr() to decide
    // whether a Call's dest register was actually declared (see
    // emit()'s forward-declare pruning) before emitting an assignment
    // to it; an unresolved AND unused dest is never declared, so
    // assigning to it would be a use of an undeclared identifier.
    std::unordered_set<std::string>          used_as_operand_;
    std::unordered_map<std::string, std::string> reg_struct_name_; // reg -> concrete struct type name, when known
    // A register produced by a GEP instruction doesn't hold a real
    // value of its own in this emitter — GEP always yields a
    // "pointer"-shaped reference in the IR's design (mirroring
    // LLVM's getelementptr), used both to *read* a field (the common
    // case) and to serve as a Store *destination* for writing one
    // (e.g. inside a lowered SpawnExpr, which does
    // `GEP field_reg, {obj}, "fieldname"` then
    // `Store {val, field_reg}` to initialize each field). Recording
    // (obj_expr, field_name) here for every GEP-produced register
    // lets Store detect "my destination operand is actually a field
    // reference" and emit `obj.field = val` directly, instead of
    // Store's normal `dest_reg = val` (which — before this fix —
    // silently overwrote the *temporary that held the last read*,
    // never touching the real struct at all: every SpawnExpr field
    // silently failed to initialize).
    std::unordered_map<std::string, std::pair<std::string,std::string>> gep_lvalue_; // reg -> (object_expr, field)
    // Load-produced registers: the register holds a snapshot copy
    // of *operand (bare `self` inside a method loads the receiver;
    // *p loads the pointee), but as a PLACE it still names
    // *operand. A ref/mut_ref argument or a Store destination
    // naming such a register must bind/write *operand itself, not
    // the snapshot — otherwise inc(self) mutated a throwaway copy.
    std::unordered_map<std::string, std::string> deref_lvalue_; // reg -> pointer operand
    // Generated registers (%r3, %_q_val0) whose C++ spelling would
    // collide with a parameter/capture of the same source name
    // (a captured variable literally named `r3`): renamed at every
    // declaration/reference site through cpp_reg().
    std::unordered_map<std::string, std::string> reg_rename_;
    std::string cpp_reg(const std::string& name) const;
    bool is_capture(const std::string& reg) const;
    bool is_param(const std::string& reg) const;
    // A non-parameter register whose inferred type is a reference
    // (`const T&` / `T&` — the result of a ref/mut_ref-returning
    // call, or a binding initialised from one) is stored as a
    // POINTER (`const T*` / `T*`): hoisted declarations cannot
    // initialise a C++ reference, and value storage would copy
    // the referent — returning that copy as a ref dangles, and
    // mutations through a mut_ref binding would be lost. Uses
    // dereference (ref()), assignments take the address.
    bool is_ref_reg(const std::string& reg) const;
    // A register name that collides with a module-level global (most
    // commonly a `flux` variable, since flux globals and ordinary
    // local registers share the same IR-level naming — both are just
    // "%name") must NOT get a local hoisted declaration. Without this
    // check, `absorb "purchase" { event_count = event_count + 1 }`
    // silently declared a brand-new local `long long event_count{}`
    // inside the handler function that shadowed the real
    // `Flux<long long> event_count` global — the handler updated its
    // own throwaway local instead of the real reactive state, and
    // `main()`'s subsequent read of the global saw it unchanged.
    bool is_global(const std::string& reg) const;
    void note_register(const std::string& dest);
    void set_reg_type(const std::string& dest, const std::string& cpp_type,
                       const std::string& struct_name = "");
    // Look up the field registry for a struct type, walking through
    // a value's already-known type when possible.
    const IRParam* find_field(const std::string& struct_type, const std::string& field) const;
    // Infer the C++ type (and, for structs, the concrete type name)
    // of an arbitrary operand — a register reference, a global
    // reference, or a literal. This is the heart of the type-
    // inference chain from log §22: Alloca -> Store initializer ->
    // Call return type -> GEP field type -> global registry ->
    // literal shape -> fallback auto.
    std::pair<std::string,std::string> infer_operand_type(const std::string& v);
    // Phase 1: walk every instruction once, without emitting
    // anything, to build reg_types_ before any C++ text is written.
    void infer_all_register_types();
    void infer_instr(const IRInstr& ins);
    // ── Phase 2: instruction -> C++ statement ──────────────────
    std::string ref(const std::string& v, bool flux_value = true);
    // The real lvalue expression for an operand produced by GEP
    // (a field access), recursing through nested field accesses:
    // a.b.v, not the scratch register that read a copy of it.
    // Returns "" when the operand is not a field access.
    std::string lvalue_expr(const std::string& v, int depth = 0);
    // Argument rendering for a ref/mut_ref parameter: bind to the
    // real field when the argument is a field access.
    std::string ref_arg(const std::string& v, bool borrowed);
    void emit_instr(const IRInstr& ins, std::ostringstream& s);
};


// Build the module-wide struct/global/function registries used by
// every function's type-inference pass.
inline StructRegistry build_struct_registry(const IRModule& mod) {
    StructRegistry reg;
    for (auto& td : mod.types) {
        if (td.is_abstract) continue; // nexus — no fields to register
        for (auto& f : td.fields) {
            reg.fields[td.name][f.name] = f;
            reg.order[td.name].push_back(f.name);
        }
    }
    return reg;
}

inline EnumRegistry build_enum_registry(const IRModule& mod) {
    EnumRegistry reg;
    for (auto& ed : mod.enums) {
        reg.decls[ed.name] = ed;
        for (size_t i = 0; i < ed.variants.size(); i++) {
            reg.variant_index[ed.name + "::" + ed.variants[i].name] = i;
        }
    }
    return reg;
}

inline GlobalRegistry build_global_registry(const IRModule& mod) {
    GlobalRegistry reg;
    for (auto& g : mod.globals) {
        reg.types[g.name] = {g.type, g.type_name};
        if (g.is_flux) reg.flux.insert(g.name);
    }
    return reg;
}

inline FunctionRegistry build_function_registry(const IRModule& mod) {
    FunctionRegistry reg;
    for (auto& fn : mod.functions) {
        reg.rets[fn.name] = {fn.ret_type, fn.ret_type_name};
        reg.is_signature_only[fn.name] = fn.is_signature_only;
        reg.is_extern[fn.name] = fn.is_extern;
        {
            std::vector<int> rp;
            for (auto& prm : fn.params) {
                if (prm.type_name.compare(0, 8, "mut_ref ") == 0) rp.push_back(2);
                else if (prm.type_name.compare(0, 4, "ref ") == 0) rp.push_back(1);
                else rp.push_back(0);
            }
            reg.ref_params[fn.name] = std::move(rp);
            std::vector<std::string> ptn;
            for (auto& prm : fn.params) ptn.push_back(prm.type_name);
            reg.param_type_names[fn.name] = std::move(ptn);
        }
        // Impl methods are named "Type::method" and carry the
        // implicit receiver as a leading `self` pointer parameter.
        if (fn.name.find("::") != std::string::npos &&
            !fn.params.empty() && fn.params[0].name == "self" &&
            fn.params[0].type == IRType::Ptr)
            reg.method_self.insert(fn.name);
        if (fn.is_extern) {
            std::vector<bool> str_params;
            for (auto& p : fn.params) str_params.push_back(p.type == IRType::String);
            reg.extern_str_params[fn.name] = std::move(str_params);
            std::vector<bool> closure_params;
            for (auto& p : fn.params)
                closure_params.push_back(
                    fntype::is_c_callback_type(p.type_name));
            reg.extern_closure_params[fn.name] = std::move(closure_params);
        }
    }
    return reg;
}

inline std::string emit_struct_decl(const IRTypeDecl& td) {
    std::ostringstream s;
    if (td.is_abstract) {
        // nexus: a compile-time contract — no C++ type (see the AST
        // backend's emit_nexus for the full rationale).
        return "// nexus " + td.name + " (compile-time contract; statically dispatched)\n\n";
    }
    s << "struct " << xil_cpp_name(td.name) << " {\n";
    for (auto& f : td.fields) {
        std::string ft = xil_cpp_type(f.type, f.type_name);
        if (ft.empty()) ft = "std::string"; // safest concrete default for an
                                             // unresolved struct field
        s << "    " << ft << " " << xil_cpp_name(f.name) << "{};\n";
    }
    // Structural equality/ordering, field by field in declaration
    // order — the same operators the AST backend's emit_forge emits
    // (see its comment): required by std::set/std::map over forge
    // elements/keys; compares field values only, never raw memory.
    {
        // Closure fields have no equality/ordering (sema rejects
        // comparing or keying on them); skip them here so the
        // generated operators still compile.
        std::vector<const IRParam*> cmp_fields;
        for (auto& f : td.fields)
            if (!fntype::contains_fn_type(f.type_name))
                cmp_fields.push_back(&f);
        std::string nm = xil_cpp_name(td.name);
        s << "    bool operator==(const " << nm << "& o) const {";
        if (cmp_fields.empty()) s << " return true; }\n";
        else {
            s << " return ";
            for (size_t i = 0; i < cmp_fields.size(); i++) {
                if (i) s << " && ";
                s << xil_cpp_name(cmp_fields[i]->name) << " == o."
                  << xil_cpp_name(cmp_fields[i]->name);
            }
            s << "; }\n";
        }
        s << "    bool operator!=(const " << nm << "& o) const { return !(*this == o); }\n";
        s << "    bool operator<(const " << nm << "& o) const {\n";
        for (auto* f : cmp_fields) {
            std::string fn = xil_cpp_name(f->name);
            s << "        if (!(" << fn << " == o." << fn << ")) return " << fn << " < o." << fn << ";\n";
        }
        s << "        return false;\n    }\n";
        s << "    bool operator>(const " << nm << "& o) const { return o < *this; }\n";
        s << "    bool operator<=(const " << nm << "& o) const { return !(o < *this); }\n";
        s << "    bool operator>=(const " << nm << "& o) const { return !(*this < o); }\n";
        s << "};\n";
        // Hash for Map/Set keys: field by field, mirroring
        // equality (closure fields skipped, as above). Mirrors
        // the AST backend's emit_forge.
        s << "inline uint64_t _xp_hash_value(const " << nm << "& v) {\n";
        s << "    uint64_t h = 0x243f6a8885a308d3ULL;\n";
        for (auto* f : cmp_fields) {
            std::string ft = xil_cpp_type(f->type, f->type_name);
            if (ft.empty()) ft = "std::string";
            s << "    h = _xp_hash_combine(h, _xp_hash<" << ft
              << ">{}(v." << xil_cpp_name(f->name) << "));\n";
        }
        s << "    return h;\n}\n\n";
        return s.str();
    }
}

// A single payload-carrying variant's storage type: 0 payload slots
// -> std::monostate (a real, distinct alternative so the variant's
// index alone identifies a no-payload variant, without needing a
// separate empty-tuple special case); 1 slot -> that type directly
// (no need to wrap a single value in a tuple); 2+ slots -> a real
// std::tuple. Every current book/spec example only uses 0 or 1
// payload slots per variant, but this doesn't special-case that away
// — a hypothetical `Pair(int, int)` variant still gets a correct,
// if currently un-destructurable-by-probe (see EnumMatch's own
// single-binding limitation), storage type.
inline std::string enum_variant_storage_type(const IREnumVariant& v) {
    if (v.payload.empty()) return "std::monostate";
    if (v.payload.size() == 1) {
        std::string t = xil_cpp_type(v.payload[0].type, v.payload[0].type_name);
        return t.empty() ? "std::string" : t;
    }
    std::ostringstream t;
    t << "std::tuple<";
    for (size_t i = 0; i < v.payload.size(); i++) {
        if (i) t << ", ";
        std::string pt = xil_cpp_type(v.payload[i].type, v.payload[i].type_name);
        t << (pt.empty() ? "std::string" : pt);
    }
    t << ">";
    return t.str();
}

// Emits a tagged-union struct for `enum Name { Variant1  Variant2
// (Type, Type)  ... }`: a `Tag` enum class for the discriminant, a
// std::variant over one alternative per declared variant (so
// zero-runtime-cost, type-safe payload storage — chosen over a
// string-encoded tag+fields struct specifically for performance:
// std::variant's storage is a plain tagged union with no heap
// allocation or parsing, matching how a Rust enum compiles), and one
// static factory function per variant for construction
// (`Status::make_Error("msg")`, called from Spawn's emission below).
inline std::string emit_enum_decl(const IREnumDecl& ed) {
    std::ostringstream s;
    std::string name = xil_cpp_name(ed.name);
    s << "struct " << name << " {\n";
    s << "    enum class XpTag {";
    for (size_t i = 0; i < ed.variants.size(); i++) {
        if (i) s << ", ";
        s << xil_cpp_name(ed.variants[i].name);
    }
    s << "};\n";
    s << "    XpTag xp_tag;\n";
    s << "    std::variant<";
    for (size_t i = 0; i < ed.variants.size(); i++) {
        if (i) s << ", ";
        s << enum_variant_storage_type(ed.variants[i]);
    }
    s << "> payload;\n";
    for (size_t i = 0; i < ed.variants.size(); i++) {
        auto& v = ed.variants[i];
        std::string vname = xil_cpp_name(v.name);
        s << "    static " << name << " make_" << vname << "(";
        for (size_t j = 0; j < v.payload.size(); j++) {
            if (j) s << ", ";
            std::string pt = xil_cpp_type(v.payload[j].type, v.payload[j].type_name);
            s << (pt.empty() ? "std::string" : pt) << " a" << j;
        }
        s << ") {\n";
        s << "        " << name << " r; r.xp_tag = XpTag::" << vname << ";\n";
        s << "        r.payload = " << name << "::payload_t(std::in_place_index<" << i << ">";
        if (v.payload.empty()) {
            s << ");\n";
        } else if (v.payload.size() == 1) {
            s << ", a0);\n";
        } else {
            s << ", std::make_tuple(";
            for (size_t j = 0; j < v.payload.size(); j++) {
                if (j) s << ", ";
                s << "a" << j;
            }
            s << "));\n";
        }
        s << "        return r;\n";
        s << "    }\n";
    }
    // A named alias for the payload's variant type, used above by
    // std::in_place_index construction (needed since the variant's
    // full template argument list would otherwise have to be
    // repeated verbatim at every construction site).
    s << "    using payload_t = decltype(payload);\n";
    // Structural equality/ordering — tag first, then the payload's
    // active value (std::variant compares values, tuples element by
    // element). Mirrors the AST backend's emit_enum exactly; required
    // by std::set/std::map over enum elements/keys.
    bool closure_payload = false;
    for (auto& v : ed.variants)
        for (auto& pl : v.payload)
            if (fntype::contains_fn_type(pl.type_name))
                closure_payload = true;
    if (closure_payload) {
        // Tag-only: closure payloads have no equality/ordering.
        s << "    bool operator==(const " << name << "& o) const { return xp_tag == o.xp_tag; }\n";
        s << "    bool operator!=(const " << name << "& o) const { return !(*this == o); }\n";
        s << "    bool operator<(const " << name << "& o) const { return xp_tag < o.xp_tag; }\n";
        s << "    bool operator>(const " << name << "& o) const { return o < *this; }\n";
        s << "    bool operator<=(const " << name << "& o) const { return !(o < *this); }\n";
        s << "    bool operator>=(const " << name << "& o) const { return !(*this < o); }\n";
    } else {
        s << "    bool operator==(const " << name << "& o) const { return xp_tag == o.xp_tag && payload == o.payload; }\n";
        s << "    bool operator!=(const " << name << "& o) const { return !(*this == o); }\n";
        s << "    bool operator<(const " << name << "& o) const {\n";
        s << "        if (xp_tag != o.xp_tag) return xp_tag < o.xp_tag;\n";
        s << "        return payload < o.payload;\n    }\n";
        s << "    bool operator>(const " << name << "& o) const { return o < *this; }\n";
        s << "    bool operator<=(const " << name << "& o) const { return !(o < *this); }\n";
        s << "    bool operator>=(const " << name << "& o) const { return !(*this < o); }\n";
    }
    s << "};\n";
    // Hash for Map/Set keys: tag + active payload, mirroring
    // equality (closure payload: tag only). Mirrors the AST
    // backend's emit_enum.
    s << "inline uint64_t _xp_hash_value(const " << name << "& v) {\n";
    s << "    uint64_t h = _xp_hash_mix((uint64_t)v.xp_tag + 0x9e3779b97f4a7c15ULL);\n";
    s << "    switch (v.payload.index()) {\n";
    for (size_t i = 0; i < ed.variants.size(); i++) {
        auto& v = ed.variants[i];
        bool has_fn = false;
        for (auto& pl : v.payload)
            if (fntype::contains_fn_type(pl.type_name)) has_fn = true;
        s << "        case " << i << ": ";
        if (v.payload.empty() || has_fn) {
            s << "break;\n";
        } else {
            s << "h = _xp_hash_combine(h, _xp_hash<"
              << enum_variant_storage_type(v)
              << ">{}(std::get<" << i << ">(v.payload))); break;\n";
        }
    }
    s << "        default: break;\n    }\n    return h;\n}\n\n";
    return s.str();
}

inline std::string emit_global_decl(const IRGlobal& g) {
    std::ostringstream s;
    std::string ct = xil_cpp_type(g.type, g.type_name);
    if (ct.empty()) ct = "std::string";
    std::string cname = xil_cpp_name(g.name);
    // Defend against a name collision with a C/C++ standard-library
    // macro (NAN, INFINITY/HUGE_VAL-style macros, EOF, errno, etc.).
    // These are textual substitutions the preprocessor performs
    // before the compiler ever sees the identifier, so even a
    // perfectly legal XPhage name — a stdlib constant spelled
    // `atom NAN: float = ...` was exactly this case — would
    // otherwise expand into nonsense (`double NAN = ...`
    // literally becomes `double 0.0 = ...` after macro substitution,
    // a hard syntax error). #undef-ing any same-named macro
    // immediately before the declaration is safe: it only affects
    // this translation unit, after all real system headers have
    // already been included above. Matches the AST transpiler's
    // identical, name-agnostic guard (see its emit() global-variable
    // loop) — this bug was found by testing `~link "math"` through
    // XIL directly, since the golden test suite doesn't exercise any
    // stdlib module.
    s << "#ifdef " << cname << "\n";
    s << "#undef " << cname << "\n";
    s << "#endif\n";
    if (g.is_flux) {
        s << "Flux<" << ct << "> " << cname;
        if (!g.init_value.empty()) {
            // Same raw-string init_value convention as below:
            // a str flux initialiser needs its quotes back
            // (`flux label: str = "start"` emitted Flux<...>(start)).
            if (ct == "std::string" && g.init_value.front() != '"')
                s << "(\"" << g.init_value << "\")";
            else
                s << "(" << g.init_value << ")";
        }
        s << ";\n";
        return s.str();
    }
    s << (g.is_const ? "const " : "") << ct << " " << cname;
    if (!g.init_value.empty()) {
        s << " = ";
        // A string-typed global's init_value is stored raw (without
        // quotes) in the IR dump path, but literal C++ initializers
        // need the quotes back for anything not already numeric/bool.
        if (ct == "std::string" && !g.init_value.empty() && g.init_value.front() != '"') {
            s << "\"" << g.init_value << "\"";
        } else {
            s << g.init_value;
        }
    } else if (ct == "std::string") {
        s << " = \"\"";
    } else {
        s << "{}";
    }
    s << ";\n";
    return s.str();
}

// Stdlib runtime implementations for the XIL backend, ported directly
// from the AST transpiler's equivalent (and already-tested) runtime
// blocks (see ASTTranspiler::emit(), the `if (imports_.count(...))`
// blocks for io/collections) rather than re-implemented
// from scratch, to avoid any behavioral drift between the two C++
// backends for the same stdlib call. Each block is gated on whether
// the corresponding `~link "..."` actually appears in mod.imports, so
// a program that doesn't use a given stdlib module doesn't pay for
// (or risk a redefinition/collision from) code it never calls.
//
// Prior to this fix, none of these were present in XIL's output at
// all: every stdlib pulse declaration (vec_push, str_split, sqrt,
// io_read, ...) is body-less in library/*.xh, gets lowered with
// is_signature_only=true, and XIL correctly emits no declaration for
// a signature-only function (see the is_signature_only handling
// elsewhere in this file) -- but with no implementation anywhere in
// the generated .cpp either, any program actually calling one of
// these compiled fine and then failed at the final C++ link step
// with an undefined-reference error. This was a real gap: the golden
// test suite doesn't exercise ~link "collections"/"math"/etc., so it
// went uncaught until checked directly against the stdlib surface.
inline std::string xil_stdlib_runtime(const xphage::ir::IRModule& mod) {
    std::unordered_set<std::string> imports(mod.imports.begin(), mod.imports.end());
    std::ostringstream out;
    // (io is XPhage source now; see the AST path's note.)
    // (collections is XPhage source now -- see the AST path's note;
    //  the string-handle runtime block that used to be emitted here
    //  is gone, exactly as for io.)
    return out.str();
}


// Small self-contained runtime prelude for the handful of stdlib-ish
// intrinsics XIL-generated code can call (fstring formatting, for-in
// iteration probing). Kept minimal and dependency-free rather than
// pulling in the full ASTTranspiler runtime surface, since the XIL
// backend is meant to be independently testable.
inline std::string xil_runtime_prelude() {
    return
        "// ── XIL runtime prelude ─────────────────────────────────\n"
        "template<typename T>\n"
        "class Flux {\n"
        "public:\n"
        "  T value;\n"
        "  std::vector<std::function<void(const T&)>> observers;\n"
        "  Flux() = default;\n"
        "  explicit Flux(T v) : value(std::move(v)) {}\n"
        "  Flux& operator=(T v) { value = std::move(v); notify(); return *this; }\n"
        "  operator const T&() const { return value; }\n"
        "  void subscribe(std::function<void(const T&)> cb) { observers.push_back(cb); }\n"
        "  void notify() { for(auto& cb: observers) cb(value); }\n"
        "  bool operator==(const T& o) const { return value == o; }\n"
        "  bool operator!=(const T& o) const { return value != o; }\n"
        "  friend bool operator==(const T& o,const Flux& f){return f.value==o;}\n"
        "  friend std::ostream& operator<<(std::ostream& os,const Flux& f){return os<<f.value;}\n"
        "};\n\n"
        "class EventBus {\n"
        "public:\n"
        "  using Handler = std::function<void(const std::unordered_map<std::string,std::string>&)>;\n"
        "  static EventBus& global() { static EventBus eb; return eb; }\n"
        "  void emit(const std::string& e, std::unordered_map<std::string,std::string> d={})\n"
        "    { auto it=handlers.find(e); if(it!=handlers.end()) for(auto& h:it->second) h(d); }\n"
        "  void on(const std::string& e, Handler h) { handlers[e].push_back(h); }\n"
        "private:\n"
        "  std::unordered_map<std::string,std::vector<Handler>> handlers;\n"
        "};\n\n"
        "template <typename T>\n"
        "std::string xp_to_string(const T& v) {\n"
        "    std::ostringstream oss; oss << v; return oss.str();\n"
        "}\n"
        "inline std::string xp_to_string(const std::string& v) { return v; }\n"
        "inline std::string xp_to_string(bool v) { return v ? \"true\" : \"false\"; }\n"
        "inline std::string xp_to_string(char32_t v) { return _xp_utf8(v); }\n"
        "inline std::string xp_to_string(int8_t v)  { return std::to_string((int)v); }\n"
        "inline std::string xp_to_string(uint8_t v) { return std::to_string((int)v); }\n"
        "inline std::string xp_fstring_format(const std::string& raw) {\n"
        "    // Minimal passthrough: full {expr} interpolation happens in\n"
        "    // the AST transpiler path today. XIL forwards the raw text\n"
        "    // rather than silently dropping it, so output is at least\n"
        "    // inspectable/debuggable end-to-end.\n"
        "    return raw;\n"
        "}\n"
        "template <typename It, typename End>\n"
        "inline bool xp_iter_has_next(const It& cur, const End& end) {\n"
        "    return !(cur == end);\n"
        "}\n"
        "inline bool xp_iter_has_next(long long cur, long long end) { return cur < end; }\n"
        "\n";
}

} // namespace detail

} // namespace xphage::codegen_transpiler
