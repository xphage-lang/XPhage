// xphage_codegen_transpiler — AST transpiler (split from transpiler.cpp, structural refactor 2026-12-22)
#include "transpiler_detail.hpp"
#include <fstream>
#include <iostream>

namespace xphage::codegen_transpiler {

    ASTTranspiler::ASTTranspiler(const TranspilerConfig& cfg) : cfg_(cfg) {}

    std::string ASTTranspiler::emit(const Program& prog) {
        // Collect ~link imports first
        for (auto& n : prog) {
            if (n && n->kind == NodeKind::LinkStmt) {
                imports_.insert(n->value);
            }
        }

        // Collect extern function signatures — specifically, which
        // parameters/return values are `str`, since extern "C"
        // functions cannot use std::string directly (it has no
        // defined C ABI). Call sites need this to know where to
        // insert .c_str() / wrap a returned const char* back into
        // std::string. See emit_extern() and the CallExpr case in
        // emit_expr() for how this gets used.
        auto register_extern = [&](const ASTNodePtr& n) {
            if (!n || n->kind != NodeKind::ExternDecl) return;
            std::vector<bool> str_params;
            for (auto& p : n->children) {
                if (p && p->kind == NodeKind::FieldDecl) str_params.push_back(p->extra == "str");
            }
            extern_str_params_[n->value] = std::move(str_params);
            std::vector<bool> closure_params;
            for (auto& p : n->children) {
                if (p && p->kind == NodeKind::FieldDecl)
                    closure_params.push_back(
                        fntype::is_c_callback_type(p->extra));
            }
            extern_closure_params_[n->value] = std::move(closure_params);
            if (n->extra2 == "str") extern_str_return_.insert(n->value);
        };
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::ExternDecl) {
                register_extern(n);
            } else if (n->kind == NodeKind::Block && is_extern_block(*n)) {
                for (auto& c : n->children) register_extern(c);
            }
        }

        // Pre-pass: record every `enum Name { ... }` declaration
        // (walking into realms too) before any expression emission
        // happens — see enum_decls_'s own comment for why.
        std::function<void(const ASTNodePtr&, const std::string&)> collect_enum;
        collect_enum = [&](const ASTNodePtr& n, const std::string& prefix) {
            if (!n) return;
            if (n->kind == NodeKind::EnumDecl && !n->value.empty()) {
                // Qualified key first (Geo::Shape vs Physics::Shape
                // are different enums); bare alias first-wins for
                // unqualified references inside the realm.
                enum_decls_[prefix + n->value] = n.get();
                if (!enum_decls_.count(n->value))
                    enum_decls_[n->value] = n.get();
            }
            if ((n->kind == NodeKind::FluxDecl || n->kind == NodeKind::ConstDecl ||
                 n->kind == NodeKind::AtomDecl || n->kind == NodeKind::ShadowDecl ||
                 n->kind == NodeKind::GlobalDecl) && !n->value.empty()) {
                std::string gt = n->kind == NodeKind::GlobalDecl
                                     ? std::string("str") : n->extra;
                if (!gt.empty()) {
                    global_types_[prefix + n->value] = strip_ownership(gt);
                    if (!global_types_.count(n->value))
                        global_types_[n->value] = strip_ownership(gt);
                }
                if (n->kind == NodeKind::FluxDecl) {
                    flux_vars_.insert(prefix + n->value);
                    flux_vars_.insert(n->value);
                }
            }
            if ((n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl) &&
                !n->value.empty() && !n->extra2.empty()) {
                fn_ret_xp_[prefix + n->value] = n->extra2;
                if (!fn_ret_xp_.count(n->value))
                    fn_ret_xp_[n->value] = n->extra2;
            }
            std::string child_prefix = prefix;
            if (n->kind == NodeKind::RealmDecl && !n->value.empty())
                child_prefix = prefix + n->value + "::";
            for (auto& c : n->children) collect_enum(c, child_prefix);
        };
        for (auto& n : prog) collect_enum(n, "");

        // Pre-pass: record every `impl Type { ... }` / `impl Nexus
        // for Type { ... }` block's methods, keyed by the receiver
        // type name (n->extra — see parse_impl_decl) — needed by
        // emit_forge() so it can declare each method as a real struct
        // member before emit_impl()'s out-of-line definitions try to
        // attach to it. Also walks into realms.
        std::function<void(const ASTNodePtr&, const std::string&)> collect_impl_methods;
        collect_impl_methods = [&](const ASTNodePtr& n, const std::string& prefix) {
            if (!n) return;
            if (n->kind == NodeKind::ImplDecl && !n->extra.empty()) {
                // Key by the realm-qualified receiver: `impl Vec2`
                // inside Geo and inside Physics are different
                // method tables, and `impl Geo::Vec2` written
                // outside the realm must attach to Geo's forge
                // (previously keyed "Geo::Vec2" while emit_forge
                // looked up bare "Vec2", so the method was never
                // declared in the struct and C++ rejected it).
                std::string recv = n->extra;
                if (recv.find("::") == std::string::npos)
                    recv = prefix + recv;
                for (auto& method : n->children) {
                    if (method) impl_methods_[recv].push_back(method.get());
                }
            }
            std::string child_prefix = prefix;
            if (n->kind == NodeKind::RealmDecl && !n->value.empty())
                child_prefix = prefix + n->value + "::";
            for (auto& c : n->children) collect_impl_methods(c, child_prefix);
        };
        for (auto& n : prog) collect_impl_methods(n, "");

        // Pre-pass: record every `forge Type { field: FieldType, ...
        // }` declaration's field types into struct_fields_ — see its
        // own comment above for why.
        std::function<void(const ASTNodePtr&, const std::string&)> collect_struct_fields;
        collect_struct_fields = [&](const ASTNodePtr& n, const std::string& prefix) {
            if (!n) return;
            if (n->kind == NodeKind::ForgeDecl && !n->value.empty()) {
                for (auto& field : n->children) {
                    if (field && field->kind == NodeKind::FieldDecl &&
                        !field->value.empty() && !field->extra.empty()) {
                        struct_fields_[prefix + n->value + "::" + field->value] = field->extra;
                        std::string bare_key = n->value + "::" + field->value;
                        if (!struct_fields_.count(bare_key))
                            struct_fields_[bare_key] = field->extra;
                    }
                }
            }
            std::string child_prefix = prefix;
            if (n->kind == NodeKind::RealmDecl && !n->value.empty())
                child_prefix = prefix + n->value + "::";
            for (auto& c : n->children) collect_struct_fields(c, child_prefix);
        };
        for (auto& n : prog) collect_struct_fields(n, "");

        // Pre-pass: a C++ struct cannot have a data member and a member
        // function with the same name, but XPhage allows both (the
        // language book's own nexus example has `forge Dog { name: str }`
        // together with a method `name()`). For every forge whose field
        // name is also the name of one of its impl methods, that field
        // name is recorded in colliding_fields_ and EVERY forge field of
        // that name is emitted as `<name>__f` (declaration, spawn
        // initializer, and member access alike — see field_name()).
        // Renaming per NAME rather than per type keeps the rewrite
        // consistent at access sites that do not know the receiver's
        // type; method-call callees are never renamed (callee_member_).
        {
            auto bare = [](std::string t) {
                size_t lt = t.find('<');
                if (lt != std::string::npos) t = t.substr(0, lt);
                size_t cc = t.rfind("::");
                return cc == std::string::npos ? t : t.substr(cc + 2);
            };
            std::unordered_map<std::string, std::unordered_set<std::string>> forge_fields;
            std::function<void(const ASTNodePtr&)> gather;
            gather = [&](const ASTNodePtr& n) {
                if (!n) return;
                if (n->kind == NodeKind::ForgeDecl && !n->value.empty())
                    for (auto& f : n->children)
                        if (f && f->kind == NodeKind::FieldDecl) forge_fields[bare(n->value)].insert(f->value);
                for (auto& c : n->children) gather(c);
            };
            for (auto& n : prog) gather(n);
            for (auto& [recv, methods] : impl_methods_) {
                auto fit = forge_fields.find(bare(recv));
                if (fit == forge_fields.end()) continue;
                for (auto* m : methods)
                    if (m && fit->second.count(m->value)) colliding_fields_.insert(m->value);
            }
        }

        std::ostringstream hdr;
        hdr << "// ─────────────────────────────────────────────\n";
        hdr << "// Generated by XPhage Transpiler v" << xphage::VERSION << "\n";
        hdr << "// https://github.com/xphage-lang/XPhage\n";
        hdr << "// ─────────────────────────────────────────────\n";
        hdr << "#include <iostream>\n";
        hdr << "#include <string>\n";
        hdr << "#include <vector>\n";
        hdr << "#include <set>\n";
        hdr << "#include <map>\n";
        hdr << "#include <thread>\n";
        hdr << "#include <chrono>\n";
        hdr << "#include <cstdlib>\n";
        hdr << "#include <functional>\n";
        hdr << "#include <memory>\n";
        hdr << "#include <unordered_map>\n";
        hdr << "#include <future>\n";
        hdr << "#include <mutex>\n";
        hdr << "#include <optional>\n";
        hdr << "#include <stdexcept>\n";
        hdr << "#include <sstream>\n";
        hdr << "#include <filesystem>\n";
        hdr << "#include <type_traits>\n";
        hdr << "#include <variant>\n";
        hdr << "#include <tuple>\n";
        // Program-argument capture: the generated main() (explicit
        // or implicit) receives the process arguments and hands
        // them to the xprt runtime before any user code runs, so
        // the os module's os_argc/os_arg/os_args read the same
        // values on every backend. Declared here (not via xprt.h)
        // because generated code does not include the runtime
        // header. The entry-point parameters are named
        // _xp_entry_argc/_xp_entry_argv, never argc/argv: those
        // are ordinary XPhage identifiers, and a user local or
        // global named argv/argc must not collide with (or be
        // shadowed by) the generated parameters. cpp_reserved()
        // renames a user identifier that spells the entry names
        // themselves, so no user name can collide either way.
        hdr << "extern \"C\" void xprt_args_init(int _xp_entry_argc, char** _xp_entry_argv);\n";
        hdr << R"XP_CAPSULE_GUARD(
// -- capsule guard (Lysogen Phase 2): entering a `capsule` block
// pushes an arena; leaving it by any path (fallthrough, break,
// continue, return, exception) bulk-releases it. Aggregate
// values on this backend are C++ values freed deterministically
// at scope exit; xprt allocations made inside (closure boxes)
// are arena-backed exactly as on the native backends.
extern "C" void xprt_capsule_enter(void);
extern "C" void xprt_capsule_exit(void);
struct _xp_capsule_guard {
    _xp_capsule_guard() { xprt_capsule_enter(); }
    ~_xp_capsule_guard() { xprt_capsule_exit(); }
    _xp_capsule_guard(const _xp_capsule_guard&) = delete;
    _xp_capsule_guard& operator=(const _xp_capsule_guard&) = delete;
};
// -- finally guard: a `vortex ... finally { ... }` cleanup block
// becomes a capture-by-reference lambda held by this RAII guard
// for the whole vortex statement, so the cleanup runs on every
// exit path — fallthrough, catch, break, continue, return and
// exception unwinding — after the catch block, exactly as the
// IR/LLVM backends run their inlined copies. Sema (XP2079)
// rejects a transfer escaping the finally block, so the lambda
// never needs to override the exit already in flight. Panic
// exits the process and does not run finally, on any backend.
template <typename _XpFinallyFn>
struct _xp_finally_guard {
    _XpFinallyFn _xp_fn;
    ~_xp_finally_guard() { _xp_fn(); }
    _xp_finally_guard(const _xp_finally_guard&) = delete;
    _xp_finally_guard& operator=(const _xp_finally_guard&) = delete;
};
)XP_CAPSULE_GUARD";
        hdr << R"XP_TASK_BOX(
// -- task closure box: the C ABI of a `pulse() -> int` value crossing
// an extern "C" boundary (task_spawn / task_with_lock). The box is
// { int64 (*fn)(void* env), void* env }, refcounted like every
// closure box (xprt_env_alloc header); the env holds the
// std::function and its destructor runs when the last release
// frees it. The callee retains the box if it keeps it (spawn
// does, releasing after the task finishes). An empty closure
// becomes nullptr, which the xprt task primitives panic on by name.
#include <new>
extern "C" void* xprt_env_alloc(long long bytes);
extern "C" void* xprt_env_alloc_dtor(long long bytes, void (*dtor)(void*));
static long long _xp_task_trampoline(void* env) {
    return (*(std::function<long long()>*)env)();
}
static void _xp_task_env_dtor(void* env) {
    ((std::function<long long()>*)env)->~function();
}
void* _xp_task_box(std::function<long long()> f) {
    if (!f) return nullptr;
    void* env = xprt_env_alloc_dtor(
        (long long)sizeof(std::function<long long()>), &_xp_task_env_dtor);
    new (env) std::function<long long()>(std::move(f));
    void** box = (void**)xprt_env_alloc(16);
    box[0] = (void*)&_xp_task_trampoline;
    box[1] = env;
    return box;
}
)XP_TASK_BOX";

        // stdlib link headers (unconditional: generated Vec/Map/Set
        // code needs <algorithm> regardless of which modules are
        // ~link'd; these used to be gated on the collections link,
        // back when collections was a transpiler-emitted runtime)
        hdr << "#include <vector>\n";
        hdr << "#include <sstream>\n";
        hdr << "#include <algorithm>\n";
        if (imports_.count("net") || imports_.count("ether")) {
            hdr << "// net stdlib: XPhage source over xprt_net_* primitives in libxprt (ws2_32 added by the link step on Windows)\n";
        }
        if (imports_.count("crypt")) {
            hdr << "// crypt stdlib: XPhage source over xprt_crypt_* primitives in libxprt (OpenSSL EVP loaded at runtime, no -lssl/-lcrypto link)\n";
        }
        hdr << "\n";

        // ── Stdlib runtime implementations ────────────────────
        // Real C++ bodies for the highest-value subset of each
        // resolved stdlib module's declared functions. Anything not
        // covered here still gets a clean forward declaration (see
        // the "Forward declarations" section below) so it links
        // against a future runtime addition rather than silently
        // doing nothing — calling an unimplemented stdlib function
        // today is a linker error, not a wrong answer.
        // (The io module is written in XPhage now -- library/io/io.xh
        // over extern "C" primitives in xprt -- so there is no io
        // runtime block here any more, exactly as for string/math.
        // Seeding/emitting its names here as well made programs that
        // never ~link "io" link against this block instead of
        // failing analysis.)
        // (The collections module is written in XPhage now --
        // library/collections/collections.xh, generic helpers over
        // the builtin Vec/Map/Set types -- so there is no collections
        // runtime block here any more, exactly as for io/string/math.
        // The Phase-1-5 string-handle runtime that used to be emitted
        // here is gone; its names are no longer declared anywhere.)
        hdr << "\n";

        hdr << xp_containers_preamble() << "\n";

        // Flux<T> runtime (Phase 2)
        hdr << "// ── Flux<T> reactive state ─────────────────\n";
        hdr << "template<typename T>\nclass Flux {\n"
            << "public:\n"
            << "  T value;\n"
            << "  std::vector<std::function<void(const T&)>> observers;\n"
            << "  Flux() = default;\n"
            << "  explicit Flux(T v) : value(std::move(v)) {}\n"
            << "  Flux& operator=(T v) { value = std::move(v); notify(); return *this; }\n"
            << "  operator const T&() const { return value; }\n"
            << "  void subscribe(std::function<void(const T&)> cb) { observers.push_back(cb); }\n"
            << "  void notify() { for(auto& cb: observers) cb(value); }\n"
            << "  bool operator==(const T& o) const { return value == o; }\n"
            << "  bool operator!=(const T& o) const { return value != o; }\n"
            << "  friend bool operator==(const T& o,const Flux& f){return f.value==o;}\n"
            << "  friend std::ostream& operator<<(std::ostream& os,const Flux& f){return os<<f.value;}\n"
            << "};\n\n";

        // EventBus runtime (Phase 2)
        hdr << "// ── EventBus emit/absorb ──────────────────────\n";
        hdr << "class EventBus {\n"
            << "public:\n"
            << "  using Handler = std::function<void(const std::unordered_map<std::string,std::string>&)>;\n"
            << "  static EventBus& global() { static EventBus eb; return eb; }\n"
            << "  void emit(const std::string& e, std::unordered_map<std::string,std::string> d={})\n"
            << "    { auto it=handlers.find(e); if(it!=handlers.end()) for(auto& h:it->second) h(d); }\n"
            << "  void on(const std::string& e, Handler h) { handlers[e].push_back(h); }\n"
            << "private:\n"
            << "  std::unordered_map<std::string,std::vector<Handler>> handlers;\n"
            << "};\n\n"
            << "// ── F-string expression helper ────────────────\n"
            << "inline std::string _xp_utf8(char32_t c);  // defined with the other char helpers below\n"
            << "template<typename T>\n"
            << "static std::string _xp_to_str_(T&& v) {\n"
            << "    using _DT = std::decay_t<T>;\n"
            << "    std::ostringstream _s;\n"
            << "    if constexpr (std::is_same_v<_DT, bool>) {\n"
            << "        _s << (v ? \"true\" : \"false\");\n"
            << "    } else if constexpr (std::is_same_v<_DT, char32_t>) {\n"
            << "        _s << _xp_utf8(v);\n"
            << "    } else if constexpr (std::is_integral_v<_DT> && sizeof(_DT) == 1) {\n"
            << "        _s << (int)v;\n"
            << "    } else { _s << v; }\n"
            << "    return _s.str();\n"
            << "}\n\n"
            << "// -- panic: print `panic: <msg>` to stderr and exit with status 101. Always\n"
            << "// available (no ~link). Used by unwrap/expect in the core module.\n"
            << "[[noreturn]] static void panic(const std::string& msg) { std::cerr << \"panic: \" << msg << std::endl; std::exit(101); }\n\n"
            << "// -- beam shows a bool as true/false (language book), never 1/0.\n"
            << "inline const char* _xp_show(bool b) { return b ? \"true\" : \"false\"; }\n"
            << "template <class T> inline const T& _xp_show(const T& v) { return v; }\n\n"
            << "\n"
            << "// -- sized numeric helpers (see compiler/xphage_sema/include/numeric_types.hpp) --\n"
            << "#include <cstdint>\n"
            << "#include <cmath>\n"
            << "#include <limits>\n"
            << "#include <type_traits>\n"
            << "// float -> integer: truncate toward zero, saturate at the type's range, NaN -> 0\n"
            << "template <class T> inline T _xp_f2i(double v) {\n"
            << "    if (v != v) return 0;\n"
            << "    constexpr double lo = (double)std::numeric_limits<T>::min();\n"
            << "    constexpr double hi = (double)std::numeric_limits<T>::max();\n"
            << "    if (v <= lo) return std::numeric_limits<T>::min();\n"
            << "    if (v >= hi) return std::numeric_limits<T>::max();\n"
            << "    return static_cast<T>(v);\n"
            << "}\n"
            << "// integer division/remainder by zero panics (exit 101) on every backend;\n"
            << "// INT_MIN / -1 panics as division overflow instead of trapping (SIGFPE).\n"
            << "// Float division keeps IEEE semantics (inf/NaN), as on LLVM/native.\n"
            << "template <class T> inline T _xp_idiv(T a, T b) {\n"
            << "    if (b == T(0)) panic(\"division by zero\");\n"
            << "    if constexpr (std::is_signed_v<T>)\n"
            << "        if (a == std::numeric_limits<T>::min() && b == T(-1)) panic(\"division overflow\");\n"
            << "    return static_cast<T>(a / b);\n"
            << "}\n"
            << "template <class T> inline T _xp_imod(T a, T b) {\n"
            << "    if (b == T(0)) panic(\"division by zero\");\n"
            << "    if constexpr (std::is_signed_v<T>)\n"
            << "        if (a == std::numeric_limits<T>::min() && b == T(-1)) panic(\"division overflow\");\n"
            << "    return static_cast<T>(a % b);\n"
            << "}\n"
            << "template <class A, class B> inline auto _xp_div(A a, B b) {\n"
            << "    if constexpr (std::is_floating_point_v<A> || std::is_floating_point_v<B>) return a / b;\n"
            << "    else return _xp_idiv<decltype(a / b)>(a, b);\n"
            << "}\n"
            << "template <class A, class B> inline auto _xp_mod(A a, B b) {\n"
            << "    if constexpr (std::is_floating_point_v<A> || std::is_floating_point_v<B>) return std::fmod(a, b);\n"
            << "    else return _xp_imod<decltype(a % b)>(a, b);\n"
            << "}\n"
            << "// shifts mask the count to the type's width; << goes through the unsigned type (no UB)\n"
            << "template <class T> inline T _xp_shl(T a, long long n) {\n"
            << "    using U = std::make_unsigned_t<T>;\n"
            << "    return static_cast<T>(static_cast<U>(static_cast<U>(a) << (n & (long long)(sizeof(T) * 8 - 1))));\n"
            << "}\n"
            << "template <class T> inline T _xp_shr(T a, long long n) {\n"
            << "    return static_cast<T>(a >> (n & (long long)(sizeof(T) * 8 - 1)));\n"
            << "}\n"
            << "// 8-bit integers are numbers, not characters, when shown\n"
            << "inline int _xp_show(int8_t v)  { return v; }\n"
            << "inline int _xp_show(uint8_t v) { return v; }\n"
            << "\n"
            << "";
        hdr << xp_extended_numeric_preamble() << "\n";
        hdr << "// -- char (a Unicode scalar value) and the str primitives -------------------\n"
            << "inline void _xp_utf8_append(std::string& s, uint32_t cp) {\n"
            << "    if (cp < 0x80) s += (char)cp;\n"
            << "    else if (cp < 0x800)   { s += (char)(0xC0 | (cp >> 6));  s += (char)(0x80 | (cp & 0x3F)); }\n"
            << "    else if (cp < 0x10000) { s += (char)(0xE0 | (cp >> 12)); s += (char)(0x80 | ((cp >> 6) & 0x3F)); s += (char)(0x80 | (cp & 0x3F)); }\n"
            << "    else { s += (char)(0xF0 | (cp >> 18)); s += (char)(0x80 | ((cp >> 12) & 0x3F)); s += (char)(0x80 | ((cp >> 6) & 0x3F)); s += (char)(0x80 | (cp & 0x3F)); }\n"
            << "}\n"
            << "inline std::string _xp_utf8(char32_t c) { std::string s; _xp_utf8_append(s, (uint32_t)c); return s; }\n"
            << "inline std::string _xp_show(char32_t v) { return _xp_utf8(v); }\n"
            << "// integer -> char: anything that is not a Unicode scalar value becomes U+FFFD\n"
            << "inline char32_t _xp_to_char(uint64_t v) {\n"
            << "    if (v > 0x10FFFF || (v >= 0xD800 && v <= 0xDFFF)) return 0xFFFD;\n"
            << "    return (char32_t)v;\n"
            << "}\n"
            << "[[noreturn]] inline void _xp_str_oob(const char* what, long long i, size_t n) {\n"
            << "    std::cerr << \"panic: str.\" << what << \": index \" << i << \" out of range (len \" << n << \")\" << std::endl;\n"
            << "    std::exit(101);\n"
            << "}\n"
            << "// length in bytes of the UTF-8 sequence that starts with byte b (1 for an invalid lead byte)\n"
            << "inline int _xp_utf8_len(unsigned char b) { return b < 0x80 ? 1 : (b >> 5) == 6 ? 2 : (b >> 4) == 14 ? 3 : (b >> 3) == 30 ? 4 : 1; }\n"
            << "inline long long xp_str_len(const std::string& s) { return (long long)s.size(); }\n"
            << "inline uint8_t xp_str_byte_at(const std::string& s, long long i) {\n"
            << "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"byte_at\", i, s.size());\n"
            << "    return (uint8_t)s[(size_t)i];\n"
            << "}\n"
            << "inline long long xp_str_char_len_at(const std::string& s, long long i) {\n"
            << "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"char_len_at\", i, s.size());\n"
            << "    int n = _xp_utf8_len((unsigned char)s[(size_t)i]);\n"
            << "    return (size_t)i + n <= s.size() ? n : 1;\n"
            << "}\n"
            << "inline char32_t xp_str_char_at(const std::string& s, long long i) {\n"
            << "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"char_at\", i, s.size());\n"
            << "    unsigned char b0 = (unsigned char)s[(size_t)i];\n"
            << "    int n = _xp_utf8_len(b0);\n"
            << "    if (n == 1) return b0 < 0x80 ? (char32_t)b0 : (char32_t)0xFFFD;\n"
            << "    if ((size_t)i + n > s.size()) return 0xFFFD;\n"
            << "    uint32_t cp = n == 2 ? (b0 & 0x1F) : n == 3 ? (b0 & 0x0F) : (b0 & 0x07);\n"
            << "    for (int k = 1; k < n; k++) {\n"
            << "        unsigned char c = (unsigned char)s[(size_t)i + k];\n"
            << "        if ((c & 0xC0) != 0x80) return 0xFFFD;\n"
            << "        cp = (cp << 6) | (c & 0x3F);\n"
            << "    }\n"
            << "    static const uint32_t kMin[5] = {0, 0, 0x80, 0x800, 0x10000};\n"
            << "    if (cp < kMin[n] || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return 0xFFFD;\n"
            << "    return (char32_t)cp;\n"
            << "}\n"
            << "inline std::string xp_str_slice(const std::string& s, long long a, long long b) {\n"
            << "    if (a < 0 || b < a || (size_t)b > s.size()) _xp_str_oob(\"slice\", a < 0 || b < a ? a : b, s.size());\n"
            << "    return s.substr((size_t)a, (size_t)(b - a));\n"
            << "}\n"
            << "\n"
            << "\n"
            << "\n";

        // Global variables section
        std::ostringstream globals;
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::GlobalDecl) {
                globals << "static std::string " << cpp_name(n->value) << " = "
                        << emit_expr(n->children.empty() ? nullptr : n->children[0])
                        << ";\n";
            }
            if (n->kind == NodeKind::ConstDecl) {
                std::string cname = cpp_name(n->value);
                globals << "#ifdef " << cname << "\n#undef " << cname << "\n#endif\n";
                globals << "static " << emit_const_decl(*n) << "\n";
                if (!n->extra.empty()) var_types_[n->value] = strip_ownership(n->extra);
            }
            if (is_top_level_global_shadow(n)) {
                globals << "static " << cpp_type(n->extra) << " " << cpp_name(n->value);
                if (!n->children.empty() && n->children[0])
                    globals << " = " << emit_expr(n->children[0]);
                globals << ";\n";
                var_types_[n->value] = strip_ownership(n->extra);
            }
            // FluxDecl is deferred (see below): an aggregate flux
            // (`flux items: Vec<int> = spawn Vec<int> {}` or a forge
            // value) needs the forge/container types and pulse
            // forward declarations emitted first — emitting it here,
            // before the Types section, produced "‘Bag’ was not
            // declared" and a capture-default lambda at file scope.
            // `atom NAME: type = literal` at module/top level (not
            // inside any function) is a module-level constant — e.g.
            // the stdlib's `atom PI: float = 3.14159...` in math.xh.
            // This must become a real file-scope C++ constant using
            // its declared type, not the GlobalDecl path's hardcoded
            // std::string, and not a local variable inside whatever
            // function happens to be emitted (which is what would
            // otherwise happen, since plain `atom` is normally a
            // local-variable construct).
            //
            // Critical guard: only pure-literal initializers qualify.
            // `atom result = add(mul(6,7), 0)` calls user functions
            // that are only visible inside main() — SectionDetector
            // classifies that as Execution (so it's emitted inside
            // top_stmts further below), and it must NOT also be
            // emitted here as a global, or the global initializer
            // runs before any function is in scope (in the case of
            // forward-referenced functions) and we'd get a duplicate
            // declaration besides.
            if (is_top_level_const_atom(n)) {
                std::string type = n->extra.empty() ? "auto" : cpp_type(n->extra);
                std::string cname = cpp_name(n->value);
                // Defend against a name collision with a C/C++
                // standard-library macro (NAN, INF/HUGE_VAL-style
                // macros, EOF, errno, etc.) — these are textual
                // substitutions that happen before the compiler ever
                // sees our identifier, so even a perfectly legal
                // name like the stdlib's `atom NAN: float = ...`
                // would otherwise expand into nonsense. #undef-ing
                // any same-named macro immediately before our
                // declaration is safe: it only affects this
                // translation unit, after all real engine headers
                // have already been included.
                globals << "#ifdef " << cname << "\n";
                globals << "#undef " << cname << "\n";
                globals << "#endif\n";
                globals << "static const " << type << " " << cname;
                if (!n->children.empty() && n->children[0])
                    globals << " = " << emit_expr(n->children[0]);
                globals << ";\n";
            }
        }
        // NetBSD/DragonFly <stdio.h> (pulled in by <iostream>)
        // defines stdin/stdout/stderr as macros ((&__sF[0]) and
        // friends). Those are ordinary XPhage identifiers -- the
        // process module's ProcResult has stdout/stderr fields --
        // so the macro would rewrite field declarations and
        // spawn initialisers into syntax errors on those
        // platforms. Generated code never uses the C streams
        // (std::cout/std::cerr only), so undef them after every
        // preamble include, before any user name is emitted.
        hdr << "#undef stdin\n#undef stdout\n#undef stderr\n\n";
        if (globals.str().size() > 0) {
            hdr << "// ── Global variables ─────────────────────────\n";
            hdr << globals.str() << "\n";
        }

        // ── Types (forge/nexus/realm/enum) FIRST — must exist before
        // any forward declaration / pulse signature references them ──
        std::ostringstream types_sec;
        // Forward-declare every top-level forge/enum first. A forge's
        // member-function DECLARATIONS (generated from its impl blocks) can
        // name a type defined later in the file — e.g. `Result__int__str
        // withdraw(...)` where the monomorphized enum is emitted after the
        // struct. A declaration only needs the name, not the definition, so
        // this removes the ordering constraint entirely (the definitions
        // stay in source order; anything that needs a COMPLETE type is a
        // by-value field, which the monomorphizer already emits in
        // dependency order).
        {
            std::ostringstream fwd;
            for (auto& n : prog) {
                if (!n || n->value.empty()) continue;
                if (n->kind == NodeKind::ForgeDecl || n->kind == NodeKind::EnumDecl)
                    fwd << "struct " << cpp_name(n->value) << ";\n";
            }
            if (fwd.str().size() > 0) types_sec << fwd.str() << "\n";
        }
        {
            // Flux globals are DEFINED after the Types section
            // (their initializers may need forge types / pulse
            // signatures), but a forge field default may name one
            // — `f: pulse(int) -> int = |x| x + counter` resolves
            // the live global inside the closure — so declare them
            // here, after the forge forward declarations their
            // Flux<T> type may name. The definition below therefore
            // has external linkage (no `static`).
            std::ostringstream flux_fwd;
            for (auto& n : prog) {
                if (!n || n->kind != NodeKind::FluxDecl) continue;
                flux_fwd << emit_flux_extern_decl(*n);
            }
            if (flux_fwd.str().size() > 0) types_sec << flux_fwd.str() << "\n";
        }
        {
            // Extern (FFI) declarations BEFORE type definitions:
            // realm pulse bodies are emitted with the types and
            // may call externs (stdlib sqrt/log/... from a
            // file-scope realm main), so the declarations must
            // precede them. Signatures name scalar/str types or
            // forward-declared forges, which a declaration needs
            // only by name.
            std::ostringstream extern_fwd;
            for (auto& n : prog) {
                if (!n) continue;
                if (n->kind == NodeKind::ExternDecl) {
                    extern_fwd << emit_extern(*n) << "\n";
                } else if (n->kind == NodeKind::Block && is_extern_block(*n)) {
                    for (auto& c : n->children) {
                        if (c && c->kind == NodeKind::ExternDecl)
                            extern_fwd << emit_extern(*c) << "\n";
                    }
                }
            }
            if (extern_fwd.str().size() > 0)
                types_sec << extern_fwd.str() << "\n";
        }
        {
            // Definitions in DEPENDENCY order, not raw source order.
            // The forward declarations above only remove the ordering
            // constraint for DECLARATIONS naming a type (the case the
            // comment there describes); a by-value FIELD still needs the
            // field type's complete definition first, and source order
            // does not guarantee that — `forge WithLvl { lvl: Level }`
            // written before `enum Level` failed with "'Level' was not
            // declared" / incomplete-type errors even though the same
            // program in the other order compiled. Stable topological
            // emission: among declarations whose by-value dependencies
            // are all emitted, original relative order is preserved, so
            // output for programs that already worked is unchanged.
            // Nexus/realm declarations embed no by-value type and are
            // never dependency targets here; they keep their positions
            // relative to the ready set. A by-value cycle has no valid
            // order (and no finite C++ layout); any remainder is emitted
            // in source order and reported by the C++ compiler, as before.
            auto bare_type_name = [](std::string t) {
                for (;;) {
                    if (t.compare(0, 8, "mut_ref ") == 0)     t = t.substr(8);
                    else if (t.compare(0, 4, "ref ") == 0)    t = t.substr(4);
                    else if (t.compare(0, 4, "own ") == 0)    t = t.substr(4);
                    else break;
                }
                size_t lt = t.find('<');
                if (lt != std::string::npos) t = t.substr(0, lt);
                size_t cc = t.rfind("::");
                if (cc != std::string::npos) t = t.substr(cc + 2);
                while (!t.empty() && t.front() == ' ') t.erase(t.begin());
                while (!t.empty() && t.back() == ' ') t.pop_back();
                return t;
            };
            std::vector<const ASTNode*> type_nodes;
            std::unordered_set<std::string> type_names;
            for (auto& n : prog) {
                if (!n) continue;
                if (n->kind == NodeKind::ForgeDecl || n->kind == NodeKind::NexusDecl ||
                    n->kind == NodeKind::RealmDecl || n->kind == NodeKind::EnumDecl) {
                    type_nodes.push_back(n.get());
                    if ((n->kind == NodeKind::ForgeDecl || n->kind == NodeKind::EnumDecl) &&
                        !n->value.empty())
                        type_names.insert(n->value);
                }
            }
            auto deps_of = [&](const ASTNode& n) {
                std::vector<std::string> deps;
                // Scan the whole type string for declared type names:
                // a field `pulse(Foo) -> Foo` or `Vec<Foo>` depends on
                // Foo just as a plain `Foo` field does.
                auto scan = [&](const std::string& t) {
                    size_t i = 0;
                    while (i < t.size()) {
                        if (!(std::isalnum((unsigned char)t[i]) || t[i] == '_')) { i++; continue; }
                        size_t j = i;
                        while (j < t.size() &&
                               (std::isalnum((unsigned char)t[j]) || t[j] == '_')) j++;
                        std::string w = t.substr(i, j - i);
                        if (w != n.value && type_names.count(w)) deps.push_back(w);
                        i = j;
                    }
                };
                if (n.kind == NodeKind::ForgeDecl) {
                    for (auto& f : n.children)
                        if (f && f->kind == NodeKind::FieldDecl) scan(f->extra);
                } else if (n.kind == NodeKind::EnumDecl) {
                    for (auto& v : n.children) {
                        if (!v || v->kind != NodeKind::EnumVariant) continue;
                        for (auto& p : v->children)
                            if (p) scan(p->extra);
                    }
                }
                return deps;
            };
            std::vector<std::vector<std::string>> deps(type_nodes.size());
            for (size_t i = 0; i < type_nodes.size(); i++) deps[i] = deps_of(*type_nodes[i]);
            std::unordered_set<std::string> emitted_names;
            std::vector<bool> done(type_nodes.size(), false);
            size_t remaining = type_nodes.size();
            while (remaining > 0) {
                bool progress = false;
                for (size_t i = 0; i < type_nodes.size(); i++) {
                    if (done[i]) continue;
                    bool ready = true;
                    for (auto& d : deps[i])
                        if (!emitted_names.count(d)) { ready = false; break; }
                    if (!ready) continue;
                    types_sec << emit_node(*type_nodes[i]) << "\n";
                    done[i] = true;
                    if (!type_nodes[i]->value.empty()) emitted_names.insert(type_nodes[i]->value);
                    remaining--;
                    progress = true;
                }
                if (!progress) { // by-value cycle: source order, as before
                    for (size_t i = 0; i < type_nodes.size(); i++) {
                        if (done[i]) continue;
                        types_sec << emit_node(*type_nodes[i]) << "\n";
                        done[i] = true;
                        remaining--;
                    }
                }
            }
        }
        if (types_sec.str().size() > 0) {
            hdr << "// ── Types ────────────────────────────────────\n";
            hdr << types_sec.str() << "\n";
        }

        // ── use Realm::member directives (after types defined) ───
        std::ostringstream uses_sec;
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::UseDecl) {
                uses_sec << emit_use(*n) << "\n";
            }
        }
        if (uses_sec.str().size() > 0) {
            hdr << "// ── Using directives ──────────────────────────\n";
            hdr << uses_sec.str() << "\n";
        }

        // Extern (FFI) declarations were emitted with the types
        // above (before realm pulse bodies that may call them).

        // ── Forward declarations AFTER types ──────────────────
        // Pulses WITH a body get a forward decl here too (the
        // actual definition appears later, in `body`). Pulses
        // WITHOUT a body — the normal shape for every stdlib .xh
        // module's function signatures (e.g. `pulse sqrt(x: float)
        // -> float` with no `{ }`) — also need a declaration here,
        // since no definition will ever appear in this translation
        // unit; the real implementation is expected to be supplied
        // by a separately-compiled runtime object that gets linked
        // in (see runtime/<module>_runtime.cpp for stdlib modules).
        bool has_forward = false;
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl) {
                if (!n->value.empty() && n->value != "main") {
                    // Functions already supplied by a stdlib runtime
                    // block (e.g. io's io_read/print/...) live
                    // in their own namespace and are already declared
                    // there — a second, bare global-scope declaration
                    // here would either collide with a real C/C++
                    // standard-library symbol of the same name, or
                    // just be redundant.
                    if (!has_forward) { hdr << "// ── Forward declarations ─────────────────\n"; has_forward = true; }
                    hdr << emit_pulse_signature(*n) << ";\n";
                }
            }
        }
        if (has_forward) hdr << "\n";

        // Deferred flux globals: types and pulse signatures now
        // exist, so aggregate/computed initializers compile. Pulse
        // bodies (below) see the declarations. No `static`: the
        // extern forward declaration in the Types section (which
        // lets forge field defaults name the live global) fixes
        // external linkage for the definition.
        {
            std::ostringstream flux_sec;
            for (auto& n : prog) {
                if (!n || n->kind != NodeKind::FluxDecl) continue;
                global_scope_ = true;
                flux_sec << emit_flux_decl(*n) << "\n";
                global_scope_ = false;
                if (!n->extra.empty())
                    var_types_[n->value] = strip_ownership(n->extra);
            }
            if (flux_sec.str().size() > 0)
                hdr << "// ── Flux globals ─────────────────────────────\n"
                    << flux_sec.str() << "\n";
        }

        // Main body — ONLY declarations (pulses, impls, absorbs)
        // Regular statements are collected into main() below
        std::ostringstream body;
        bool has_main_pulse = false;
        for (auto& n : prog) {
            if (!n) continue;
            // Skip already-emitted sections
            if (n->kind == NodeKind::GlobalDecl || n->kind == NodeKind::FluxDecl ||
                n->kind == NodeKind::ConstDecl ||
                n->kind == NodeKind::ForgeDecl  || n->kind == NodeKind::NexusDecl ||
                n->kind == NodeKind::RealmDecl  || n->kind == NodeKind::UseDecl   ||
                n->kind == NodeKind::EnumDecl   ||
                n->kind == NodeKind::LinkStmt   || n->kind == NodeKind::ExternDecl)  continue;
            if (n->kind == NodeKind::Block && is_extern_block(*n)) continue;
            if (is_top_level_const_atom(n) || is_top_level_global_shadow(n)) continue;

            if ((n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl)) {
                if (n->value == "main") has_main_pulse = true;
                // Only emit pulses WITH a body (signature-only handled above)
                bool _has_body = false;
                for (auto& _c : n->children)
                    if (_c && _c->kind == NodeKind::Block) { _has_body = true; break; }
                if (_has_body) { emit_line_directive(body, *n); body << emit_node(*n) << "\n"; }
                continue;
            }
            if (n->kind == NodeKind::ImplDecl) {
                emit_line_directive(body, *n);
                body << emit_node(*n) << "\n";
                continue;
            }
            if (n->kind == NodeKind::AbsorbStmt) {
                emit_line_directive(body, *n);
                body << emit_absorb(*n) << "\n";
                continue;
            }
            // All other top-level nodes (BeamStmt, IfStmt, ForStmt,
            // AtomDecl, ShadowDecl, ProbeStmt, EmitStmt, ExprStmt …)
            // go into main() — do NOT emit here at global scope
        }

        // Wrap all non-declaration top-level statements in main()
        // Always emit a valid main() even if empty — an empty .xp/.xp0
        // file (or one containing only declarations) must still link.
        if (!has_main_pulse) {
            std::ostringstream top_stmts;
            for (auto& n : prog) {
                if (!n) continue;
                // Skip declaration-level nodes
                if (n->kind == NodeKind::GlobalDecl  || n->kind == NodeKind::FluxDecl    ||
                    n->kind == NodeKind::ConstDecl   ||
                    n->kind == NodeKind::ForgeDecl   || n->kind == NodeKind::NexusDecl   ||
                    n->kind == NodeKind::RealmDecl   || n->kind == NodeKind::UseDecl     ||
                    n->kind == NodeKind::EnumDecl    ||
                    n->kind == NodeKind::LinkStmt     || n->kind == NodeKind::PulseDecl   ||
                    n->kind == NodeKind::AsyncPulseDecl || n->kind == NodeKind::ImplDecl  ||
                    n->kind == NodeKind::AbsorbStmt  || n->kind == NodeKind::ExternDecl)  continue;
                if (n->kind == NodeKind::Block && is_extern_block(*n)) continue;
                if (is_top_level_const_atom(n) || is_top_level_global_shadow(n)) continue;
                emit_line_directive(top_stmts, *n);
                top_stmts << "    " << emit_stmt(*n) << "\n";
            }
            hdr << "int main(int _xp_entry_argc, char** _xp_entry_argv) {\n";
            hdr << "    xprt_args_init(_xp_entry_argc, _xp_entry_argv);\n";
            hdr << top_stmts.str();
            hdr << "    return 0;\n}\n\n";
        }

        return hdr.str() + body.str();
    }

    // Declared XPhage type string for a local variable, keyed by its
    // (un-mangled) source name — e.g. "Vec<int>", "Map<str, int>".
    // Populated in emit_var_decl (from an explicit annotation, or —
    // matching ir_lower.cpp's IRBuilder::var_types fallback exactly —
    // from a SpawnExpr initializer's own type when there's no
    // annotation). Currently only consulted for the Vec/Map/Set
    // method-call dispatch in the CallExpr case below; not a general
    // type-inference facility the way XIL's reg_types_ is.
    // Strips a leading ownership/borrow qualifier ("own ", "ref ",
    // "mut_ref ") from an XPhage type string, leaving the underlying
    // type ("mut_ref Vec<int>" -> "Vec<int>"). The parser folds these
    // qualifiers into the type string, but they change only HOW a value
    // is passed (cpp_type turns them into const&/&), not WHAT it is; the
    // Vec/Map/Set method-dispatch check must classify by the underlying
    // type, so var_types_ always stores the stripped form.
    std::string ASTTranspiler::strip_ownership(std::string t) {
        for (;;) {
            if (t.compare(0, 4, "own ") == 0)          t = t.substr(4);
            else if (t.compare(0, 4, "ref ") == 0)     t = t.substr(4);
            else if (t.compare(0, 8, "mut_ref ") == 0) t = t.substr(8);
            else break;
        }
        return t;
    }

    bool ASTTranspiler::is_flux_ref(const ASTNode& n) {
        if (n.kind == NodeKind::PathExpr) return flux_vars_.count(n.value) > 0;
        if (n.kind != NodeKind::Identifier) return false;
        // A name bound by an enclosing local/parameter (empty
        // rename) or by a closure environment slot is NOT the flux
        // global, even when it shares the global's name — appending
        // `.value` to a snapshot env slot (or a plain local) is a
        // raw C++ error. The one exception is a local `flux`
        // declaration, registered with an identity rename (see
        // emit_stmt's FluxDecl case): that really is Flux<T>
        // storage and does need `.value`.
        for (size_t i = rename_scopes_.size(); i-- > 0;) {
            auto it = rename_scopes_[i].find(n.value);
            if (it != rename_scopes_[i].end())
                return it->second == cpp_name(n.value) &&
                       flux_vars_.count(n.value) > 0;
        }
        std::string q;
        for (auto& r : realm_stack_) q += r + "::";
        if (!q.empty() && flux_vars_.count(q + n.value)) return true;
        return flux_vars_.count(n.value) > 0;
    }

    // Receiver text for a method/field/index base: flux globals
    // dereference to their stored value.
    std::string ASTTranspiler::recv_expr(const ASTNode& n) {
        std::string e = emit_expr_node(n);
        return is_flux_ref(n) ? e + ".value" : e;
    }

    std::string ASTTranspiler::ident_cpp(const std::string& name) {
        for (size_t i = rename_scopes_.size(); i-- > 0;) {
            auto it = rename_scopes_[i].find(name);
            if (it != rename_scopes_[i].end())
                return it->second.empty() ? cpp_name(name) : it->second;
        }
        return cpp_name(name);
    }

    void ASTTranspiler::rename_shadow(const std::string& name) {
        if (!rename_scopes_.empty() && !name.empty())
            rename_scopes_.back()[name] = "";
    }

    // True when `name` is bound by an enclosing local, parameter,
    // or closure environment slot at this emission point.
    bool ASTTranspiler::is_locally_bound(const std::string& name) {
        for (auto& scope : rename_scopes_)
            if (scope.count(name)) return true;
        return false;
    }

    // Declared type of the module-level global `name` visible here
    // (realm-qualified first, then the bare alias), or "" when no
    // such global exists. `found` distinguishes a global whose
    // recorded type is empty from no global at all.
    std::string ASTTranspiler::global_type_of(const std::string& name, bool* found) {
        std::string q;
        for (auto& r : realm_stack_) q += r + "::";
        if (!q.empty()) {
            auto it = global_types_.find(q + name);
            if (it != global_types_.end()) {
                if (found) *found = true;
                return it->second;
            }
        }
        auto it = global_types_.find(name);
        if (found) *found = it != global_types_.end();
        return it != global_types_.end() ? it->second : std::string();
    }

    // Globals (flux or otherwise) are LIVE inside closures, not
    // snapshot captures: they already have file/namespace-scope
    // storage every copy of the closure can reach, matching the IR
    // backends and the shared-global task semantics. Sema may still
    // list a global in a lambda's captures; the LambdaExpr emitter
    // drops those entries instead of building an env slot for them
    // (an env slot also broke flux, whose `.value` dereference then
    // landed on the snapshot). A local/parameter/outer capture of
    // the same name is a real capture and is kept.
    bool ASTTranspiler::is_live_global(const std::string& name) {
        if (is_locally_bound(name)) return false;
        bool found = false;
        global_type_of(name, &found);
        return found;
    }

    // Resolves an arbitrary expression node's XPhage-level type
    // string, recursing through MemberExpr chains — the AST-backend
    // counterpart of ir_lower.cpp's free-function resolve_expr_type
    // (see its own extensive comment there for the full rationale;
    // kept as a member here, rather than a free function, only
    // because it needs var_types_/struct_fields_, both members of
    // this class). Handles Identifier (var_types_ lookup), SpawnExpr
    // (its own value), and MemberExpr (resolve the object recursively,
    // then look up "ObjType::field" in struct_fields_) — this is what
    // makes `b.items.push(x)` resolvable, not just `atom v = spawn
    // Vec<int> {}; v.push(x)`.
    std::string ASTTranspiler::resolve_var_type(const ASTNode& n) {
        if (n.kind == NodeKind::Identifier) {
            if (auto it = n.attrs.find("pulse_value"); it != n.attrs.end())
                return it->second;
            auto it = var_types_.find(n.value);
            if (it != var_types_.end()) return it->second;
            std::string q;
            for (auto& r : realm_stack_) q += r + "::";
            if (!q.empty()) {
                auto git = global_types_.find(q + n.value);
                if (git != global_types_.end()) return git->second;
            }
            auto git = global_types_.find(n.value);
            return git != global_types_.end() ? git->second : std::string();
        }
        if (n.kind == NodeKind::PathExpr) {
            if (auto it = n.attrs.find("pulse_value"); it != n.attrs.end())
                return it->second;
            auto git = global_types_.find(n.value);
            return git != global_types_.end() ? git->second : std::string();
        }
        if (n.kind == NodeKind::LambdaExpr) {
            auto it = n.attrs.find("fn_type");
            return it != n.attrs.end() ? it->second : std::string();
        }
        if (n.kind == NodeKind::SpawnExpr) return n.value;
        if (n.kind == NodeKind::IndexExpr && !n.children.empty() && n.children[0]) {
            std::string rt = resolve_var_type(*n.children[0]);
            auto args = coll_args(rt);
            if (rt.compare(0, 4, "Vec<") == 0 && args.size() == 1) return args[0];
            return "";
        }
        if (n.kind == NodeKind::CallExpr) return init_type_of(n);
        if (n.kind == NodeKind::TupleExpr) return init_type_of(n);
        if (n.kind == NodeKind::MemberExpr && !n.children.empty() && n.children[0]) {
            std::string obj_type = resolve_var_type(*n.children[0]);
            if (obj_type.empty()) return "";
            bool is_index = !n.value.empty() &&
                std::all_of(n.value.begin(), n.value.end(),
                            [](unsigned char c) { return std::isdigit(c); });
            if (is_index) {
                std::string t = strip_ownership(obj_type);
                if (t.size() >= 2 && t.front() == '(' && t.back() == ')') {
                    auto elems = fntype::split_top_level(t.substr(1, t.size() - 2));
                    size_t idx = (size_t)std::stoul(n.value);
                    if (idx < elems.size()) return elems[idx];
                }
                return "";
            }
            std::string full = strip_ownership(obj_type);
            size_t lt = full.find('<');
            if (lt != std::string::npos) full = full.substr(0, lt);
            auto it = struct_fields_.find(full + "::" + n.value);
            if (it == struct_fields_.end()) {
                size_t cc = full.rfind("::");
                std::string bare = cc == std::string::npos ? full
                                                           : full.substr(cc + 2);
                it = struct_fields_.find(bare + "::" + n.value);
            }
            return it != struct_fields_.end() ? strip_ownership(it->second) : std::string();
        }
        return "";
    }

    // XPhage type of an initializer expression when it can be read off a
    // declared signature: `f(...)` is f's return type; `f(...)?` is the
    // Ok/Some payload type of f's (Result-like/Option-like) return enum.
    // Empty when unknown.
    std::string ASTTranspiler::init_type_of(const ASTNode& e) {
        // A tuple literal's type string, built from its elements:
        // without it `atom pair = (xs, 7)` registered no type for
        // pair, so a method call on a Vec element (`pair.0.len()`)
        // fell through to raw `.len()` emission on the std::vector.
        // Mirrors ir_lower's resolve_expr_type TupleExpr case.
        if (e.kind == NodeKind::TupleExpr) {
            std::string out = "(";
            for (size_t i = 0; i < e.children.size(); i++) {
                if (!e.children[i]) return std::string();
                std::string et = init_type_of(*e.children[i]);
                if (et.empty()) et = resolve_var_type(*e.children[i]);
                if (et.empty()) return std::string();
                if (i) out += ", ";
                out += strip_ownership(et);
            }
            return out + ")";
        }
        if (e.kind == NodeKind::IntLit) return "int";
        if (e.kind == NodeKind::FloatLit) return "float";
        if (e.kind == NodeKind::BoolLit) return "bool";
        if (e.kind == NodeKind::CharLit) return "char";
        if (e.kind == NodeKind::StringLit || e.kind == NodeKind::FStringLit)
            return "str";
        if (e.kind == NodeKind::SpawnExpr) return e.value;
        if (e.kind == NodeKind::LambdaExpr) {
            auto it = e.attrs.find("fn_type");
            return it != e.attrs.end() ? it->second : std::string();
        }
        if (e.kind == NodeKind::MemberExpr || e.kind == NodeKind::IndexExpr)
            return resolve_var_type(e);
        if (e.kind == NodeKind::CallExpr && !e.children.empty() && e.children[0]) {
            // Call through a closure value returns its return type.
            std::string ct = resolve_var_type(*e.children[0]);
            std::vector<std::string> ps;
            std::string r;
            if (fntype::split_fn_type(ct, ps, r)) return r;
        }
        // A plain variable copy keeps the source variable's tracked
        // type (`atom ks2 = ks` must stay a Vec for later calls).
        if (e.kind == NodeKind::Identifier) {
            if (auto it = e.attrs.find("pulse_value"); it != e.attrs.end())
                return it->second;
            auto it = var_types_.find(e.value);
            return it != var_types_.end() ? it->second : std::string();
        }
        if (e.kind == NodeKind::CallExpr && !e.children.empty() && e.children[0] &&
            e.children[0]->kind == NodeKind::Identifier) {
            auto it = fn_ret_xp_.find(e.children[0]->value);
            return it != fn_ret_xp_.end() ? it->second : std::string();
        }
        if (e.kind == NodeKind::PropagateExpr && !e.children.empty() && e.children[0]) {
            std::string en = init_type_of(*e.children[0]);
            auto eit = enum_decls_.find(en);
            if (eit == enum_decls_.end()) return std::string();
            for (auto& v : eit->second->children) {
                if (v && v->kind == NodeKind::EnumVariant && (v->value == "Ok" || v->value == "Some") &&
                    v->children.size() == 1 && v->children[0])
                    return v->children[0]->extra;
            }
        }
        // A collection method call's result type, read off the
        // receiver's tracked type — the method-call counterpart of
        // the plain-call case above. Without it `atom ks = m.keys()`
        // registered no type for ks, and a later `ks.get(0)` fell
        // through to raw member emission on a std::vector.
        if (e.kind == NodeKind::CallExpr && e.children.size() >= 1 && e.children[0] &&
            e.children[0]->kind == NodeKind::MemberExpr &&
            !e.children[0]->children.empty() && e.children[0]->children[0]) {
            std::string rvt = resolve_var_type(*e.children[0]->children[0]);
            std::string method = e.children[0]->value;
            auto args = coll_args(rvt);
            if (rvt.compare(0, 4, "Vec<") == 0 && args.size() == 1) {
                if (method == "get" || method == "at" || method == "pop" || method == "remove_at") return args[0];
                if (method == "len" || method == "size") return "int";
                if (method == "is_empty") return "bool";
            } else if (rvt.compare(0, 4, "Map<") == 0 && args.size() == 2) {
                if (method == "get" || method == "get_or" || method == "set") return args[1];
                if (method == "has" || method == "is_empty") return "bool";
                if (method == "len" || method == "size" || method == "remove") return "int";
                if (method == "keys")   return "Vec<" + args[0] + ">";
                if (method == "values") return "Vec<" + args[1] + ">";
            } else if (rvt.compare(0, 4, "Set<") == 0 && args.size() == 1) {
                if (method == "add" || method == "has" || method == "is_empty") return "bool";
                if (method == "len" || method == "size" || method == "remove") return "int";
                if (method == "to_vec") return "Vec<" + args[0] + ">";
            }
        }
        return std::string();
    }

    // The angle-bracket arguments of a Vec<...>/Map<...>/Set<...>
    // source type string, split at top-level commas and trimmed —
    // the same bracket-depth-aware split cpp_type() performs inline.
    std::vector<std::string> ASTTranspiler::coll_args(const std::string& t) {
        size_t lt = t.find('<');
        if (lt == std::string::npos || t.empty() || t.back() != '>') return {};
        return fntype::split_top_level(t.substr(lt + 1, t.size() - lt - 2));
    }

    bool ASTTranspiler::is_float_key(const std::string& t) {
        return t == "float" || t == "double" || t == "f32";
    }

    std::string ASTTranspiler::field_name(const std::string& n) {
        return colliding_fields_.count(n) ? cpp_name(n) + "__f" : cpp_name(n);
    }

    // Mirrors SectionDetector::is_pure_literal (xphage_interface) —
    // duplicated locally rather than taking a dependency on that
    // module from here. Used to decide whether a top-level AtomDecl
    // was emitted as a global constant (and must be excluded from
    // the implicit-main body loops below) or is a non-constant
    // top-level initializer that still belongs in main().
    bool ASTTranspiler::is_pure_literal(const ASTNodePtr& expr) {
        if (!expr) return true;
        switch (expr->kind) {
            case NodeKind::IntLit: case NodeKind::FloatLit:
            case NodeKind::BoolLit: case NodeKind::StringLit:
            case NodeKind::NullLit:
                return true;
            case NodeKind::UnaryOp:
                return !expr->children.empty() && is_pure_literal(expr->children[0]);
            default:
                return false;
        }
    }

    bool ASTTranspiler::is_top_level_const_atom(const ASTNodePtr& n) {
        if (!n || n->kind != NodeKind::AtomDecl) return false;
        return n->children.empty() || is_pure_literal(n->children[0]);
    }

    // Top-level shadow with a literal scalar/str initializer is a
    // mutable file-scope global (matching sema/native/LLVM).
    bool ASTTranspiler::is_top_level_global_shadow(const ASTNodePtr& n) {
        if (!n || n->kind != NodeKind::ShadowDecl || n->extra.empty()) return false;
        std::string t = strip_ownership(n->extra);
        bool scalar = t == "int" || t == "float" || t == "bool" || t == "str" ||
                      t == "char" || t == "i8" || t == "i16" || t == "i32" ||
                      t == "i64" || t == "isize" || t == "u8" || t == "u16" ||
                      t == "u32" || t == "u64" || t == "usize" || t == "f32";
        return scalar && (n->children.empty() || is_pure_literal(n->children[0]));
    }

    // A top-level Block is an "extern wrapper" if it was produced by
    // `extern "ABI" { pulse ... pulse ... }` — i.e. every child (if
    // any) is an ExternDecl. An empty block doesn't count (it isn't
    // produced by this grammar, but treat conservatively as "not").
    bool ASTTranspiler::is_extern_block(const ASTNode& n) {
        if (n.children.empty()) return false;
        for (auto& c : n.children) {
            if (!c || c->kind != NodeKind::ExternDecl) return false;
        }
        return true;
    }

    std::string ASTTranspiler::indent(int extra) const {
        return std::string((indent_level_ + extra) * 4, ' ');
    }

    // ── C++ reserved keyword sanitizer ────────────────────────
    // XPhage allows names like `double`, `float`, `register` etc.
    // Prefix them with xp_ when emitting to C++. `abs` is not a
    // keyword but belongs here all the same: the stdlib math pulse
    // `abs(x: float) -> float` emitted as a global `double abs(double)`
    // collides with macOS libc++'s `std::abs` noexcept specification
    // (injected into the global namespace by <cstdlib>/<cmath>), so
    // every program linking math failed to compile there. Renaming
    // the generated symbol to `xp_abs` keeps the XPhage-level API
    // (`abs(-2.5)`) exactly as documented. The generated entry
    // point's parameters (_xp_entry_argc/_xp_entry_argv) are in
    // the set for the same reason: a user variable spelled that
    // way is renamed xp__xp_entry_argv, so it can never redeclare
    // or be shadowed by the parameter. An `extern "C"` pulse
    // named abs is NOT renamed (emit_extern and extern call sites
    // deliberately bypass cpp_name) — that really is libc's symbol.
    const std::unordered_set<std::string>& ASTTranspiler::cpp_reserved() {
        static std::unordered_set<std::string> s = {
            "abs", "_xp_entry_argc", "_xp_entry_argv",
            "alignas","alignof","and","and_eq","asm","auto","bitand","bitor",
            "bool","break","case","catch","char","char8_t","char16_t","char32_t",
            "class","compl","concept","const","consteval","constexpr","constinit",
            "const_cast","continue","co_await","co_return","co_yield","decltype",
            "default","delete","do","double","dynamic_cast","else","enum","explicit",
            "export","extern","false","float","for","friend","goto","if","inline",
            "int","long","mutable","namespace","new","noexcept","not","not_eq",
            "nullptr","operator","or","or_eq","private","protected","public",
            "register","reinterpret_cast","requires","return","short","signed",
            "sizeof","static","static_assert","static_cast","struct","switch",
            "template","this","thread_local","throw","true","try","typedef",
            "typeid","typename","union","unsigned","using","virtual","void",
            "volatile","wchar_t","while","xor","xor_eq"
        };
        return s;
    }

    std::string ASTTranspiler::cpp_name(const std::string& name) {
        if (cpp_reserved().count(name)) return "xp_" + name;
        return name;
    }

    // ── Type mapping ───────────────────────────────────────────
    std::string ASTTranspiler::cpp_type(const std::string& xp_type) {
        // Sized numeric types (exact width; see numeric_types.hpp). `int` stays
        // `long long` and `float` stays `double` — the legacy spellings of i64/f64.
        if (xp_type == "char")  return "char32_t";
        if (xp_type == "i8")    return "int8_t";
        if (xp_type == "i16")   return "int16_t";
        if (xp_type == "i32")   return "int32_t";
        if (xp_type == "isize") return "int64_t";
        if (xp_type == "u8")    return "uint8_t";
        if (xp_type == "u16")   return "uint16_t";
        if (xp_type == "u32")   return "uint32_t";
        if (xp_type == "u64")   return "uint64_t";
        if (xp_type == "usize") return "uint64_t";
        if (xp_type == "f32")   return "float";
        if (xp_type == "decimal") return "_xp_decimal";
        if (xp_type == "bigint")  return "_xp_bigint";
        if (xp_type == "f32x4")   return "_xp_f32x4";
        if (xp_type == "f64x2")   return "_xp_f64x2";
        if (xp_type == "i32x4")   return "_xp_i32x4";
        if (xp_type == "i64x2")   return "_xp_i64x2";
        if (xp_type == "int")   return "long long";
        if (xp_type == "float") return "double";
        if (xp_type == "bool")  return "bool";
        if (xp_type == "str")   return "std::string";
        if (xp_type == "void")  return "void";
        if (xp_type == "auto")  return "auto";
        // Ownership qualifiers wrap any composite type, closures
        // included (`ref pulse(int) -> int`).
        if (xp_type.compare(0, 8, "mut_ref ") == 0) return cpp_type(xp_type.substr(8)) + "&";
        if (xp_type.compare(0, 4, "own ") == 0)     return cpp_type(xp_type.substr(4));
        if (xp_type.compare(0, 4, "ref ") == 0)     return "const " + cpp_type(xp_type.substr(4)) + "&";
        // Function type: pulse(int, str) -> bool is a closure value,
        // std::function<bool(long long, std::string)>.
        {
            std::vector<std::string> ps;
            std::string r;
            if (fntype::split_fn_type(xp_type, ps, r)) {
                std::string out = "std::function<" + cpp_type(r) + "(";
                for (size_t i = 0; i < ps.size(); i++) {
                    if (i) out += ", ";
                    out += cpp_type(ps[i]);
                }
                return out + ")>";
            }
        }
        // Tuple type: "(T, U, ...)" — parse_type_name produces this
        // exact flat-string shape (see its own comment). Split on
        // top-level commas (bracket-depth-aware, so a nested
        // "(int, (float, float))" or "Vec<(int, str)>" element isn't
        // mis-split) and recursively map each element type, wrapping
        // the whole thing in std::tuple<...>.
        if (xp_type.size() >= 2 && xp_type.front() == '(' && xp_type.back() == ')') {
            std::vector<std::string> elems =
                fntype::split_top_level(xp_type.substr(1, xp_type.size() - 2));
            std::string out = "std::tuple<";
            for (size_t i = 0; i < elems.size(); i++) {
                if (i) out += ", ";
                std::string e = elems[i];
                while (!e.empty() && e.front() == ' ') e.erase(0, 1);
                out += cpp_type(e);
            }
            out += ">";
            return out;
        }
        // Builtin Vec<T>/Map<K,V>/Set<T> collection: same bracket-depth-
        // aware split as the tuple case above, calling cpp_type()
        // recursively for each element type — simpler here than the XIL
        // side (xil_cpp_type/xil_cpp_type_from_string) since this is a
        // real member function with no forward-declaration ordering
        // issue. `spawn Vec<int> {}` needs no further change beyond
        // this: SpawnExpr's existing emission already calls cpp_type(n.
        // value) for the type and iterates zero fields for an empty
        // spawn, so this alone is what makes `spawn Vec<int> {}` fall
        // out as `[&]{ std::vector<long long> _xp_s_{}; return _xp_s_;
        // }()` — a valid, correct empty-vector construction.
        {
            size_t lt = xp_type.find('<');
            if (lt != std::string::npos && !xp_type.empty() && xp_type.back() == '>') {
                std::string base = xp_type.substr(0, lt);
                if (base == "Vec" || base == "Map" || base == "Set") {
                    std::vector<std::string> elems = fntype::split_top_level(
                        xp_type.substr(lt + 1, xp_type.size() - lt - 2));
                    if (base == "Vec" && elems.size() == 1) {
                        return "_xp_vec<" + cpp_type(elems[0]) + ">";
                    }
                    if (base == "Set" && elems.size() == 1) {
                        return "_xp_set<" + cpp_type(elems[0]) + ">";
                    }
                    if (base == "Map" && elems.size() == 2) {
                        return "_xp_map<" + cpp_type(elems[0]) + ", " + cpp_type(elems[1]) + ">";
                    }
                    // Arity mismatch — fall through to passthrough below;
                    // downstream will surface a clearer error than guessing.
                }
            }
        }
        if (xp_type.substr(0, 4) == "own ") return cpp_type(xp_type.substr(4));
        if (xp_type.substr(0, 4) == "ref ") return "const " + cpp_type(xp_type.substr(4)) + "&";
        if (xp_type.size() > 8 && xp_type.substr(0, 8) == "mut_ref ") return cpp_type(xp_type.substr(8)) + "&";
        if (xp_type.substr(0, 1) == "*") {
            // *mut T  → T*       *const T → const T*
            if (xp_type.substr(0, 5) == "*mut ")   return cpp_type(xp_type.substr(5)) + "*";
            if (xp_type.substr(0, 7) == "*const ") return "const " + cpp_type(xp_type.substr(7)) + "*";
        }
        if (xp_type.empty()) return "auto";
        // Qualified type name (Realm::Type) — sanitize each segment
        if (xp_type.find("::") != std::string::npos) {
            std::vector<std::string> parts;
            size_t pos = 0, prev = 0;
            while ((pos = xp_type.find("::", prev)) != std::string::npos) {
                parts.push_back(xp_type.substr(prev, pos - prev));
                prev = pos + 2;
            }
            parts.push_back(xp_type.substr(prev));
            std::string out;
            for (size_t i = 0; i < parts.size(); i++) {
                if (i > 0) out += "::";
                out += cpp_name(parts[i]);
            }
            return out;
        }
        return xp_type; // user type passthrough
    }

    // ── f-string → C++ stream expression ──────────────────────
    // ── f-string interpolation: real lex→parse→emit pipeline ──
    // Each {expr} chunk is re-lexed and re-parsed as a genuine
    // XPhage expression, then emitted through the SAME emit_expr_node()
    // path as every other expression. This guarantees 100% consistency:
    // reserved-keyword sanitization, await, realm paths, bitwise ops,
    // etc. all behave identically inside and outside f-strings.
    std::string ASTTranspiler::lex_and_emit_fstr_expr(const std::string& raw_expr) {
        std::string e = raw_expr;
        while (!e.empty() && (e.front()==' '||e.front()=='\t')) e.erase(0,1);
        while (!e.empty() && (e.back()==' '||e.back()=='\t'))   e.pop_back();
        if (e.empty()) return "_xp_to_str_(\"\")";

        xphage::lexer::Lexer lex(e, "<fstring>");
        auto tokens = lex.tokenize();
        if (lex.has_errors()) {
            return "_xp_to_str_(/* f-string lex error: " + escape_str(e) + " */ 0)";
        }
        xphage::parse::Parser parser(tokens, "<fstring>");
        ASTNodePtr node = parser.parse_single_expression();

        if (parser.has_errors() || !node) {
            // Best-effort fallback: surface as a compile-visible marker
            // rather than silently mis-emitting or crashing.
            return "_xp_to_str_(/* f-string parse error: " + escape_str(e) + " */ 0)";
        }
        return "_xp_to_str_(" + emit_expr(node) + ")";
    }

    // `parts`: the pre-parsed interpolation expressions (parser's
    // attach_fstring_parts), one per `{...}` in order — used instead of
    // re-lexing the text so every annotation made by earlier passes (numeric
    // types, monomorphization, trait lowering) is seen. Empty/mismatched ->
    // the original text path.
    std::string ASTTranspiler::fstr_part(const std::string& text, const std::vector<ASTNodePtr>* parts, size_t& k) {
        if (parts && k < parts->size() && (*parts)[k])
            return "_xp_to_str_(" + emit_expr((*parts)[k++]) + ")";
        k++;
        return lex_and_emit_fstr_expr(text);
    }

    std::string ASTTranspiler::emit_fstring(const std::string& raw, const std::vector<ASTNodePtr>* parts) {
        std::ostringstream out;
        size_t part_k = 0;
        out << "[&]{ std::ostringstream _xs_; _xs_ << ";
        std::string cur;
        bool in_expr = false;
        int  brace_depth = 0;     // tracks nested { } inside an interpolation
        std::string expr_buf;
        for (size_t i = 0; i < raw.size(); i++) {
            if (!in_expr) {
                if (raw[i] == '{') {
                    if (!cur.empty()) {
                        out << "\"" << escape_str(cur) << "\" << ";
                        cur.clear();
                    }
                    in_expr = true;
                    brace_depth = 1;
                } else {
                    cur += raw[i];
                }
            } else {
                if (raw[i] == '{') {
                    brace_depth++;
                    expr_buf += raw[i];
                } else if (raw[i] == '}') {
                    brace_depth--;
                    if (brace_depth == 0) {
                        out << fstr_part(expr_buf, parts, part_k) << " << ";
                        expr_buf.clear();
                        in_expr = false;
                    } else {
                        expr_buf += raw[i];
                    }
                } else {
                    expr_buf += raw[i];
                }
            }
        }
        // Unterminated interpolation (missing closing brace) — best effort
        if (in_expr && !expr_buf.empty())
            out << fstr_part(expr_buf, parts, part_k) << " << ";
        if (!cur.empty()) out << "\"" << escape_str(cur) << "\" << ";
        out << "\"\"; return _xs_.str(); }()";
        return out.str();
    }

    std::string ASTTranspiler::escape_str(const std::string& s) {
        std::string out;
        for (char c : s) {
            if (c == '"')  out += "\\\"";
            else if (c == '\\') out += "\\\\";
            else if (c == '\n') out += "\\n";
            else if (c == '\t') out += "\\t";
            else if ((unsigned char)c < 0x20 || c == 0x7F) {
                char buf[5];
                std::snprintf(buf, sizeof buf, "\\%03o", (unsigned char)c);
                out += buf;
            }
            else out += c;
        }
        return out;
    }

    // ── Pulse signature (for forward decls) ───────────────────
    std::string ASTTranspiler::emit_pulse_signature(const ASTNode& n) {
        std::ostringstream s;
        bool is_async = (n.kind == NodeKind::AsyncPulseDecl);
        // Only a TOP-LEVEL main is the C entry point; a realm
        // main (AeonCoreX::Capsid::main) is an ordinary pulse.
        bool is_main  = realm_stack_.empty() &&
                        (n.value.empty() || n.value == "main");
        std::string ret;
        bool ret_is_auto = (n.extra2 == "auto");
        if (is_main) {
            // C++ requires the literal keyword `int` for main()'s
            // return type — not `long long` (XPhage's int) and not
            // `void` (XPhage's default with no `-> type`). This
            // applies whether main was declared with no return type,
            // `-> int`, or `-> void`.
            ret = "int";
        } else if (ret_is_auto) {
            // Placeholder — actual template parameter name assigned
            // below, once we know how many parameter-side template
            // params already exist (so names don't collide).
            ret = "";
        } else {
            ret = n.extra2.empty() ? "void" : cpp_type(n.extra2);
        }
        if (is_async && !ret_is_auto) ret = "std::future<" + ret + ">";

        // A parameter with no declared type (XPhage's `auto`, used
        // for the function-value parameters of vec_map/vec_filter/
        // vec_reduce/etc. before Phase 6 generics exist) cannot be
        // expressed as a bare `auto` in a plain function's parameter
        // list pre-C++20. The C++17-compatible equivalent is an
        // abbreviated function template: `template<typename T0,...>`
        // with each auto-parameter's type replaced by its own
        // template parameter name. An `auto` RETURN type on a
        // body-less declaration has the same problem one level up
        // (nothing to deduce it from) and gets its own template
        // parameter too.
        std::vector<std::string> template_params;
        int template_idx = 0;
        for (auto& child : n.children) {
            if (child && child->kind == NodeKind::FieldDecl &&
                (child->extra.empty() || child->extra == "auto")) {
                template_params.push_back("T" + std::to_string(template_idx++));
            }
        }
        std::string ret_template_param;
        if (ret_is_auto) {
            ret_template_param = "R" + std::to_string(template_idx);
            ret = is_async ? "std::future<" + ret_template_param + ">" : ret_template_param;
        }
        if (!template_params.empty() || ret_is_auto) {
            s << "template<";
            bool tfirst = true;
            for (auto& tp : template_params) { if (!tfirst) s << ", "; s << "typename " << tp; tfirst = false; }
            if (ret_is_auto) { if (!tfirst) s << ", "; s << "typename " << ret_template_param; }
            s << "> ";
        }

        s << ret << " " << cpp_name(n.value.empty() ? "main" : n.value) << "(";
        if (is_main) {
            // The entry point receives the process arguments so the
            // prologue (emit_pulse) can capture them into the xprt
            // runtime for os_argc/os_arg/os_args. XPhage's main
            // declares no parameters of its own; these are the C
            // entry-point parameters, not language-level ones, and
            // they carry the reserved _xp_entry_* names so a user
            // local/global named argc/argv stays an ordinary
            // XPhage variable (see cpp_reserved).
            s << "int _xp_entry_argc, char** _xp_entry_argv";
            s << ")";
            return s.str();
        }
        // params come first (FieldDecl children before the body block)
        bool first = true;
        int template_use_idx = 0;
        for (auto& child : n.children) {
            if (!child) continue;
            if (child->kind == NodeKind::FieldDecl) {
                if (!first) s << ", ";
                std::string t = (child->extra.empty() || child->extra == "auto")
                    ? template_params[template_use_idx++]
                    : cpp_type(child->extra);
                s << t << " " << cpp_name(child->value);
                first = false;
            }
        }
        s << ")";
        return s.str();
    }

    // ── Top-level node dispatch ────────────────────────────────
    std::string ASTTranspiler::emit_node(const ASTNode& n) {
        switch (n.kind) {
            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl: return emit_pulse(n);
            case NodeKind::ImplDecl:       return emit_impl(n);
            case NodeKind::ForgeDecl:      return emit_forge(n);
            case NodeKind::EnumDecl:       return emit_enum(n);
            case NodeKind::NexusDecl:      return emit_nexus(n);
            case NodeKind::RealmDecl:      return emit_realm(n);
            case NodeKind::ExternDecl:     return emit_extern(n);
            case NodeKind::AbsorbStmt:     return emit_absorb(n);
            case NodeKind::FusionDecl:     return "// fusion: " + n.value + " (UI layer)\n";
            default:                       return emit_stmt(n);
        }
    }

    // ── pulse → C++ function ──────────────────────────────────
    std::string ASTTranspiler::emit_pulse(const ASTNode& n) {
        std::ostringstream s;
        bool is_async = (n.kind == NodeKind::AsyncPulseDecl);
        bool is_main  = realm_stack_.empty() &&
                        (n.value.empty() || n.value == "main");
        s << emit_pulse_signature(n) << " ";
        // Register each typed parameter so method-dispatch inside the
        // body can recognise a Vec/Map/Set receiver (`v.push(x)` ->
        // `v.push_back(x)`). Previously only atom/shadow declarations
        // populated var_types_, so a collection passed INTO a function
        // was invisible to dispatch and emitted a raw `.push(...)`.
        // Parameters of the enclosing function are removed again after
        // the body so they cannot leak into an unrelated later function
        // that reuses the same parameter name with a different type.
        auto saved_flux_vars = flux_vars_;
        for (auto& child : n.children)
            if (child && child->kind == NodeKind::FieldDecl)
                flux_vars_.erase(child->value);
        std::vector<std::pair<std::string, std::pair<bool, std::string>>> saved_params;
        for (auto& child : n.children) {
            if (child && child->kind == NodeKind::FieldDecl &&
                !child->value.empty() && !child->extra.empty() && child->extra != "auto") {
                auto prev = var_types_.find(child->value);
                saved_params.push_back({child->value,
                    {prev != var_types_.end(), prev != var_types_.end() ? prev->second : std::string()}});
                var_types_[child->value] = strip_ownership(child->extra);
            }
        }
        // Track the enclosing pulse's return type for `?`. Saved/restored
        // because a pulse body can contain a nested pulse declaration.
        const std::string saved_ret_xp = cur_fn_ret_xp_;
        const bool saved_is_main = cur_fn_is_main_;
        cur_fn_ret_xp_ = n.extra2;
        cur_fn_is_main_ = is_main && !is_async;
        rename_scopes_.emplace_back();
        for (auto& child : n.children)
            if (child && child->kind == NodeKind::FieldDecl) rename_shadow(child->value);
        if (is_async) {
            s << "{\n";
            s << indent(1) << "return std::async(std::launch::async, [=]{\n";
            indent_level_++;
        }
        // Find body block (last child that is a Block)
        const ASTNode* body = nullptr;
        for (auto& child : n.children) {
            if (child && child->kind == NodeKind::Block) body = child.get();
        }
        if (body) {
            std::string bt = emit_block(*body);
            if (is_main) {
                // Capture the process arguments into the xprt
                // runtime before any user statement runs (see
                // emit_pulse_signature for the entry params).
                // emit_block's text starts with "{\n"; the call
                // goes immediately after the opening brace.
                size_t brace = bt.find('{');
                if (brace != std::string::npos)
                    bt.insert(brace + 2, indent(1) + "xprt_args_init(_xp_entry_argc, _xp_entry_argv);\n");
            }
            // A pulse that returns a value must not fall off its end: in C++
            // that is undefined behaviour (and a -Wreturn-type warning at
            // every compile). It is normally unreachable — the last
            // statement is a `return`, or a probe whose arms all return or
            // panic, which the C++ compiler cannot prove — so end the body
            // with a panic naming the pulse: deterministic if it ever IS
            // reached, and it makes the warning go away.
            if (!n.extra2.empty() && n.extra2 != "void" && !body->children.empty() &&
                body->children.back() && body->children.back()->kind != NodeKind::ReturnStmt) {
                size_t close = bt.rfind('}');
                if (close != std::string::npos)
                    bt.insert(close, indent(1) + "panic(\"reached the end of pulse '" + n.value +
                                     "' without returning a value\");\n");
            }
            s << bt;
        } else {
            s << "{}";
        }
        if (is_async) {
            indent_level_--;
            s << "\n" << indent(1) << "});\n}";
        }
        rename_scopes_.pop_back();
        flux_vars_ = saved_flux_vars;
        cur_fn_ret_xp_ = saved_ret_xp;
        cur_fn_is_main_ = saved_is_main;
        for (auto& sp : saved_params) {
            if (sp.second.first) var_types_[sp.first] = sp.second.second;
            else                 var_types_.erase(sp.first);
        }
        s << "\n";
        return s.str();
    }

    // A member written with `pulse` and without a `self` parameter
    // is an associated function (`Type::f()`), not a method: it has
    // no receiver, so it must not get the `const` qualifier real
    // methods carry (see emit_impl). Mirrors sema's is_assoc.
    // (Associated functions are normally lifted to free functions
    // before codegen; this keeps decl/def in agreement regardless.)
    bool ASTTranspiler::impl_member_is_assoc(const ASTNode& method) {
        if (method.kind != NodeKind::PulseDecl) return false;
        for (auto& c : method.children)
            if (c && c->kind == NodeKind::FieldDecl && c->value == "self")
                return false;
        return true;
    }

    // ── forge → C++ struct ────────────────────────────────────
    std::string ASTTranspiler::emit_forge(const ASTNode& n) {
        std::ostringstream s;
        s << "struct " << cpp_name(n.value) << " {\n";
        for (auto& field : n.children) {
            if (!field || field->kind != NodeKind::FieldDecl) continue;
            std::string type = field->extra.empty() ? "auto" : cpp_type(field->extra);
            s << "    " << type << " " << field_name(field->value);
            if (!field->children.empty())
                s << " = " << emit_expr(field->children[0]);
            s << ";\n";
        }
        // Declare each impl'd method as a real member here — without
        // this, emit_impl()'s out-of-line `Type::method(...) { ... }`
        // definitions (emitted separately, after every struct) have
        // no in-class declaration to attach to and fail to compile.
        // See impl_methods_'s own comment for how this gap was found.
        std::string qname;
        for (auto& r : realm_stack_) qname += r + "::";
        qname += n.value;
        auto mit = impl_methods_.find(qname);
        if (mit == impl_methods_.end()) mit = impl_methods_.find(n.value);
        if (mit != impl_methods_.end()) {
            for (auto* method : mit->second) {
                std::string ret = method->extra2.empty() ? "void" : cpp_type(method->extra2);
                s << "    " << ret << " " << cpp_name(method->value) << "(";
                bool first = true;
                for (auto& param : method->children) {
                    if (!param || param->kind != NodeKind::FieldDecl) continue;
                    if (param->value == "self") continue; // implicit receiver, not a real C++ parameter
                    if (!first) s << ", ";
                    std::string t = param->extra.empty() ? "auto" : cpp_type(param->extra);
                    s << t << " " << cpp_name(param->value);
                    first = false;
                }
                // `const` so a method is callable on a `ref`
                // receiver (`ref Counter` lowers to
                // `const Counter&`): without it a non-mutating
                // method on a ref leaked a raw C++ const error.
                // Mutating methods still mutate — see the self
                // alias in emit_impl; sema rejects calling one
                // through a ref (XP3003), so the const here is
                // never what stops a mutation.
                s << ")" << (impl_member_is_assoc(*method) ? "" : " const")
                  << ";\n";
            }
        }
        // Structural equality and ordering, field by field in
        // declaration order. std::set/std::map (Set<T>, Map<K, V>
        // with forge elements/keys) and std::vector/std::tuple
        // comparisons over forges require these; without them a
        // Set<Forge> did not compile at all. The comparison is over
        // field VALUES only — never raw struct memory (padding bytes
        // are not part of a value).
        {
            std::vector<std::string> fnames;
            std::vector<std::string> ftypes;
            for (auto& field : n.children) {
                if (!field || field->kind != NodeKind::FieldDecl) continue;
                // std::function has no == or <: a closure-containing
                // field is skipped here, and sema rejects actually
                // comparing / keying such a value (XP2064).
                if (fntype::contains_fn_type(field->extra)) continue;
                fnames.push_back(field_name(field->value));
                ftypes.push_back(cpp_type(field->extra));
            }
            std::string nm = cpp_name(n.value);
            s << "    bool operator==(const " << nm << "& o) const {";
            if (fnames.empty()) s << " return true; }\n";
            else {
                s << " return ";
                for (size_t i = 0; i < fnames.size(); i++) {
                    if (i) s << " && ";
                    s << fnames[i] << " == o." << fnames[i];
                }
                s << "; }\n";
            }
            s << "    bool operator!=(const " << nm << "& o) const { return !(*this == o); }\n";
            s << "    bool operator<(const " << nm << "& o) const {\n";
            for (auto& f : fnames) {
                // `!(a == b)`, not `a != b`: a nested forge/enum field
                // has the == emitted here but no C++17-synthesised !=.
                s << "        if (!(" << f << " == o." << f << ")) return " << f << " < o." << f << ";\n";
            }
            s << "        return false;\n    }\n";
            s << "    bool operator>(const " << nm << "& o) const { return o < *this; }\n";
            s << "    bool operator<=(const " << nm << "& o) const { return !(o < *this); }\n";
            s << "    bool operator>=(const " << nm << "& o) const { return !(*this < o); }\n";
            s << "};\n";
            // Hash for Map/Set keys: field by field, mirroring
            // equality (closure fields skipped, as above).
            s << "inline uint64_t _xp_hash_value(const " << nm << "& v) {\n";
            s << "    uint64_t h = 0x243f6a8885a308d3ULL;\n";
            for (size_t i = 0; i < fnames.size(); i++)
                s << "    h = _xp_hash_combine(h, _xp_hash<" << ftypes[i]
                  << ">{}(v." << fnames[i] << "));\n";
            s << "    return h;\n}\n";
            return s.str();
        }
    }

    // ── enum → tagged-union C++ struct ────────────────────────
    // Same design as the XIL backend's emit_enum_decl (see that
    // function's own comment for why std::variant was chosen over a
    // string-encoded tag+fields struct: zero runtime cost, type-safe,
    // matches how a Rust enum actually compiles) — kept behaviorally
    // identical between the two backends deliberately, since a
    // program using `enum` should produce the same struct shape and
    // the same generated symbol names regardless of --backend.
    std::string ASTTranspiler::emit_enum(const ASTNode& n) {
        std::ostringstream s;
        std::string name = cpp_name(n.value);
        std::vector<const ASTNode*> variants;
        for (auto& v : n.children) {
            if (v && v->kind == NodeKind::EnumVariant) variants.push_back(v.get());
        }
        s << "struct " << name << " {\n";
        s << "    enum class XpTag {";
        for (size_t i = 0; i < variants.size(); i++) {
            if (i) s << ", ";
            s << cpp_name(variants[i]->value);
        }
        s << "};\n";
        s << "    XpTag xp_tag;\n";
        s << "    std::variant<";
        for (size_t i = 0; i < variants.size(); i++) {
            if (i) s << ", ";
            auto& payload = variants[i]->children;
            if (payload.empty()) {
                s << "std::monostate";
            } else if (payload.size() == 1) {
                s << cpp_type(payload[0]->extra);
            } else {
                s << "std::tuple<";
                for (size_t j = 0; j < payload.size(); j++) {
                    if (j) s << ", ";
                    s << cpp_type(payload[j]->extra);
                }
                s << ">";
            }
        }
        s << "> payload;\n";
        for (size_t i = 0; i < variants.size(); i++) {
            auto* v = variants[i];
            std::string vname = cpp_name(v->value);
            s << "    static " << name << " make_" << vname << "(";
            for (size_t j = 0; j < v->children.size(); j++) {
                if (j) s << ", ";
                s << cpp_type(v->children[j]->extra) << " a" << j;
            }
            s << ") {\n";
            s << "        " << name << " r; r.xp_tag = XpTag::" << vname << ";\n";
            s << "        r.payload = " << name << "::payload_t(std::in_place_index<" << i << ">";
            if (v->children.empty()) {
                s << ");\n";
            } else if (v->children.size() == 1) {
                s << ", a0);\n";
            } else {
                s << ", std::make_tuple(";
                for (size_t j = 0; j < v->children.size(); j++) {
                    if (j) s << ", ";
                    s << "a" << j;
                }
                s << "));\n";
            }
            s << "        return r;\n";
            s << "    }\n";
        }
        s << "    using payload_t = decltype(payload);\n";
        // Compile-time facts about this enum, used by generated code for `?`:
        // its shape (1 Result-like, 2 Option-like, 0 other) and each
        // variant's index into `payload` (std::get<idx_Ok>(...)).
        s << "    static constexpr int _xp_kind = " << enum_try_kind(n) << ";\n";
        for (size_t i = 0; i < variants.size(); i++) {
            s << "    static constexpr size_t idx_" << cpp_name(variants[i]->value) << " = " << i << ";\n";
        }
        // Structural equality and ordering: discriminant (tag) first,
        // then the payload. std::variant's own == / < compare the
        // active alternative's VALUE (a multi-field variant's payload
        // is a std::tuple, compared element by element in declaration
        // order), so with equal tags this is exactly field-by-field
        // structural comparison — never raw struct memory (padding is
        // not part of a value) and never pointer identity. std::set /
        // std::map over enum elements/keys (Set<Color>, Map<Color, V>)
        // require these; without them they did not compile at all.
        bool payload_has_fn = false;
        for (auto* v : variants)
            for (auto& pay : v->children)
                if (pay && fntype::contains_fn_type(pay->extra)) payload_has_fn = true;
        if (payload_has_fn) {
            // std::function payloads cannot be compared; sema rejects
            // comparing/keying such enums (XP2064), so tag-only
            // operators exist solely to keep the struct well-formed.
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
        // equality. A closure payload hashes by tag only (sema
        // rejects keying such enums; this keeps the overload
        // well-formed).
        s << "inline uint64_t _xp_hash_value(const " << name << "& v) {\n";
        s << "    uint64_t h = _xp_hash_mix((uint64_t)v.xp_tag + 0x9e3779b97f4a7c15ULL);\n";
        s << "    switch (v.payload.index()) {\n";
        for (size_t i = 0; i < variants.size(); i++) {
            auto& payload = variants[i]->children;
            bool has_fn = false;
            for (auto& pay : payload)
                if (pay && fntype::contains_fn_type(pay->extra)) has_fn = true;
            s << "        case " << i << ": ";
            if (payload.empty() || has_fn) {
                s << "break;\n";
            } else if (payload.size() == 1) {
                s << "h = _xp_hash_combine(h, _xp_hash<"
                  << cpp_type(payload[0]->extra)
                  << ">{}(std::get<" << i << ">(v.payload))); break;\n";
            } else {
                s << "h = _xp_hash_combine(h, _xp_hash<std::tuple<";
                for (size_t j = 0; j < payload.size(); j++) {
                    if (j) s << ", ";
                    s << cpp_type(payload[j]->extra);
                }
                s << ">>{}(std::get<" << i << ">(v.payload))); break;\n";
            }
        }
        s << "        default: break;\n    }\n    return h;\n}\n";
        return s.str();
    }

// ============================================================
// Public API
// ============================================================
std::string boilerplate_header() {
    return "// Generated by XPhage Transpiler v" + std::string(xphage::VERSION) + "\n"
           + "// https://github.com/xphage-lang/XPhage\n";
}

TranspilerResult transpile_ast(const Program& ast,
                                const std::string& output_cpp,
                                const TranspilerConfig& cfg) {
    TranspilerResult res;
    try {
        ASTTranspiler t(cfg);
        std::string code = t.emit(ast);

        std::ofstream out(output_cpp);
        if (!out.is_open()) {
            res.error = "Cannot write: " + output_cpp;
            return res;
        }
        out << code;
        out.close();

        // Count lines
        res.lines_emitted = std::count(code.begin(), code.end(), '\n');
        res.output_path = output_cpp;
        res.success     = true;
        if (cfg.verbose)
            std::cout << "[transpiler] Emitted " << res.lines_emitted
                      << " lines → " << output_cpp << "\n";
    } catch (const std::exception& e) {
        res.error = std::string("Transpiler exception: ") + e.what();
    }
    return res;
}

// Legacy token-based transpile (kept for compat)
TranspilerResult transpile_tokens(const std::vector<Token>& tokens,
                                   const std::string& output_cpp,
                                   const TranspilerConfig& cfg) {
    // We don't have an AST here — just emit a shell
    TranspilerResult res;
    std::ofstream out(output_cpp);
    if (!out.is_open()) { res.error = "Cannot write: " + output_cpp; return res; }
    out << boilerplate_header();
    out << "#include <iostream>\n#include <string>\n\n";
    out << "// Note: this is a placeholder; use transpile_ast() for the full output\n";
    out << "int main() { return 0; }\n";
    out.close();
    res.success     = true;
    res.output_path = output_cpp;
    return res;
}

} // namespace xphage::codegen_transpiler

// ============================================================
// Legacy XPhageTranspiler bridge
// ============================================================
#include "xphage/runtime.hpp"

void XPhageTranspiler::transpile_to_cpp(const std::vector<Token>& tokens,
                                         const std::string& output_cpp) {
    xphage::codegen_transpiler::TranspilerConfig cfg;
    cfg.verbose = true;
    xphage::codegen_transpiler::transpile_tokens(tokens, output_cpp, cfg);
}


// ── transpile_ir: real XIL/IR → C++ backend ────────────────────
//
// This replaces the earlier stub, which never read the IR at all
// and just emitted `int main(){return 0;}`. The design below follows
// the architecture worked out during v3.5.0 XIL stabilization (see
// XPhage_v3_5_0_XIL_Deep_Engineering_Log.md):
//
//   1. Two-phase C++ emission per function: a pre-declaration pass
//      that infers a concrete C++ type for every destination
//      register BEFORE any code is emitted, followed by an
//      instruction-emission pass that performs plain assignments
//      instead of repeatedly (re)declaring variables. This is what
//      makes `goto`-based control flow (labels/branches lowered from
//      if/while/for) legal in C++ — a jump can never cross a real
//      variable initializer, because declarations are hoisted to the
//      top of the function and only ever assigned afterward.
//
//   2. A type-inference chain consulted in this order for every
//      register: Alloca's own declared type -> its initializing
//      Store's value type -> a Call's return type (including
//      preserved struct type_name) -> a GEP's field type (via the
//      struct's field registry) -> the global symbol table (for %-
//      prefixed global references) -> fallback to a template `auto`
//      parameter only as a last resort. Skipping straight to `auto`
//      was the root cause of nearly every bug in the log (untyped
//      locals silently freezing to int, PI printing as "3", struct
//      call results losing their type, etc).
//
//   3. Signature-only stdlib declarations (is_signature_only) are
//      never emitted as extern "C" — only genuine is_extern decls
//      are, avoiding the abs()/<cstdlib> collision documented in
//      the log.
