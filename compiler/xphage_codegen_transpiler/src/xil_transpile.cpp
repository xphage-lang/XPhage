// xphage_codegen_transpiler — transpile_ir entry (split from transpiler.cpp, structural refactor 2026-12-22)
#include "xil_detail.hpp"
#include "transpiler_detail.hpp"
#include <fstream>
#include <iostream>

namespace xphage::codegen_transpiler {
using namespace detail;

TranspilerResult transpile_ir(const xphage::ir::IRModule& mod,
                               const std::string& output_cpp,
                               const TranspilerConfig& cfg) {
    TranspilerResult res;
    try {
        std::ofstream out(output_cpp);
        if (!out.is_open()) { res.error = "Cannot write: " + output_cpp; return res; }

        std::ostringstream s;
        s << boilerplate_header();
        s << "// XIL Module: " << mod.name << "\n";
        s << "#include <iostream>\n#include <string>\n#include <vector>\n"
             "#include <set>\n#include <map>\n"
             "#include <unordered_map>\n#include <functional>\n#include <sstream>\n"
             "#include <thread>\n#include <chrono>\n#include <cstdlib>\n#include <future>\n"
             "#include <cmath>\n#include <memory>\n#include <mutex>\n#include <optional>\n"
             "#include <stdexcept>\n#include <type_traits>\n#include <variant>\n#include <tuple>\n\n";
        // panic: same always-available primitive as the AST path above.
        s << "[[noreturn]] static void panic(const std::string& msg) { std::cerr << \"panic: \" << msg << std::endl; std::exit(101); }\n\n";
        // Program-argument capture: the generated main() receives
        // the process arguments and hands them to the xprt
        // runtime before any user code runs (see
        // XILFunctionEmitter::emit), so the os
        // module's os_argc/os_arg/os_args read the same values on
        // every backend.
        s << "extern \"C\" void xprt_args_init(int _xp_entry_argc, char** _xp_entry_argv);\n\n";
        s << R"XP_CAPSULE_GUARD(
// -- capsule guard (Lysogen Phase 2): see the transpiler preamble.
extern "C" void xprt_capsule_enter(void);
extern "C" void xprt_capsule_exit(void);
struct _xp_capsule_guard {
    _xp_capsule_guard() { xprt_capsule_enter(); }
    ~_xp_capsule_guard() { xprt_capsule_exit(); }
    _xp_capsule_guard(const _xp_capsule_guard&) = delete;
    _xp_capsule_guard& operator=(const _xp_capsule_guard&) = delete;
};
)XP_CAPSULE_GUARD";
        s << R"XP_TASK_BOX(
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
static void* _xp_task_box(std::function<long long()> f) {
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
        s << xp_containers_preamble() << "\n";
        s << "// -- beam shows a bool as true/false (language book), never 1/0.\n"
             "inline const char* _xp_show(bool b) { return b ? \"true\" : \"false\"; }\n"
             "template <class T> inline const T& _xp_show(const T& v) { return v; }\n\n"
             "\n"
             "// -- sized numeric helpers (see compiler/xphage_sema/include/numeric_types.hpp) --\n"
             "#include <cstdint>\n"
             "#include <cmath>\n"
             "#include <limits>\n"
             "#include <type_traits>\n"
             "// float -> integer: truncate toward zero, saturate at the type's range, NaN -> 0\n"
             "template <class T> inline T _xp_f2i(double v) {\n"
             "    if (v != v) return 0;\n"
             "    constexpr double lo = (double)std::numeric_limits<T>::min();\n"
             "    constexpr double hi = (double)std::numeric_limits<T>::max();\n"
             "    if (v <= lo) return std::numeric_limits<T>::min();\n"
             "    if (v >= hi) return std::numeric_limits<T>::max();\n"
             "    return static_cast<T>(v);\n"
             "}\n"
             "// integer division/remainder by zero panics on every backend (see AST prelude)\n"
             "template <class T> inline T _xp_idiv(T a, T b) {\n"
             "    if (b == T(0)) panic(\"division by zero\");\n"
             "    if constexpr (std::is_signed_v<T>)\n"
             "        if (a == std::numeric_limits<T>::min() && b == T(-1)) panic(\"division overflow\");\n"
             "    return static_cast<T>(a / b);\n"
             "}\n"
             "template <class T> inline T _xp_imod(T a, T b) {\n"
             "    if (b == T(0)) panic(\"division by zero\");\n"
             "    if constexpr (std::is_signed_v<T>)\n"
             "        if (a == std::numeric_limits<T>::min() && b == T(-1)) panic(\"division overflow\");\n"
             "    return static_cast<T>(a % b);\n"
             "}\n"
             "template <class A, class B> inline auto _xp_div(A a, B b) {\n"
             "    if constexpr (std::is_floating_point_v<A> || std::is_floating_point_v<B>) return a / b;\n"
             "    else return _xp_idiv<decltype(a / b)>(a, b);\n"
             "}\n"
             "template <class A, class B> inline auto _xp_mod(A a, B b) {\n"
             "    if constexpr (std::is_floating_point_v<A> || std::is_floating_point_v<B>) return std::fmod(a, b);\n"
             "    else return _xp_imod<decltype(a % b)>(a, b);\n"
             "}\n"
             "// shifts mask the count to the type's width; << goes through the unsigned type (no UB)\n"
             "template <class T> inline T _xp_shl(T a, long long n) {\n"
             "    using U = std::make_unsigned_t<T>;\n"
             "    return static_cast<T>(static_cast<U>(static_cast<U>(a) << (n & (long long)(sizeof(T) * 8 - 1))));\n"
             "}\n"
             "template <class T> inline T _xp_shr(T a, long long n) {\n"
             "    return static_cast<T>(a >> (n & (long long)(sizeof(T) * 8 - 1)));\n"
             "}\n"
             "// 8-bit integers are numbers, not characters, when shown\n"
             "inline int _xp_show(int8_t v)  { return v; }\n"
             "inline int _xp_show(uint8_t v) { return v; }\n"
             "\n"
             "// -- char (a Unicode scalar value) and the str primitives -------------------\n"
             "inline void _xp_utf8_append(std::string& s, uint32_t cp) {\n"
             "    if (cp < 0x80) s += (char)cp;\n"
             "    else if (cp < 0x800)   { s += (char)(0xC0 | (cp >> 6));  s += (char)(0x80 | (cp & 0x3F)); }\n"
             "    else if (cp < 0x10000) { s += (char)(0xE0 | (cp >> 12)); s += (char)(0x80 | ((cp >> 6) & 0x3F)); s += (char)(0x80 | (cp & 0x3F)); }\n"
             "    else { s += (char)(0xF0 | (cp >> 18)); s += (char)(0x80 | ((cp >> 12) & 0x3F)); s += (char)(0x80 | ((cp >> 6) & 0x3F)); s += (char)(0x80 | (cp & 0x3F)); }\n"
             "}\n"
             "inline std::string _xp_utf8(char32_t c) { std::string s; _xp_utf8_append(s, (uint32_t)c); return s; }\n"
             "inline std::string _xp_show(char32_t v) { return _xp_utf8(v); }\n"
             "// integer -> char: anything that is not a Unicode scalar value becomes U+FFFD\n"
             "inline char32_t _xp_to_char(uint64_t v) {\n"
             "    if (v > 0x10FFFF || (v >= 0xD800 && v <= 0xDFFF)) return 0xFFFD;\n"
             "    return (char32_t)v;\n"
             "}\n"
             "[[noreturn]] inline void _xp_str_oob(const char* what, long long i, size_t n) {\n"
             "    std::cerr << \"panic: str.\" << what << \": index \" << i << \" out of range (len \" << n << \")\" << std::endl;\n"
             "    std::exit(101);\n"
             "}\n"
             "// length in bytes of the UTF-8 sequence that starts with byte b (1 for an invalid lead byte)\n"
             "inline int _xp_utf8_len(unsigned char b) { return b < 0x80 ? 1 : (b >> 5) == 6 ? 2 : (b >> 4) == 14 ? 3 : (b >> 3) == 30 ? 4 : 1; }\n"
             "inline long long xp_str_len(const std::string& s) { return (long long)s.size(); }\n"
             "inline uint8_t xp_str_byte_at(const std::string& s, long long i) {\n"
             "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"byte_at\", i, s.size());\n"
             "    return (uint8_t)s[(size_t)i];\n"
             "}\n"
             "inline long long xp_str_char_len_at(const std::string& s, long long i) {\n"
             "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"char_len_at\", i, s.size());\n"
             "    int n = _xp_utf8_len((unsigned char)s[(size_t)i]);\n"
             "    return (size_t)i + n <= s.size() ? n : 1;\n"
             "}\n"
             "inline char32_t xp_str_char_at(const std::string& s, long long i) {\n"
             "    if (i < 0 || (size_t)i >= s.size()) _xp_str_oob(\"char_at\", i, s.size());\n"
             "    unsigned char b0 = (unsigned char)s[(size_t)i];\n"
             "    int n = _xp_utf8_len(b0);\n"
             "    if (n == 1) return b0 < 0x80 ? (char32_t)b0 : (char32_t)0xFFFD;\n"
             "    if ((size_t)i + n > s.size()) return 0xFFFD;\n"
             "    uint32_t cp = n == 2 ? (b0 & 0x1F) : n == 3 ? (b0 & 0x0F) : (b0 & 0x07);\n"
             "    for (int k = 1; k < n; k++) {\n"
             "        unsigned char c = (unsigned char)s[(size_t)i + k];\n"
             "        if ((c & 0xC0) != 0x80) return 0xFFFD;\n"
             "        cp = (cp << 6) | (c & 0x3F);\n"
             "    }\n"
             "    static const uint32_t kMin[5] = {0, 0, 0x80, 0x800, 0x10000};\n"
             "    if (cp < kMin[n] || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return 0xFFFD;\n"
             "    return (char32_t)cp;\n"
             "}\n"
             "inline std::string xp_str_slice(const std::string& s, long long a, long long b) {\n"
             "    if (a < 0 || b < a || (size_t)b > s.size()) _xp_str_oob(\"slice\", a < 0 || b < a ? a : b, s.size());\n"
             "    return s.substr((size_t)a, (size_t)(b - a));\n"
             "}\n"
             "\n"
             "\n"
             "\n";
        // Stdlib-module-specific includes, matching exactly what the
        // AST transpiler path includes for the same ~link (see its
        // own header-emission block near the top of this file) — see
        // xil_stdlib_runtime's own comment for why these two things
        // (headers here, implementations further below) need to
        // travel together.
        {
            std::unordered_set<std::string> imports(mod.imports.begin(), mod.imports.end());
            if (imports.count("io")) {
                s << "#include <filesystem>\n#include <fstream>\n#include <cstdio>\n";
            }
            // (<algorithm>/<vector> for generated Vec/Map/Set code are
            // unconditional in the XIL prelude; the collections-gated
            // copy that used to live here went with the string-handle
            // runtime block.)
            if (imports.count("io")) {
                s << "\n";
            }
        }
        // NOTE: deliberately NOT `#include "xphage/runtime.hpp"` here.
        // That header lives under the project's include/ directory,
        // and nothing in the driver passes an -I flag pointing at it
        // when invoking the system C++ compiler on generated output
        // (the same latent gap exists on the AST transpiler path —
        // it just never surfaces there because that emitter inlines
        // its own Flux<T>/EventBus definitions directly into the
        // generated .cpp instead of depending on an external header).
        // Do the same here so XIL output is self-contained and does
        // not depend on being compiled from a specific working
        // directory or with a specific -I search path.
        s << xil_runtime_prelude();
        s << xil_stdlib_runtime(mod);

        // Imports (informational — headers for stdlib modules are
        // already included above unconditionally since the XIL
        // runtime prelude is small and self-contained).
        for (auto& imp : mod.imports) s << "// import: " << imp << "\n";
        if (!mod.imports.empty()) s << "\n";

        // NetBSD/DragonFly <stdio.h> (pulled in by <iostream>)
        // defines stdin/stdout/stderr as macros ((&__sF[0]) and
        // friends). Those are ordinary XPhage identifiers -- the
        // process module's ProcResult has stdout/stderr fields --
        // so the macro would rewrite field declarations and
        // spawn initialisers into syntax errors on those
        // platforms. Generated code never uses the C streams
        // (std::cout/std::cerr only), so undef them after every
        // preamble include, before any user name is emitted.
        // Matches the AST transpiler's identical guard.
        s << "#undef stdin\n#undef stdout\n#undef stderr\n\n";

        // Struct/type declarations first, so functions below can
        // reference them — in DEPENDENCY order, not "all structs, then
        // all enums". A by-value field needs the COMPLETE definition of
        // its type: a forge with an enum-typed field emitted before the
        // enum produced "'Level' does not name a type" at the field and
        // a misleading "'struct WithLvl' has no member named 'lvl'"
        // cascade at every use. (A forward declaration cannot fix a
        // by-value member.) Emit each declaration once every declared
        // type it embeds by value has been emitted; stable — among the
        // declarations that are ready, original relative order is kept,
        // so output for programs that already worked is unchanged. A
        // by-value cycle (A embeds B embeds A) has no valid order and
        // no finite C++ layout either; the remainder is emitted in
        // original order and the C++ compiler reports it, as before.
        {
            auto bare_decl_name = [](std::string t) {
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
                return t;
            };
            struct TypeItem {
                std::string              name;
                std::vector<std::string> deps;
                std::string              text;
            };
            std::unordered_set<std::string> declared_names;
            for (auto& td : mod.types) declared_names.insert(td.name);
            for (auto& ed : mod.enums) declared_names.insert(ed.name);
            auto collect_deps = [&](const std::vector<IRParam>& ps,
                                    const std::string& self) {
                std::vector<std::string> deps;
                for (auto& p : ps) {
                    if (p.type_name.empty()) continue;
                    // Scan the whole type string: a declared type
                    // can be embedded anywhere — Vec<Foo>,
                    // pulse(Foo) -> Foo, (Foo, int) — and a by-value
                    // member needs its complete definition first.
                    for (auto& dn : declared_names) {
                        if (dn == self) continue;
                        size_t pos = 0;
                        while ((pos = p.type_name.find(dn, pos)) !=
                               std::string::npos) {
                            bool left_ok = pos == 0 ||
                                !(std::isalnum((unsigned char)
                                      p.type_name[pos - 1]) ||
                                  p.type_name[pos - 1] == '_');
                            size_t after = pos + dn.size();
                            bool right_ok = after >= p.type_name.size() ||
                                !(std::isalnum((unsigned char)
                                      p.type_name[after]) ||
                                  p.type_name[after] == '_');
                            if (left_ok && right_ok) {
                                deps.push_back(dn);
                                break;
                            }
                            pos += dn.size();
                        }
                    }
                }
                (void)bare_decl_name;
                return deps;
            };
            std::vector<TypeItem> items;
            for (auto& td : mod.types)
                items.push_back({td.name,
                                 td.is_abstract ? std::vector<std::string>{}
                                                : collect_deps(td.fields, td.name),
                                 emit_struct_decl(td)});
            for (auto& ed : mod.enums) {
                std::vector<IRParam> slots;
                for (auto& v : ed.variants)
                    slots.insert(slots.end(), v.payload.begin(), v.payload.end());
                items.push_back({ed.name, collect_deps(slots, ed.name),
                                 emit_enum_decl(ed)});
            }
            std::unordered_set<std::string> emitted_names;
            std::vector<bool> done(items.size(), false);
            size_t remaining = items.size();
            while (remaining > 0) {
                bool progress = false;
                for (size_t i = 0; i < items.size(); i++) {
                    if (done[i]) continue;
                    bool ready = true;
                    for (auto& d : items[i].deps)
                        if (!emitted_names.count(d)) { ready = false; break; }
                    if (!ready) continue;
                    s << items[i].text;
                    done[i] = true;
                    emitted_names.insert(items[i].name);
                    remaining--;
                    progress = true;
                }
                if (!progress) { // by-value cycle: original order, as before
                    for (size_t i = 0; i < items.size(); i++) {
                        if (done[i]) continue;
                        s << items[i].text;
                        done[i] = true;
                        remaining--;
                    }
                }
            }
        }

        // Forward-declare every non-signature-only function before
        // any bodies are emitted, so call order in the source doesn't
        // matter (mirrors the "declaration order independence"
        // golden-test guarantee the AST path already provides).
        for (auto& fn : mod.functions) {
            if (fn.is_signature_only) continue; // no declaration at all —
                                                  // implementation is runtime-injected
            if (fn.blocks.empty() && !fn.is_extern) continue; // nothing to forward-declare
            if (fn.name == "main") continue; // the real entry point never needs a
                                              // forward declaration, and forcing its
                                              // return type to int here too would just
                                              // duplicate the logic already in emit()
            if (fn.is_extern) {
                if (fn.ret_type == IRType::Func ||
                    fntype::contains_fn_type(fn.ret_type_name))
                    throw std::runtime_error(
                        "extern pulse '" + fn.name +
                        "' returns a closure, which has no C ABI");
                for (auto& prm : fn.params)
                    if ((prm.type == IRType::Func ||
                         fntype::contains_fn_type(prm.type_name)) &&
                        !fntype::is_c_callback_type(prm.type_name))
                        throw std::runtime_error(
                            "extern pulse '" + fn.name +
                            "' takes a closure parameter of type '" +
                            prm.type_name + "': only `pulse() -> int` "
                            "crosses an extern boundary (as a task box); "
                            "wrap other shapes in a plain pulse");
                // `str` has no defined C ABI (implementation-defined
                // std::string layout varies between standard library
                // vendors/versions) — the C-ABI-correct mapping is
                // `const char*`, matching how the AST transpiler's
                // emit_extern() already does this. Call sites append
                // .c_str() to string arguments and wrap a str-typed
                // return back into std::string (see the Call emission
                // fix below) so extern calls still feel like ordinary
                // XPhage string values everywhere else in the
                // program.
                std::string ret = fn.ret_type == IRType::String
                                 ? "const char*"
                                 : xil_cpp_type(fn.ret_type, fn.ret_type_name);
                if (ret.empty()) ret = "void";
                // `_xp_extern_<symbol>` + asm label, mirroring
                // emit_extern() on the AST path: the real name at
                // XPhage widths (labs/getenv/...) conflicts with
                // libc header declarations; the asm label keeps
                // the link against the exact external symbol.
                s << "extern \"" << fn.extern_abi << "\" " << ret << " "
                  << extern_cpp_name(fn.name) << "(";
                bool first = true;
                for (auto& p : fn.params) {
                    if (!first) s << ", ";
                    std::string pt = p.type == IRType::String
                                    ? "const char*"
                                    : fntype::is_c_callback_type(p.type_name)
                                        ? "void*"
                                        : xil_cpp_type(p.type, p.type_name);
                    if (pt.empty()) pt = "auto&&";
                    s << pt;
                    first = false;
                }
                s << ")" << extern_asm_label(fn.name) << ";\n";
                continue;
            }
            std::string ret = xil_cpp_type(fn.ret_type, fn.ret_type_name);
            if (ret.empty()) ret = "void";
            s << ret << " " << xil_cpp_name(fn.name) << "(";
            bool first = true;
            for (auto& p : fn.params) {
                if (!first) s << ", ";
                std::string pt = xil_cpp_type(p.type, p.type_name);
                if (pt.empty()) pt = "auto&&";
                s << pt << " " << xil_cpp_name(p.name);
                first = false;
            }
            s << ");\n";
        }
        s << "\n";

        // Globals (after struct decls, since a global's type may be
        // a struct type; before function bodies, since bodies may
        // reference globals).
        for (auto& g : mod.globals) s << emit_global_decl(g);
        if (!mod.globals.empty()) s << "\n";

        // Build shared registries once for the whole module.
        StructRegistry sreg   = build_struct_registry(mod);
        GlobalRegistry greg   = build_global_registry(mod);
        FunctionRegistry freg = build_function_registry(mod);
        EnumRegistry ereg     = build_enum_registry(mod);

        // Function bodies. Signature-only stdlib declarations are
        // skipped entirely (no declaration, no body) — their
        // implementation is supplied by the runtime/prelude, and
        // emitting even a declaration for them risks exactly the
        // abs()/<cstdlib> collision documented in the log.
        for (auto& fn : mod.functions) {
            if (fn.is_signature_only) continue;
            if (fn.is_extern) continue; // declared above; body lives externally
            if (fn.blocks.empty()) continue;
            XILFunctionEmitter fe(fn, sreg, greg, freg, ereg);
            s << fe.emit();
        }

        out << s.str();
        out.close();

        std::string code = s.str();
        res.lines_emitted = std::count(code.begin(), code.end(), '\n');
        res.success     = true;
        res.output_path = output_cpp;
        if (cfg.verbose)
            std::cout << "[transpile_ir] Emitted " << res.lines_emitted
                      << " lines -> " << output_cpp << "\n";
    } catch (const std::exception& e) {
        res.error = std::string("XIL transpiler exception: ") + e.what();
    }
    return res;
}

} // namespace xphage::codegen_transpiler
