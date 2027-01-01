#pragma once
// xphage_interface internal: shared pipeline helpers + PGO/capsule declarations.
// ============================================================
// xphage_interface — Compiler Pipeline
// Phase 1-3: Transpiler path   Phase 4: LLVM native path
// AeonCoreX Lab
// ============================================================
#include "interface.hpp"
#include "xui_lower.hpp"
#include "xphage/runtime.hpp"
#include "xphage/version.hpp"
#include "xphage/ast.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include "ir_lower.hpp"
#include "semantic_analyzer.hpp"
#include "trait_expand.hpp"
#include "numeric_types.hpp"
#include "monomorphize.hpp"
#include "codegen_transpiler.hpp"
#include "codegen_llvm.hpp"
#include "codegen_lysogen.hpp"
#include "lysogen.hpp"

#include <fstream>
#include <sstream>
#include <iostream>
#include <functional>
#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <unordered_set>
#include <algorithm>
#include <map>
#include <set>

#ifdef __APPLE__
  // Do NOT include <mach-o/dyld.h>: it declares
  // `enum DYLD_BOOL { FALSE, TRUE }` in the global namespace (and
  // #undefs TRUE/FALSE first, defeating macro-rename guards), which
  // collides with the TRUE/FALSE enumerators of the AST token enum
  // (xphage/ast.hpp) — Apple Clang rejects the redefinition
  // (macOS CI, 2026-12-10). The only dyld API needed is
  // _NSGetExecutablePath, a stable libSystem ABI, declared here.
  #include <cstdint>
  extern "C" int _NSGetExecutablePath(char* buf, uint32_t* bufsize);
#endif
#ifdef _WIN32
  #ifndef WIN32_LEAN_AND_MEAN
    #define WIN32_LEAN_AND_MEAN
  #endif
  #ifndef NOMINMAX
    #define NOMINMAX  // keep std::min/std::max usable after windows.h
  #endif
  // windows.h typedefs PROC and ATOM at global scope, which
  // clash with the TokenType enumerators of the same name
  // (ast.hpp, global unscoped enum). Rename the Win32 typedefs
  // for the duration of the include; this file uses neither.
  #define PROC XP_WIN32_PROC
  #define ATOM XP_WIN32_ATOM
  #include <windows.h>
  #undef PROC
  #undef ATOM
  // windows.h defines TRUE/FALSE as macros (1/0); undef them so the
  // AST token enumerators of the same name stay usable below.
  #undef TRUE
  #undef FALSE
#endif

// Generated programs link std::filesystem: libstdc++fs only exists
// with GCC/libstdc++ (and only needed pre-GCC 9); Apple Clang/libc++
// has no such library and ld rejects -lstdc++fs on macOS. CMakeLists
// already excludes it on APPLE for the compiler itself — the
// generated-program link commands must match (macOS CI smoke,
// 2026-12-10: first run never reached this step).
#if defined(__APPLE__) || defined(_WIN32) || defined(__ANDROID__) || \
    defined(__FreeBSD__) || defined(__OpenBSD__) || \
    defined(__NetBSD__) || defined(__DragonFly__)
  /* BSD and Android/Termux clang/libc++ likewise have no
   * libstdc++fs (FreeBSD VM CI 2026-12-13; phone Termux
   * v0.2.1 run 2026-12-14: ld.lld unable to find -lstdc++fs). */
  #define XP_FS_LINK_LIB ""
#else
  #define XP_FS_LINK_LIB " -lstdc++fs"
#endif

namespace xphage::interface {
namespace detail {


// Records one structured diagnostic: rendered text into
// errors/warnings (human format) and the Diagnostic itself into
// res.diagnostics (JSON format). Returns true for an error.
inline bool record_diagnostic(const xphage::diag::Diagnostic& d,
                              CompileResult& res, bool emit_warnings) {
    std::string formatted = xphage::diag::format_diagnostic(
        d, xphage::diag::read_diag_source(d), true);
    if (d.severity == xphage::diag::Severity::Error) {
        res.errors.push_back(formatted);
        res.diagnostics.push_back(d);
        return true;
    }
    if (emit_warnings) {
        res.warnings.push_back(formatted);
        res.diagnostics.push_back(d);
    }
    return false;
}

// Backend-parity gate: constructs a backend cannot honour must
// fail loudly here, never silently change meaning (catch dropped
// by IR lowering, quantum run inline, yield emitted as co_yield
// into a non-coroutine). Returns false when compilation stops.
inline bool check_backend_parity(const Program& prog,
                                 const CompileConfig& cfg,
                                 CompileResult& res) {
    if (cfg.emit == EmitKind::AST) return true;
    bool ok = true;
    std::function<void(const ASTNodePtr&)> walk =
        [&](const ASTNodePtr& n) {
            if (!n) return;
            auto reject = [&](const std::string& what,
                              const std::string& hint) {
                xphage::diag::Diagnostic d;
                d.code = "XP2080";
                d.severity = xphage::diag::Severity::Error;
                d.message = what;
                d.span = n->span;
                d.help = hint;
                record_diagnostic(d, res, true);
                ok = false;
            };
            if (n->kind == NodeKind::YieldStmt)
                reject("`yield` is not supported yet: generator "
                       "lowering is not implemented on any backend",
                       "collect values into a Vec and return it, or "
                       "use a closure/callback");
            if (n->kind == NodeKind::QuantumStmt &&
                cfg.backend != Backend::Transpiler)
                reject("`quantum` is only supported by the "
                       "transpiler backend today; other backends "
                       "would run the block inline instead of on "
                       "a thread",
                       "use --backend=transpiler, or the `task` "
                       "stdlib module for OS threads");
            if (n->kind == NodeKind::VortexStmt &&
                cfg.backend != Backend::Transpiler) {
                for (size_t i = 1; i < n->children.size(); i++) {
                    auto& c = n->children[i];
                    if (c && c->kind != NodeKind::FinallyStmt)
                        reject("`vortex` with a `catch` block is "
                               "only supported by the transpiler "
                               "backend today",
                               "use --backend=transpiler, or drop "
                               "the catch block (`finally` works "
                               "on every backend)");
                }
            }
            for (auto& c : n->children) walk(c);
        };
    for (auto& n : prog) walk(n);
    return ok;
}

// Renders diagnostics produced by a pass that runs after semantic analysis
// (the numeric typer) exactly like the analyzer's own: source line + caret.
// Returns true when any of them is an error.
inline bool report_pass_diagnostics(const std::vector<xphage::diag::Diagnostic>& diags,
                                    CompileResult& res, bool emit_warnings) {
    bool any_error = false;
    for (auto& d : diags)
        if (record_diagnostic(d, res, emit_warnings)) any_error = true;
    return any_error;
}

inline std::string read_file(const std::string& p) {
    std::ifstream f(p);
    if (!f.is_open()) return "";
    std::ostringstream ss; ss << f.rdbuf(); return ss.str();
}

// Lysogen Phase 4: run trust-zone analysis over the merged
// program. Returns false when compilation must stop (strict
// findings, or --unsafe-report which prints and succeeds).
// Default Warn mode only surfaces Logic/UI findings; Beginner
// (.xp) findings appear under Strict, so existing single-file
// projects are never newly warned or broken.
inline bool apply_zone_analysis(const Program& prog,
                                const CompileConfig& cfg,
                                CompileResult& res) {
    if (cfg.zone_mode == ZoneMode::Off && !cfg.unsafe_report)
        return true;
    auto za = analyze_zones(prog);
    if (cfg.unsafe_report) {
        std::cout << za.report;
        res.success = true;
        return false;
    }
    bool any_error = false;
    for (auto& i : za.issues) {
        bool restricted_zone = i.zone == Zone::Logic || i.zone == Zone::UI;
        if (cfg.zone_mode == ZoneMode::Warn && !restricted_zone) continue;
        std::string where = i.path + ":" + std::to_string(i.line);
        if (cfg.zone_mode == ZoneMode::Strict) {
            res.errors.push_back(where + ": error[" + i.code + "]: " +
                                 i.message +
                                 " (run `xphage --explain " + i.code +
                                 "`; --zone=warn downgrades this to a warning)");
            any_error = true;
        } else if (cfg.emit_warnings) {
            res.warnings.push_back(where + ": warning[" + i.code + "]: " +
                                   i.message +
                                   " (run `xphage --explain " + i.code + "`)");
        }
    }
    return !any_error;
}

inline std::string detect_target() {
  // The Windows triple must name the toolchain that will link
  // the generated object: MinGW g++ (the shipped Windows build
  // and the hardcoded link step) is -gnu, MSVC is -msvc.
#if defined(__aarch64__) || defined(_M_ARM64)
  #if defined(__MINGW32__)
    return "aarch64-pc-windows-gnu";
  #elif defined(_WIN32)
    return "aarch64-pc-windows-msvc";
  #elif defined(__APPLE__)
    return "arm64-apple-macosx11.0";
  #elif defined(__FreeBSD__)
    return "aarch64-unknown-freebsd";
  #elif defined(__OpenBSD__)
    return "aarch64-unknown-openbsd";
  #elif defined(__NetBSD__)
    return "aarch64-unknown-netbsd";
  #else
    return "aarch64-linux-gnu";
  #endif
#else
  #if defined(__MINGW32__)
    return "x86_64-pc-windows-gnu";
  #elif defined(_WIN32)
    return "x86_64-pc-windows-msvc";
  #elif defined(__APPLE__)
    return "x86_64-apple-macosx10.15";
  #elif defined(__FreeBSD__)
    return "x86_64-unknown-freebsd";
  #elif defined(__OpenBSD__)
    return "x86_64-unknown-openbsd";
  #elif defined(__NetBSD__)
    return "x86_64-unknown-netbsd";
  #elif defined(__DragonFly__)
    return "x86_64-unknown-dragonfly";
  #else
    return "x86_64-linux-gnu";
  #endif
#endif
}

// ── Self-contained install tree resolution ─────────────────────
// A release tarball ships one tree: bin/xphage + library/ + xprt/
// (+ include/). So that the extracted tree works from any working
// directory with no environment setup, the compiler locates its
// home relative to the running executable (<exe>/../) when
// XPHAGE_HOME is not set. Lookup order everywhere:
//   1. $XPHAGE_HOME (explicit override always wins)
//   2. <exe>/../  (installed/release layout)
//   3. ./         (running from a source checkout)
// Returns "" when the executable path cannot be determined.
inline std::string executable_path() {
#if defined(_WIN32)
    char buf[MAX_PATH];
    DWORD n = GetModuleFileNameA(nullptr, buf, MAX_PATH);
    if (n == 0 || n >= MAX_PATH) return "";
    return std::string(buf, n);
#elif defined(__APPLE__)
    uint32_t size = 0;
    _NSGetExecutablePath(nullptr, &size);
    if (size == 0) return "";
    std::string buf(size, '\0');
    if (_NSGetExecutablePath(buf.data(), &size) != 0) return "";
    std::error_code ec;
    auto canon = std::filesystem::weakly_canonical(buf.c_str(), ec);
    return ec ? std::string(buf.c_str()) : canon.string();
#elif defined(__linux__)
    std::error_code ec;
    auto p = std::filesystem::read_symlink("/proc/self/exe", ec);
    return ec ? std::string() : p.string();
#else
    return "";
#endif
}

// The toolchain home implied by the executable location: the
// parent of the directory containing the binary (bin/xphage ->
// the tree root). "" when unknown.
inline std::string exe_relative_home() {
    std::string exe = executable_path();
    if (exe.empty()) return "";
    auto home = std::filesystem::path(exe).parent_path().parent_path();
    return home.empty() ? std::string() : home.string();
}

// Locate the xprt runtime archive. Generated programs link it on
// every backend: the io/os/net stdlib modules are XPhage source
// over extern "C" primitives that live in xprt (xprt_fs_*,
// xprt_sys_*, xprt_net_*), so a generated program calling them
// needs the archive exactly like an LLVM-generated one does.
// Archive members are only pulled for referenced symbols and
// xprt exports only xprt_* names, so linking it unconditionally
// (when present) changes nothing for programs that never call
// into it.
inline std::string find_xprt_lib() {
    namespace fs = std::filesystem;
    std::vector<fs::path> roots;
    if (const char* home = std::getenv("XPHAGE_HOME")) roots.emplace_back(home);
    if (std::string home = exe_relative_home(); !home.empty())
        roots.emplace_back(home);
    roots.emplace_back(".");
    for (const auto& root : roots) {
        for (const char* rel : {"xprt/libxprt.a", "xprt/xprt.lib",
                                "build/xprt/libxprt.a", "libxprt.a",
                                "xprt.lib"}) {
            fs::path p = root / rel;
            std::error_code ec;
            if (fs::exists(p, ec)) return p.string();
        }
    }
    return "";
}
// wasm runtime archive (make xprt-wasm / xprt-wasm64): same
// roots as find_xprt_lib, width-specific names so a wasm64
// link never silently picks up the wasm32 archive (or the
// reverse). $XPHAGE_WASM_XPRT wins.
inline std::string find_wasm_xprt_lib(bool is64) {
    namespace fs = std::filesystem;
    if (const char* env = std::getenv("XPHAGE_WASM_XPRT")) return env;
    std::vector<fs::path> roots;
    if (const char* home = std::getenv("XPHAGE_HOME")) roots.emplace_back(home);
    if (std::string home = exe_relative_home(); !home.empty())
        roots.emplace_back(home);
    roots.emplace_back(".");
    const char* rels32[] = {"xprt/libxprt-wasm32.a",
                            "build/xprt/libxprt-wasm32.a",
                            "libxprt-wasm32.a"};
    const char* rels64[] = {"xprt/libxprt-wasm64.a",
                            "build/xprt/libxprt-wasm64.a",
                            "libxprt-wasm64.a"};
    for (const auto& root : roots) {
        for (const char* rel : (is64 ? rels64 : rels32)) {
            fs::path p = root / rel;
            std::error_code ec;
            if (fs::exists(p, ec)) return p.string();
        }
    }
    return "";
}
inline std::string xprt_link_suffix() {
    std::string lib = find_xprt_lib();
    std::string suffix = lib.empty() ? std::string() : (" \"" + lib + "\"");
#ifdef _WIN32
    // xprt's net primitives are Winsock2-backed on Windows, so a
    // generated program pulling xprt_net_* out of the archive
    // needs ws2_32 after it on the link line. Naming it always
    // is harmless for programs that never touch net.
    suffix += " -lws2_32";
#endif
    return suffix;
}

// Extended numeric types (decimal / bigint / SIMD lanes) are
// implemented by the transpiler backend's generated-code preamble.
// The IR-based backends (XIL, LLVM, Lysogen) have no representation
// for them yet, so selecting one is a loud, named error here --
// never a silent miscompile through an integer IR slot.
inline bool extended_numeric_backend_guard(const Program& prog,
                                           const CompileConfig& cfg,
                                           CompileResult& res) {
    if (cfg.backend == Backend::Transpiler) return false;
    static const char* kNames[] = {"decimal", "bigint", "f32x4",
                                   "f64x2", "i32x4", "i64x2"};
    std::function<bool(const ASTNodePtr&, std::string&)> scan =
        [&](const ASTNodePtr& n, std::string& found) -> bool {
        if (!n) return false;
        auto mentions = [&](const std::string& text) {
            for (const char* name : kNames) {
                size_t pos = 0;
                size_t len = std::string(name).size();
                while ((pos = text.find(name, pos)) != std::string::npos) {
                    bool left = pos == 0 ||
                        !(std::isalnum((unsigned char)text[pos - 1]) || text[pos - 1] == '_');
                    size_t e = pos + len;
                    bool right = e >= text.size() ||
                        !(std::isalnum((unsigned char)text[e]) || text[e] == '_');
                    if (left && right) { found = name; return true; }
                    pos = e;
                }
            }
            return false;
        };
        if (mentions(n->extra) || mentions(n->extra2)) return true;
        for (auto& kv : n->attrs)
            if ((kv.first == "ty" || kv.first == "opty" || kv.first == "suffix" ||
                 kv.first == "fn_type") && mentions(kv.second))
                return true;
        if (n->kind == NodeKind::CallExpr && !n->children.empty() &&
            n->children[0] && mentions(n->children[0]->value) &&
            n->children[0]->kind == NodeKind::Identifier)
            return true;
        for (auto& c : n->children)
            if (scan(c, found)) return true;
        return false;
    };
    for (auto& n : prog) {
        std::string found;
        if (scan(n, found)) {
            const char* backend = cfg.backend == Backend::LLVM ? "llvm"
                                : cfg.backend == Backend::XIL ? "xil" : "lysogen";
            res.errors.push_back(
                std::string("error: the extended numeric type `") + found +
                "` is not supported by the " + backend +
                " backend yet; use the default transpiler backend");
            return true;
        }
    }
    return false;
}

// Generated-C++ compile+link command, shared by every backend
// path (single-file, XIL, multi-file). The C++ compiler is
// $CXX when set (the make convention), else g++ on Windows
// (MSYS2 / gcc-compat clang wrapper) and c++ on POSIX. $CXX
// matters where the default c++ is not the toolchain the
// runtime was built with -- DragonFly's base c++ is GCC 8
// while the port compiler is g++13, and generated code
// needs the newer standard library. -w: warnings about
// generated code the user did not write (parentheses-equality,
// unused insert().second, integer overflow in wrap tests,
// C-linkage forge returns on clang/FreeBSD) are noise; the
// compiler's own diagnostics are the user-facing ones.
inline std::string cxx_link_cmd(const std::string& cpp_out,
                                const CompileConfig& cfg) {
    const char* env_cxx = std::getenv("CXX");
    std::string cxx = (env_cxx && *env_cxx) ? env_cxx :
#ifdef _WIN32
                      "g++";
#else
                      "c++";
#endif
    std::string cc;
#ifdef _WIN32
    cc = cxx + " \"" + cpp_out + "\" -o \"" + exe_path(cfg.output_path)
       + "\" -std=c++17 -fwrapv -w -pthread";
#else
    cc = cxx + " \"" + cpp_out + "\" -o \"" + cfg.output_path
       + "\" -std=c++17 -fwrapv -w -pthread" XP_FS_LINK_LIB;
#endif
    if (cfg.optimize) cc += " -O3";
    for (auto& lib : cfg.link_libs) cc += " " + lib;
    cc += xprt_link_suffix();
    return cc;
}

// Shared LLVM-backend codegen+link path, used by every compile
// entry point (compile(), compile_xp(), compile_multi()) — not
// just compile() as it originally was. `cfg.backend == Backend::
// LLVM` was previously only checked inside compile(), which meant
// `--backend=llvm` was silently ignored for a plain `.xp` file (the
// primary, developer-facing format) and for any Mixed-mode merge;
// only the direct multi-file `.xh`/`.xui`/`.xp0` path could ever
// reach LLVM codegen at all.
//
// Returns true if this call fully handled the compile request
// (successfully or not — check res.success / res.errors either
// way) and the caller should return `res` immediately. Returns
// false if the LLVM backend wasn't selected (cfg.backend !=
// Backend::LLVM), meaning the caller should fall through to its
// normal transpiler path.
inline bool try_llvm_backend(const Program& prog, const CompileConfig& cfg,
                              CompileResult& res,
                              std::chrono::steady_clock::time_point t0) {
    if (cfg.backend != Backend::LLVM) return false;

    auto finish = [&](bool success) {
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        res.success = success;
        return true;
    };

    if (!xphage::codegen_llvm::is_available()) {
        res.errors.push_back("LLVM backend not available. Rebuild with -DENABLE_LLVM=ON");
        return finish(false);
    }

    std::string target = cfg.target_triple.empty() ? detect_target() : cfg.target_triple;
    if (cfg.verbose) std::cout << "[codegen] target: " << target << " (LLVM)\n";

    bool is_wasm = target.find("wasm") != std::string::npos;
    bool is_wasm64 = target.find("wasm64") != std::string::npos;
    xphage::codegen_llvm::LLVMConfig lcfg;
    lcfg.target_triple = target;
    /* Wasm defaults to -O2 even without -O: at opt_level 0 the
     * unoptimised IR for large table-building pulses (the Fusion
     * font table is 6080 Vec pushes) exhausts memory in the
     * WebAssembly backend, and a .wasm module wants size/speed
     * optimisation anyway. -O still selects level 3. */
    lcfg.opt_level     = cfg.optimize ? 3 : (is_wasm ? 2 : 0);
    lcfg.verbose       = cfg.verbose;
    lcfg.emit_llvm_ir  = cfg.emit == EmitKind::LLVMir;
    lcfg.cpu           = is_wasm ? "generic" : "native";

    std::string obj_path = cfg.output_path + ".o";
    auto lr = xphage::codegen_llvm::compile_ast(prog, obj_path, lcfg);

    if (!lr.success) {
        res.errors.push_back("LLVM codegen: " + lr.error);
        return finish(false);
    }

    if (cfg.emit == EmitKind::LLVMir) {
        res.output_path = lr.llvm_ir_path;
        return finish(true);
    }
    if (cfg.emit == EmitKind::Object) {
        res.output_path = obj_path;
        return finish(true);
    }

    // Link to binary — xprt archive via the shared lookup
    // ($XPHAGE_HOME, then exe-relative, then CWD). Wasm targets
    // link the wasm32 runtime archive into a .wasm module via
    // the wasi-sdk driver (see link_binary).
    std::string xprt_lib = is_wasm ? find_wasm_xprt_lib(is_wasm64)
                                   : find_xprt_lib();
    if (is_wasm && xprt_lib.empty()) {
        std::string width = is_wasm64 ? "64" : "32";
        res.errors.push_back(
            "wasm target: cannot find the wasm" + width +
            " xprt runtime archive (xprt/libxprt-wasm" + width +
            ".a under $XPHAGE_HOME, the install tree, or ./; or "
            "set $XPHAGE_WASM_XPRT) — build it with `make xprt-wasm" +
            (is_wasm64 ? "64" : "") +
            " WASI_SDK=<wasi-sdk dir>` in a source checkout" +
            (is_wasm64
                 ? " (note: upstream wasi-sdk ships no wasm64 "
                   "sysroot yet, so that build fails loudly until "
                   "it does; wasm64 object emission works today)"
                 : ", or use the wasm32-wasi release archive"));
        return finish(false);
    }
    std::string out_path = exe_path(cfg.output_path);
    if (is_wasm && (out_path.size() < 5 ||
                    out_path.substr(out_path.size() - 5) != ".wasm"))
        out_path += ".wasm";

    bool linked = xphage::codegen_llvm::link_binary(
        {obj_path}, xprt_lib, out_path, cfg.verbose,
        cfg.link_libs, target);
    if (!linked) {
        res.errors.push_back("Link failed. Object: " + obj_path);
        return finish(false);
    }

    res.output_path = out_path;
    return finish(true);
}


// ── Lysogen backend path ─────────────────────────────────────
// IR -> XCU object directly (x86_64 and AArch64, both at full
// native parity; no LLVM, no C++ emission). For ELF platform
// targets the Lysogen linker links the XCU object with a
// target-architecture/platform xprt/libxprt.a into an
// executable itself — no cc/ld: AArch64 for Linux glibc/musl,
// Android, FreeBSD, NetBSD and OpenBSD; x86_64 for Linux
// glibc/musl. Other hosts/targets (macOS, Windows, DragonFly,
// x86_64 BSD/Android) emit an ELF object and use the system
// linker driver, stated in the error when no driver exists.
// --emit=xcu writes the XCU object alone; --emit=obj writes an
// ELF object for interop. Unsupported constructs are hard
// errors from codegen — never a silent backend fallback.
inline bool host_link_platform(xphage::lysogen::LinkPlatform& out) {
#if defined(__ANDROID__)
    out = xphage::lysogen::LinkPlatform::Android; return true;
#elif defined(__FreeBSD__)
    out = xphage::lysogen::LinkPlatform::FreeBSD; return true;
#elif defined(__NetBSD__)
    out = xphage::lysogen::LinkPlatform::NetBSD; return true;
#elif defined(__OpenBSD__)
    out = xphage::lysogen::LinkPlatform::OpenBSD; return true;
#elif defined(__linux__)
  #if defined(__GLIBC__)
    out = xphage::lysogen::LinkPlatform::LinuxGlibc;
  #else
    out = xphage::lysogen::LinkPlatform::LinuxMusl;
  #endif
    return true;
#else
    (void)out; return false;
#endif
}

inline bool try_lysogen_backend(const xphage::ir::IRModule& ir_mod,
                                   const CompileConfig& cfg,
                                   CompileResult& res,
                                   std::chrono::steady_clock::time_point t0) {
    if (cfg.backend != Backend::Lysogen) return false;
    auto finish = [&](bool success) {
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        res.success = success;
        return true;
    };
    bool aarch64 = false;
#if defined(__aarch64__) || defined(_M_ARM64)
    aarch64 = true; // native host default; --target overrides
#endif
    if (!cfg.target_triple.empty()) {
        if (cfg.target_triple.find("aarch64") != std::string::npos ||
            cfg.target_triple.find("arm64") != std::string::npos)
            aarch64 = true;
        else if (cfg.target_triple.find("x86_64") != std::string::npos)
            aarch64 = false;
        else {
            res.errors.push_back("lysogen: target '" + cfg.target_triple +
                "' is not supported (x86_64 and AArch64 native "
                "backends); use --backend=llvm for other targets");
            return finish(false);
        }
    }
    // The Lysogen linker emits ELF for Linux glibc/musl,
    // Android, FreeBSD, NetBSD and OpenBSD from any host
    // (AArch64 for every platform, x86_64 for Linux). macOS,
    // Windows, DragonFly and x86_64 BSD/Android keep the
    // system/cross driver.
    xphage::lysogen::LinkPlatform host_platform;
    bool have_host_platform = host_link_platform(host_platform);
    xphage::lysogen::LinkPlatform platform;
    bool have_platform;
    if (cfg.target_triple.empty()) {
        platform = host_platform;
        have_platform = have_host_platform;
    } else {
        have_platform = xphage::lysogen::parse_link_platform(
            cfg.target_triple, platform);
    }
    bool linux_platform = have_platform &&
        (platform == xphage::lysogen::LinkPlatform::LinuxGlibc ||
         platform == xphage::lysogen::LinkPlatform::LinuxMusl);
    bool own_linker = have_platform && (aarch64 || linux_platform);
    bool want_xcu = cfg.emit == EmitKind::Xcu || own_linker;
    if (cfg.emit == EmitKind::Object) want_xcu = false;
    std::string obj_path = cfg.output_path + (want_xcu ? ".xcu" : ".o");
    xphage::codegen_lysogen::NativeConfig ncfg;
    ncfg.verbose = cfg.verbose;
    ncfg.target = aarch64 ? xphage::codegen_lysogen::NativeTarget::AArch64
                          : xphage::codegen_lysogen::NativeTarget::X86_64;
    ncfg.format = want_xcu ? xphage::codegen_lysogen::ObjectFormat::Xcu
                           : xphage::codegen_lysogen::ObjectFormat::Elf;
    auto nr = xphage::codegen_lysogen::compile_ir(ir_mod, obj_path, ncfg);
    if (!nr.success) {
        res.errors.push_back(nr.error);
        return finish(false);
    }
    if (cfg.emit == EmitKind::Object || cfg.emit == EmitKind::Xcu) {
        res.output_path = obj_path;
        return finish(true);
    }
    std::string xprt_lib = find_xprt_lib();
    // Cross builds need a target-architecture/platform runtime
    // archive; XPHAGE_CROSS_XPRT names it explicitly (the
    // Lysogen linker hard-errors on a mixed-architecture
    // archive rather than producing a broken executable, and
    // a wrong-platform archive would bind the wrong libc).
    bool host_is_aarch64 = false;
#if defined(__aarch64__) || defined(_M_ARM64)
    host_is_aarch64 = true;
#endif
    bool cross = aarch64 != host_is_aarch64 ||
                 (own_linker && have_host_platform &&
                  platform != host_platform);
    if (cross) {
        const char* env_xprt = std::getenv("XPHAGE_CROSS_XPRT");
        if (env_xprt && *env_xprt) xprt_lib = env_xprt;
        else if (own_linker && have_host_platform &&
                 platform != host_platform) {
            res.errors.push_back(
                std::string("lysogen: target platform '") +
                xphage::lysogen::link_platform_name(platform) +
                "' needs a target-platform xprt archive: set "
                "XPHAGE_CROSS_XPRT to a libxprt.a built for that "
                "platform (and pass the target sysroot lib dir "
                "with -L for copy-relocation sizing)");
            return finish(false);
        }
    }
    if (xprt_lib.empty()) {
        res.errors.push_back("lysogen: cannot find xprt runtime archive "
            "(xprt/libxprt.a under $XPHAGE_HOME, the install tree, or ./) — "
            "run `make xprt` in a source checkout");
        return finish(false);
    }
    if (own_linker) {
        xphage::lysogen::LinkOptions lopts;
        lopts.output_path = cfg.output_path;
        lopts.verbose = cfg.verbose;
        lopts.platform = platform;
        std::vector<std::string> inputs = {obj_path, xprt_lib};
        for (auto& lib : cfg.link_libs) {
            if (lib.rfind("--needed=", 0) == 0) {
                lopts.needed.push_back(lib.substr(9));
            } else if (lib.size() > 2 && lib.rfind("-l", 0) == 0) {
                std::string name = lib.substr(2);
                // Platform defaults already cover these.
                if (name != "c" && name != "m" && name != "pthread" &&
                    name != "thr" && name != "dl")
                    lopts.extra_needed.push_back("lib" + name + ".so");
            } else if (lib.size() > 2 && lib.rfind("-L", 0) == 0) {
                lopts.lib_dirs.insert(lopts.lib_dirs.begin(), lib.substr(2));
                lopts.sysroot_lib_dirs.push_back(lib.substr(2));
            } else if (lib.size() > 3 &&
                       lib.substr(lib.size() - 3) == ".so") {
                std::string base = lib.substr(lib.find_last_of('/') + 1);
                lopts.extra_needed.push_back(base);
                std::string dir = lib.substr(0, lib.find_last_of('/'));
                if (!dir.empty() && dir != lib)
                    lopts.lib_dirs.insert(lopts.lib_dirs.begin(), dir);
            } else if (lib.find(".a") != std::string::npos ||
                       lib.find(".o") != std::string::npos ||
                       lib.find(".xcu") != std::string::npos) {
                inputs.push_back(lib);
            } else {
                res.errors.push_back("lysogen: unsupported link argument '" +
                                     lib + "' for the Lysogen linker");
                return finish(false);
            }
        }
        auto lr = xphage::lysogen::link_executable(inputs, lopts);
        if (!lr.success) {
            res.errors.push_back(lr.error + " (object: " + obj_path + ")");
            return finish(false);
        }
        res.output_path = cfg.output_path;
        return finish(true);
    }
    // System linker driver path (macOS/Windows/DragonFly and
    // x86_64 BSD/Android hosts/targets).
    std::string driver = "cc";
    if (aarch64 && !host_is_aarch64) {
        const char* env_cc = std::getenv("XPHAGE_CROSS_CC");
        if (env_cc && *env_cc) driver = env_cc;
        else if (std::system("command -v aarch64-linux-gnu-cc >/dev/null 2>&1") == 0)
            driver = "aarch64-linux-gnu-cc";
        else if (std::system("command -v aarch64-linux-gnu-gcc >/dev/null 2>&1") == 0)
            driver = "aarch64-linux-gnu-gcc";
        else {
            res.errors.push_back(
                "lysogen: AArch64 object emitted at " + obj_path +
                ", but no AArch64 cross linker found (set "
                "XPHAGE_CROSS_CC and XPHAGE_CROSS_XPRT to an AArch64 "
                "libxprt.a, install aarch64-linux-gnu-gcc, or use "
                "--emit=xcu to take the XCU object alone)");
            return finish(false);
        }
    }
    std::string cc = driver + " \"" + obj_path + "\" \"" + xprt_lib + "\" -o \"" +
                     cfg.output_path + "\" -lm -lpthread";
    for (auto& lib : cfg.link_libs)
        if (lib.rfind("--needed=", 0) != 0) cc += " " + lib;
    if (cfg.verbose) std::cout << "[link] " << cc << "\n";
    if (std::system(cc.c_str()) != 0) {
        res.errors.push_back("lysogen: link failed. Object: " + obj_path);
        return finish(false);
    }
    res.output_path = cfg.output_path;
    return finish(true);
}

// Forward declaration — full definition (and the module-resolution
// rationale) lives further down, near parse_file(). compile() needs
// it before that point in the file.
Program resolve_stdlib_links(const Program& prog,
                                     const std::string& configured_library_path,
                                     std::vector<std::string>& errors);

// Realm entry point: a `pulse main` inside a realm (the usual
// shape with a file-scope `realm AeonCoreX::Capsid` package
// declaration) is the program entry when the build has no
// top-level main. Synthesize the top-level main forwarding to
// it, before semantic analysis, so every backend sees the same
// program. Exactly one realm main may exist; more than one is
// an error naming them, never a silent pick. A top-level main
// always wins (realm mains are then ordinary pulses).
inline bool synthesize_realm_main(Program& prog,
                                  std::vector<std::string>& errors) {
    for (auto& n : prog) {
        if (n && (n->kind == NodeKind::PulseDecl ||
                  n->kind == NodeKind::AsyncPulseDecl) &&
            n->value == "main")
            return true; // top-level main wins
    }
    std::vector<std::string> mains;
    std::string main_ret;
    std::function<void(const ASTNodePtr&, const std::string&)> walk =
        [&](const ASTNodePtr& n, const std::string& prefix) {
            if (!n || n->kind != NodeKind::RealmDecl) return;
            std::string here = prefix.empty() ? n->value
                                              : prefix + "::" + n->value;
            for (auto& c : n->children) {
                if (!c) continue;
                if (c->kind == NodeKind::RealmDecl) walk(c, here);
                else if ((c->kind == NodeKind::PulseDecl ||
                          c->kind == NodeKind::AsyncPulseDecl) &&
                         c->value == "main") {
                    mains.push_back(here + "::main");
                    main_ret = c->extra2;
                }
            }
        };
    for (auto& n : prog) walk(n, "");
    if (mains.empty()) return true;
    if (mains.size() > 1) {
        std::string list;
        for (auto& m : mains) list += (list.empty() ? "" : ", ") + m;
        errors.push_back(
            "error: multiple realm entry points (" + list +
            ") and no top-level `pulse main` — keep one realm "
            "main, or add a top-level main that calls the one "
            "you want");
        return false;
    }
    std::string src = (main_ret.empty() || main_ret == "void")
        ? "pulse main() -> int { " + mains[0] + "() return 0 }\n"
        : "pulse main() -> int { return " + mains[0] + "() }\n";
    xphage::lexer::Lexer lexer(src, "<realm-main>");
    auto tokens = lexer.tokenize();
    xphage::parse::Parser parser(tokens, "<realm-main>");
    auto main_ast = parser.parse();
    if (parser.has_errors() || main_ast.empty()) {
        errors.push_back("error: internal: synthesized realm main "
                         "failed to parse");
        return false;
    }
    prog.insert(prog.end(), main_ast.begin(), main_ast.end());
    return true;
}

// ── Profile-guided optimization (Lysogen Phase 7) ─────────────
// Two-step feedback-directed optimization in the Pettis &
// Hansen / LLVM PGO tradition, adapted to XPhage's shared AST:
// the transform runs once, after semantic analysis and
// monomorphization and before IR lowering, so every backend
// (transpiler, XIL, LLVM, Lysogen native) sees the same
// instrumented or profile-guided program — backend parity by
// construction, no per-backend PGO code.
//
//   xphage build --pgo-generate=app.xprof main.xp   (training)
//   ./main                                          (writes profile)
//   xphage build --pgo-use=app.xprof main.xp        (guided)
//
// Training instrumentation counts, per site: pulse entries,
// probe-arm executions, Vec spawn sites and statement-level
// Vec.push sites on a named variable. The runtime also records
// allocation/cache counters (Vec creations, capsule entries,
// peak live capsule bytes), so the profile doubles as the
// allocation report. Guided rebuilds apply only decisions the
// profile proves profitable and that cannot change semantics:
//   * Vec presizing — a spawn site whose measured average
//     final length (pushes / spawns) exceeds the 8-element
//     inline buffer gets one reserve(avg) after the binding,
//     replacing geometric growth reallocations with a single
//     allocation sized to the observed working set.
//   * Probe-arm ordering — literal-pattern arms are sorted by
//     measured frequency (hot arm first, wildcard last), so
//     the common case falls through the fewest comparisons.
//   * Hot-pulse layout — top-level pulses are ordered hot
//     first (function positioning), keeping hot code together.
// A stale profile is safe: unmatched sites simply keep their
// un-guided form, and every decision is reported (with -v, or
// appended to --layout-report as the allocation/cache report).

using RegionSummaries = std::unordered_map<
    std::string, xphage::sema::AnalysisResult::RegionSummary>;
inline std::string g_pgo_summary;
std::string auto_capsule_report(Program& prog, const RegionSummaries& regions);
void apply_auto_capsule(Program& prog, const CompileConfig& cfg,
                        const RegionSummaries& regions);
bool apply_pgo(Program& prog, const CompileConfig& cfg, CompileResult& res);
std::string build_layout_report(const Program& prog,
                                const xphage::ir::IRModule& ir);

} // namespace detail
} // namespace xphage::interface
