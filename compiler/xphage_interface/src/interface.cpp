// ============================================================
// xphage_interface — Compiler Pipeline
// Phase 1-3: Transpiler path   Phase 4: LLVM native path
// AeonCoreX Lab
// ============================================================
#include "../include/interface.hpp"
#include "../include/xui_lower.hpp"
#include "xphage/runtime.hpp"
#include "xphage/version.hpp"
#include "xphage/ast.hpp"
#include "../../xphage_lexer/include/lexer.hpp"
#include "../../xphage_parse/include/parser.hpp"
#include "../../xphage_middle/include/ir_lower.hpp"
#include "../../xphage_sema/include/semantic_analyzer.hpp"
#include "../../xphage_sema/include/trait_expand.hpp"
#include "../../xphage_sema/include/numeric_types.hpp"
#include "../../xphage_generics/include/monomorphize.hpp"
#include "../../xphage_codegen_transpiler/include/codegen_transpiler.hpp"
#include "../../xphage_codegen_llvm/include/codegen_llvm.hpp"
#include "../../xphage_codegen_lysogen/include/codegen_lysogen.hpp"
#include "../../xphage_lysogen/include/lysogen.hpp"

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

// Renders diagnostics produced by a pass that runs after semantic analysis
// (the numeric typer) exactly like the analyzer's own: source line + caret.
// Returns true when any of them is an error.
static bool report_pass_diagnostics(const std::vector<xphage::diag::Diagnostic>& diags,
                                    CompileResult& res, bool emit_warnings) {
    bool any_error = false;
    for (auto& d : diags) {
        std::string source_line;
        if (!d.span.file.empty()) {
            std::ifstream f(d.span.file);
            std::string line;
            uint32_t ln = 1;
            while (std::getline(f, line)) {
                if (ln == d.span.line) { source_line = line; break; }
                ln++;
            }
        }
        std::string formatted = xphage::diag::format_diagnostic(d, source_line, true);
        if (d.severity == xphage::diag::Severity::Error) { res.errors.push_back(formatted); any_error = true; }
        else if (emit_warnings) res.warnings.push_back(formatted);
    }
    return any_error;
}

static std::string read_file(const std::string& p) {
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
static bool apply_zone_analysis(const Program& prog,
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

static std::string detect_target() {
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
static std::string executable_path() {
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
static std::string exe_relative_home() {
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
static std::string find_xprt_lib() {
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
// wasm32 runtime archive (make xprt-wasm): same roots as
// find_xprt_lib, wasm-specific names. $XPHAGE_WASM_XPRT wins.
static std::string find_wasm_xprt_lib() {
    namespace fs = std::filesystem;
    if (const char* env = std::getenv("XPHAGE_WASM_XPRT")) return env;
    std::vector<fs::path> roots;
    if (const char* home = std::getenv("XPHAGE_HOME")) roots.emplace_back(home);
    if (std::string home = exe_relative_home(); !home.empty())
        roots.emplace_back(home);
    roots.emplace_back(".");
    for (const auto& root : roots) {
        for (const char* rel : {"xprt/libxprt-wasm32.a",
                                "build/xprt/libxprt-wasm32.a",
                                "libxprt-wasm32.a"}) {
            fs::path p = root / rel;
            std::error_code ec;
            if (fs::exists(p, ec)) return p.string();
        }
    }
    return "";
}
static std::string xprt_link_suffix() {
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

// Generated-C++ compile+link command, shared by every backend
// path (single-file, XIL, multi-file). Windows: g++ (MSYS2 /
// gcc-compat clang wrapper) and an .exe output name; POSIX:
// c++ and the output path as given. -w: warnings about
// generated code the user did not write (parentheses-equality,
// unused insert().second, integer overflow in wrap tests,
// C-linkage forge returns on clang/FreeBSD) are noise; the
// compiler's own diagnostics are the user-facing ones.
static std::string cxx_link_cmd(const std::string& cpp_out,
                                const CompileConfig& cfg) {
    std::string cc;
#ifdef _WIN32
    cc = "g++ \"" + cpp_out + "\" -o \"" + exe_path(cfg.output_path)
       + "\" -std=c++17 -fwrapv -w -pthread";
#else
    cc = "c++ \"" + cpp_out + "\" -o \"" + cfg.output_path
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
static bool try_llvm_backend(const Program& prog, const CompileConfig& cfg,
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
    std::string xprt_lib = is_wasm ? find_wasm_xprt_lib() : find_xprt_lib();
    if (is_wasm && xprt_lib.empty()) {
        res.errors.push_back(
            "wasm target: cannot find the wasm32 xprt runtime archive "
            "(xprt/libxprt-wasm32.a under $XPHAGE_HOME, the install "
            "tree, or ./; or set $XPHAGE_WASM_XPRT) — build it with "
            "`make xprt-wasm WASI_SDK=<wasi-sdk dir>` in a source "
            "checkout, or use the wasm32-wasi release archive");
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
static bool host_link_platform(xphage::lysogen::LinkPlatform& out) {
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

static bool try_lysogen_backend(const xphage::ir::IRModule& ir_mod,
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
static Program resolve_stdlib_links(const Program& prog,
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
static bool synthesize_realm_main(Program& prog,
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
struct PgoProfile {
    std::map<std::string, long long> hits;   // site key -> count
    std::map<std::string, long long> alloc;  // counter -> value
};
static std::string g_pgo_summary;

static std::string pgo_sanitize(const std::string& s) {
    std::string out = s;
    for (auto& c : out)
        if (c == '|' || c == ' ' || c == '\t' || c == '\n') c = '_';
    return out.empty() ? std::string("-") : out;
}
static std::vector<std::string> pgo_split_key(const std::string& k) {
    std::vector<std::string> parts;
    size_t pos = 0;
    while (true) {
        size_t bar = k.find('|', pos);
        if (bar == std::string::npos) { parts.push_back(k.substr(pos)); break; }
        parts.push_back(k.substr(pos, bar - pos));
        pos = bar + 1;
    }
    return parts;
}
static bool pgo_load_profile(const std::string& path, PgoProfile& prof,
                             std::string& err) {
    std::ifstream f(path);
    if (!f.is_open()) {
        err = "--pgo-use: cannot open profile '" + path +
              "' (build a training binary with --pgo-generate=" +
              path + " and run it first)";
        return false;
    }
    std::string line;
    while (std::getline(f, line)) {
        if (line.empty() || line[0] == '#') continue;
        size_t sp = line.rfind(' ');
        if (sp == std::string::npos) continue;
        long long count = 0;
        try { count = std::stoll(line.substr(sp + 1)); }
        catch (...) { continue; }
        std::string head = line.substr(0, sp);
        if (head.rfind("hit ", 0) == 0)
            prof.hits[head.substr(4)] += count;
        else if (head.rfind("alloc|", 0) == 0)
            prof.alloc[head.substr(6)] = count;
    }
    if (prof.hits.empty()) {
        err = "--pgo-use: profile '" + path +
              "' has no site counts (was the training binary run "
              "to completion?)";
        return false;
    }
    return true;
}

struct PgoCtx {
    bool generate = false;
    const PgoProfile* prof = nullptr;
    std::string summary;
    long long matched_sites = 0;
    // (pulse|var) -> number of Vec spawn decls in the program;
    // presizing needs exactly one, else push attribution to a
    // spawn site would be a guess.
    std::map<std::string, int> spawn_decls;
    std::map<std::string, long long> pulse_hits;  // by name
    // Cheap counters: each instrumented site gets a small
    // integer id at compile time; the training binary registers
    // id -> key once from main and each hit is one atomic
    // increment of a counter slot (xprt_pgo_hit_id), never a
    // mutex + strcmp on the site string. The profile file keeps
    // the same "hit <key> <count>" lines (format v2 header).
    std::map<std::string, int> site_ids;
    std::vector<std::string> site_keys;  // id -> key
};

static ASTNodePtr pgo_make_call(
        const std::string& name,
        std::vector<ASTNodePtr> args) {
    auto call = std::make_shared<ASTNode>(NodeKind::CallExpr);
    call->children.push_back(
        std::make_shared<ASTNode>(NodeKind::Identifier, name));
    for (auto& a : args) call->children.push_back(a);
    auto stmt = std::make_shared<ASTNode>(NodeKind::ExprStmt);
    stmt->children.push_back(call);
    return stmt;
}
static ASTNodePtr pgo_make_hit(PgoCtx& ctx, const std::string& key) {
    auto it = ctx.site_ids.find(key);
    int id;
    if (it == ctx.site_ids.end()) {
        id = (int)ctx.site_keys.size();
        ctx.site_ids[key] = id;
        ctx.site_keys.push_back(key);
    } else id = it->second;
    return pgo_make_call("xprt_pgo_hit_id",
        {std::make_shared<ASTNode>(NodeKind::IntLit,
                                  std::to_string(id))});
}
static ASTNodePtr pgo_make_extern(
        const std::string& name,
        std::vector<std::pair<std::string, std::string>> params) {
    auto node = std::make_shared<ASTNode>(NodeKind::ExternDecl, name);
    node->extra = "C";
    node->extra2 = "void";
    for (size_t i = 0; i < params.size(); i++) {
        auto param = std::make_shared<ASTNode>(NodeKind::FieldDecl,
                                               params[i].first);
        param->extra = params[i].second;
        param->attrs["index"] = std::to_string(i);
        node->attrs["param_" + std::to_string(i)] = params[i].first;
        node->attrs["param_type_" + std::to_string(i)] = params[i].second;
        node->children.push_back(param);
    }
    return node;
}
static ASTNodePtr pgo_pulse_body(const ASTNodePtr& pulse) {
    for (auto it = pulse->children.rbegin();
         it != pulse->children.rend(); ++it)
        if (*it && (*it)->kind == NodeKind::Block) return *it;
    return nullptr;
}
static bool pgo_is_vec_spawn_decl(const ASTNodePtr& n, std::string& var) {
    if (!n || (n->kind != NodeKind::AtomDecl &&
               n->kind != NodeKind::ShadowDecl) || n->value.empty())
        return false;
    for (auto& c : n->children)
        if (c && c->kind == NodeKind::SpawnExpr &&
            c->value.rfind("Vec<", 0) == 0) {
            var = n->value;
            return true;
        }
    return false;
}
static bool pgo_is_push_stmt(const ASTNodePtr& n, std::string& var) {
    if (!n || n->kind != NodeKind::ExprStmt || n->children.empty())
        return false;
    auto call = n->children[0];
    if (!call || call->kind != NodeKind::CallExpr ||
        call->children.empty())
        return false;
    auto callee = call->children[0];
    if (!callee || callee->kind != NodeKind::MemberExpr ||
        callee->value != "push" || callee->children.empty() ||
        !callee->children[0] ||
        callee->children[0]->kind != NodeKind::Identifier)
        return false;
    var = callee->children[0]->value;
    return true;
}
static bool pgo_is_literal_pattern(const std::string& p) {
    if (p == "_" || p == "true" || p == "false") return true;
    if (p.empty()) return false;
    if (p[0] == '"' || p[0] == '\'') return true;
    size_t i = (p[0] == '-') ? 1 : 0;
    if (i >= p.size()) return false;
    for (; i < p.size(); i++)
        if (!std::isdigit((unsigned char)p[i])) return false;
    return true;
}

static std::string pgo_pulse_key(const ASTNodePtr& pulse) {
    return "pulse|" + pgo_sanitize(pulse->value) + "|" +
           pgo_sanitize(pulse->span.file) + "|" +
           std::to_string(pulse->span.line);
}
static std::string pgo_arm_key(const ASTNodePtr& arm) {
    return "arm|" + pgo_sanitize(arm->span.file) + "|" +
           std::to_string(arm->span.line) + "|" +
           pgo_sanitize(arm->value);
}

static void pgo_walk(ASTNodePtr n, const std::string& pulse,
                     PgoCtx& ctx);

static void pgo_walk_block(ASTNodePtr block, const std::string& pulse,
                           PgoCtx& ctx) {
    std::vector<ASTNodePtr> out;
    for (auto& child : block->children) {
        std::string var;
        bool push_stmt = pgo_is_push_stmt(child, var);
        if (ctx.generate && push_stmt && !pulse.empty())
            out.push_back(pgo_make_hit(ctx, "vecpush|" +
                pgo_sanitize(pulse) + "|" + pgo_sanitize(var)));
        pgo_walk(child, pulse, ctx);
        out.push_back(child);
        if (pgo_is_vec_spawn_decl(child, var) && !pulse.empty()) {
            if (ctx.generate) {
                out.push_back(pgo_make_hit(ctx, "vecspawn|" +
                    pgo_sanitize(pulse) + "|" + pgo_sanitize(var) +
                    "|" + pgo_sanitize(child->span.file) + "|" +
                    std::to_string(child->span.line)));
            } else if (ctx.prof) {
                std::string pv = pulse + "|" + var;
                long long spawns = 0, pushes = 0;
                for (auto& kv : ctx.prof->hits) {
                    auto parts = pgo_split_key(kv.first);
                    if (parts.size() >= 3 && parts[0] == "vecspawn" &&
                        parts[1] == pgo_sanitize(pulse) &&
                        parts[2] == pgo_sanitize(var))
                        spawns += kv.second;
                    if (parts.size() == 3 && parts[0] == "vecpush" &&
                        parts[1] == pgo_sanitize(pulse) &&
                        parts[2] == pgo_sanitize(var))
                        pushes += kv.second;
                }
                if (spawns > 0 && ctx.spawn_decls[pv] == 1) {
                    long long avg = pushes / spawns;
                    if (avg > 8) {
                        long long want = avg > (1 << 24) ? (1 << 24) : avg;
                        auto member = std::make_shared<ASTNode>(
                            NodeKind::MemberExpr, "reserve");
                        member->children.push_back(
                            std::make_shared<ASTNode>(
                                NodeKind::Identifier, var));
                        auto call = std::make_shared<ASTNode>(
                            NodeKind::CallExpr);
                        call->children.push_back(member);
                        call->children.push_back(
                            std::make_shared<ASTNode>(
                                NodeKind::IntLit,
                                std::to_string(want)));
                        auto stmt = std::make_shared<ASTNode>(
                            NodeKind::ExprStmt);
                        stmt->children.push_back(call);
                        out.push_back(stmt);
                        ctx.matched_sites++;
                        int growths = 0;
                        for (long long c = 8; c < want; c *= 2)
                            growths++;
                        ctx.summary +=
                            "    vec presize: " + pulse + "." + var +
                            " avg length " + std::to_string(avg) +
                            " over " + std::to_string(spawns) +
                            " spawns -> reserve(" +
                            std::to_string(want) + "), one " +
                            std::to_string(want * 8) +
                            "-byte allocation (" +
                            std::to_string((want * 8 + 63) / 64) +
                            " cache lines) instead of ~" +
                            std::to_string(growths) +
                            " growth reallocations\n";
                    }
                }
            }
        }
    }
    block->children = std::move(out);
}

static void pgo_walk(ASTNodePtr n, const std::string& pulse,
                     PgoCtx& ctx) {
    if (!n) return;
    if (n->kind == NodeKind::PulseDecl ||
        n->kind == NodeKind::AsyncPulseDecl) {
        auto body = pgo_pulse_body(n);
        if (body) {
            if (ctx.generate &&
                n->kind == NodeKind::PulseDecl)
                body->children.insert(body->children.begin(),
                                      pgo_make_hit(ctx, pgo_pulse_key(n)));
            pgo_walk_block(body, n->value, ctx);
        }
        return;
    }
    if (n->kind == NodeKind::Block) {
        pgo_walk_block(n, pulse, ctx);
        return;
    }
    if (n->kind == NodeKind::ProbeStmt && n->children.size() > 1) {
        // children[0] is the subject; the rest are arms.
        std::vector<ASTNodePtr> arms(n->children.begin() + 1,
                                     n->children.end());
        bool all_arms = true;
        for (auto& a : arms)
            if (!a || a->kind != NodeKind::ProbeArm) all_arms = false;
        if (all_arms) {
            if (ctx.generate) {
                for (auto& arm : arms) {
                    auto body = pgo_pulse_body(arm);
                    if (body)
                        body->children.insert(
                            body->children.begin(),
                            pgo_make_hit(ctx, pgo_arm_key(arm)));
                }
            } else if (ctx.prof) {
                // First-match semantics: arms after a wildcard
                // are unreachable. They must be dropped BEFORE
                // reordering, never sorted back into reach —
                // moving the wildcard last while keeping them
                // would change what the program computes (found
                // by live-verifying the v0.3.0 release archive:
                // a wildcard-first probe changed result under
                // --pgo-use).
                std::vector<ASTNodePtr> live;
                for (auto& arm : arms) {
                    live.push_back(arm);
                    if (arm->value == "_") break;
                }
                bool literal = true;
                std::unordered_set<std::string> seen;
                for (auto& arm : live) {
                    if (!pgo_is_literal_pattern(arm->value) ||
                        !seen.insert(arm->value).second)
                        literal = false;
                }
                if (literal && live.size() > 1) {
                    auto hits_of = [&](const ASTNodePtr& arm) {
                        auto it = ctx.prof->hits.find(pgo_arm_key(arm));
                        return it == ctx.prof->hits.end()
                                   ? 0 : it->second;
                    };
                    std::vector<ASTNodePtr> sorted = live;
                    std::stable_sort(sorted.begin(), sorted.end(),
                        [&](const ASTNodePtr& a, const ASTNodePtr& b) {
                            if (a->value == "_") return false;
                            if (b->value == "_") return true;
                            return hits_of(a) > hits_of(b);
                        });
                    if (sorted != arms) {
                        ctx.matched_sites++;
                        ctx.summary += "    probe order:";
                        for (auto& arm : sorted)
                            ctx.summary += " " + arm->value + "(" +
                                std::to_string(hits_of(arm)) + ")";
                        ctx.summary +=
                            "  (hot arm first, wildcard last)\n";
                        n->children.resize(1);
                        n->children.insert(n->children.end(),
                                           sorted.begin(),
                                           sorted.end());
                    }
                }
            }
            for (auto& arm : arms) pgo_walk(arm, pulse, ctx);
            pgo_walk(n->children[0], pulse, ctx);
            return;
        }
    }
    for (auto& c : n->children) pgo_walk(c, pulse, ctx);
}

static void pgo_count_spawn_decls(ASTNodePtr n,
                                  const std::string& pulse,
                                  PgoCtx& ctx) {
    if (!n) return;
    std::string inner = pulse;
    if (n->kind == NodeKind::PulseDecl ||
        n->kind == NodeKind::AsyncPulseDecl)
        inner = n->value;
    std::string var;
    if (pgo_is_vec_spawn_decl(n, var) && !inner.empty())
        ctx.spawn_decls[inner + "|" + var]++;
    for (auto& c : n->children) pgo_count_spawn_decls(c, inner, ctx);
}

// ── Automatic capsule placement (region polymorphism) ────────
// Region inference in the Tofte–Talpin tradition: a loop body
// whose aggregate bindings are spawned inside the loop and
// never escape it is wrapped in an implicit capsule, so the
// per-iteration allocations bump-allocate and bulk-release
// instead of heap-allocating and freeing deterministically —
// the capsule_loop shape without writing `capsule`. Calls to
// pulses/methods whose inferred region summary is known,
// stores no parameter or self, touches no global storage, and
// crosses no unknown (closure/extern) boundary are
// region-polymorphic: they allocate into the iteration arena
// and cannot let an arena value outlive it, so helper-call
// loops qualify too. Any other shape that could let an arena
// value outlive the iteration — storing into an outside
// container, field or binding, returning it, an unknown or
// storing callee, a closure/task/extern, mutating an outside
// container (its growth would arena-allocate), or
// compound-appending an outside string — disqualifies the loop
// and it keeps today's heap behaviour. No new syntax, no
// lifetime annotations; --no-auto-capsule opts out, and
// --allocation-report lists placements and region signatures.
using RegionSummaries = std::unordered_map<
    std::string, xphage::sema::AnalysisResult::RegionSummary>;
struct AutoCapsuleCtx {
    bool apply = true;
    std::vector<std::string> placements;
    std::string pulse;
    // Aggregate binding names anywhere in the current pulse
    // (spawn-initialised), so a copy of an outside aggregate
    // into an outside binding is recognised as an escape.
    std::set<std::string> pulse_agg_names;
    // Declared types of pulse parameters, for method lookup.
    std::map<std::string, std::string> pulse_types;
    const RegionSummaries* regions = nullptr;
    // Bare method/pulse name -> summary key, "" when ambiguous.
    std::map<std::string, std::string> unique_by_bare;
};
static void ac_init_regions(AutoCapsuleCtx& ctx,
                            const RegionSummaries& regions) {
    ctx.regions = &regions;
    for (auto& kv : regions) {
        size_t cc = kv.first.rfind("::");
        if (cc == std::string::npos) continue;
        std::string bare = kv.first.substr(cc + 2);
        auto it = ctx.unique_by_bare.find(bare);
        if (it == ctx.unique_by_bare.end())
            ctx.unique_by_bare[bare] = kv.first;
        else if (it->second != kv.first)
            it->second = "";
    }
}
static bool ac_is_scalar_type(std::string t) {
    for (const char* q : {"ref ", "mut_ref ", "own "})
        if (t.rfind(q, 0) == 0) t = t.substr(std::string(q).size());
    static const std::set<std::string> kScalars = {
        "bool", "char", "void", "int", "float", "i8", "i16", "i32",
        "i64", "u8", "u16", "u32", "u64", "f32", "f64", "byte",
        "double", "usize", "isize"};
    return kScalars.count(t) > 0;
}
static bool ac_region_safe(
    const xphage::sema::AnalysisResult::RegionSummary* rs) {
    return rs && rs->known && !rs->calls_unknown &&
           rs->stores_params.empty() &&
           rs->stores_params_via_closure.empty() &&
           !rs->stores_self &&
           rs->thread_share < 2;
}

static std::string ac_root_name(const ASTNodePtr& n) {
    if (!n) return "";
    if (n->kind == NodeKind::Identifier) return n->value;
    if ((n->kind == NodeKind::MemberExpr ||
         n->kind == NodeKind::IndexExpr) && !n->children.empty())
        return ac_root_name(n->children[0]);
    return "";
}
static bool ac_contains_spawn(const ASTNodePtr& n) {
    if (!n) return false;
    if (n->kind == NodeKind::SpawnExpr) return true;
    for (auto& c : n->children) if (ac_contains_spawn(c)) return true;
    return false;
}
// Region summary for a call's callee, or nullptr when the
// callee is a closure value / unresolved / ambiguous method.
static const xphage::sema::AnalysisResult::RegionSummary*
ac_lookup_call(const AutoCapsuleCtx& ctx, const ASTNodePtr& callee,
               const std::map<std::string, std::string>& types) {
    if (!ctx.regions || !callee) return nullptr;
    auto find = [&](const std::string& key)
        -> const xphage::sema::AnalysisResult::RegionSummary* {
        auto it = ctx.regions->find(key);
        return it == ctx.regions->end() ? nullptr : &it->second;
    };
    if (callee->kind == NodeKind::Identifier) return find(callee->value);
    if (callee->kind == NodeKind::PathExpr) {
        if (auto* rs = find(callee->value)) return rs;
        size_t cc = callee->value.rfind("::");
        std::string bare = cc == std::string::npos
            ? callee->value : callee->value.substr(cc + 2);
        auto it = ctx.unique_by_bare.find(bare);
        return it != ctx.unique_by_bare.end() && !it->second.empty()
            ? find(it->second) : nullptr;
    }
    if (callee->kind == NodeKind::MemberExpr && !callee->children.empty()) {
        std::string root = ac_root_name(callee->children[0]);
        auto tit = types.find(root);
        if (tit != types.end()) {
            std::string t = tit->second;
            for (const char* q : {"ref ", "mut_ref ", "own "})
                if (t.rfind(q, 0) == 0) t = t.substr(std::string(q).size());
            size_t lt = t.find('<');
            if (lt != std::string::npos) t = t.substr(0, lt);
            if (auto* rs = find(t + "::" + callee->value)) return rs;
            size_t cc = t.rfind("::");
            if (cc != std::string::npos)
                if (auto* rs = find(t.substr(cc + 2) + "::" +
                                    callee->value))
                    return rs;
        }
        auto it = ctx.unique_by_bare.find(callee->value);
        return it != ctx.unique_by_bare.end() && !it->second.empty()
            ? find(it->second) : nullptr;
    }
    return nullptr;
}
// Does `n` let a loop-local aggregate value flow out? Scalar
// observations through read-only builtin methods (len/size/...)
// do not; a bare element/field read might be an aggregate copy
// allocated in the arena, so it counts.
static bool ac_escapes(const ASTNodePtr& n,
                       const std::set<std::string>& agg_inside,
                       const std::set<std::string>& agg_all,
                       const AutoCapsuleCtx& ctx,
                       const std::map<std::string, std::string>& types,
                       bool scalar_ctx = false) {
    if (!n) return false;
    static const std::set<std::string> kScalarMethods = {
        "len", "size", "is_empty", "has", "contains", "contains_key"};
    // In a scalar context (arithmetic/comparison operand) an
    // element read is a scalar observation, not an escape:
    // `total += v.get(j) % 13` cannot store the element.
    if (n->kind == NodeKind::BinaryOp) {
        for (auto& c : n->children)
            if (ac_escapes(c, agg_inside, agg_all, ctx, types, true)) return true;
        return false;
    }
    if (scalar_ctx && n->kind == NodeKind::IndexExpr)
        return n->children.size() >= 2 &&
               ac_escapes(n->children[1], agg_inside, agg_all, ctx, types);
    if (n->kind == NodeKind::CallExpr && !n->children.empty() &&
        n->children[0] && n->children[0]->kind == NodeKind::MemberExpr &&
        (kScalarMethods.count(n->children[0]->value) ||
         (scalar_ctx && (n->children[0]->value == "get" ||
                         n->children[0]->value == "at")))) {
        for (size_t i = 1; i < n->children.size(); i++)
            if (ac_escapes(n->children[i], agg_inside, agg_all, ctx, types))
                return true;
        return false;
    }
    if (n->kind == NodeKind::Identifier)
        return agg_inside.count(n->value) || agg_all.count(n->value);
    if (n->kind == NodeKind::SpawnExpr ||
        n->kind == NodeKind::TupleExpr)
        return true;  // fresh aggregate allocated in the arena
    if (n->kind == NodeKind::IndexExpr ||
        n->kind == NodeKind::MemberExpr) {
        std::string root = ac_root_name(n);
        if (agg_inside.count(root) || agg_all.count(root)) return true;
    }
    if (n->kind == NodeKind::CallExpr) {
        // Region-safe callee with a scalar result: arguments
        // cannot escape through a non-storing summary, and the
        // scalar itself is not an arena value.
        auto* rs = n->children.empty() ? nullptr
            : ac_lookup_call(ctx, n->children[0], types);
        if (ac_region_safe(rs) && ac_is_scalar_type(rs->return_type))
            return false;
        return true;  // aggregate/unknown result may be arena-owned
    }
    for (auto& c : n->children)
        if (ac_escapes(c, agg_inside, agg_all, ctx, types)) return true;
    return false;
}

static bool ac_loop_qualifies(const ASTNodePtr& loop,
                              const AutoCapsuleCtx& ctx,
                              std::vector<std::string>& bindings) {
    if (loop->children.size() < 2 || !loop->children[1] ||
        loop->children[1]->kind != NodeKind::Block)
        return false;
    const ASTNodePtr& body = loop->children[1];
    // Already explicitly capsule-wrapped: nothing to add.
    if (body->children.size() == 1 && body->children[0] &&
        body->children[0]->kind == NodeKind::CapsuleBlock)
        return false;
    std::set<std::string> declared, agg_inside;
    std::map<std::string, std::string> types = ctx.pulse_types;
    bool profitable = false;
    if (loop->kind == NodeKind::ForStmt && !loop->value.empty())
        declared.insert(loop->value);
    std::function<void(const ASTNodePtr&, int)> collect =
        [&](const ASTNodePtr& n, int nested_loops) {
            if (!n) return;
            if (n->kind == NodeKind::PulseDecl ||
                n->kind == NodeKind::AsyncPulseDecl ||
                n->kind == NodeKind::LambdaExpr)
                return;
            if ((n->kind == NodeKind::AtomDecl ||
                 n->kind == NodeKind::ShadowDecl) && !n->value.empty()) {
                declared.insert(n->value);
                if (!n->extra.empty()) types[n->value] = n->extra;
                bool spawn = !n->children.empty() &&
                             ac_contains_spawn(n->children[0]);
                if (spawn && types[n->value].empty()) {
                    std::function<void(const ASTNodePtr&)> find_ty =
                        [&](const ASTNodePtr& m) {
                            if (!m || !types[n->value].empty()) return;
                            if (m->kind == NodeKind::SpawnExpr)
                                types[n->value] = m->value;
                            for (auto& c : m->children) find_ty(c);
                        };
                    find_ty(n->children[0]);
                }
                // A binding built by a region-safe allocating
                // pulse (`atom row = build()`) is arena-owned
                // exactly like a spawn inside the loop.
                bool call_agg = false;
                if (!n->children.empty() && n->children[0] &&
                    n->children[0]->kind == NodeKind::CallExpr &&
                    !n->children[0]->children.empty()) {
                    auto* rs = ac_lookup_call(
                        ctx, n->children[0]->children[0], types);
                    if (ac_region_safe(rs) &&
                        !ac_is_scalar_type(rs->return_type)) {
                        call_agg = true;
                        if (types[n->value].empty())
                            types[n->value] = rs->return_type;
                    }
                }
                bool agg_type = n->extra.rfind("Vec<", 0) == 0 ||
                                n->extra.rfind("Map<", 0) == 0 ||
                                n->extra.rfind("Set<", 0) == 0;
                // Any aggregate-typed binding, or one copied
                // from an aggregate, is arena-owned for escape
                // purposes even when it is not itself the
                // profitability evidence.
                bool agg_decl = spawn || agg_type || call_agg ||
                    (!n->extra.empty() &&
                     !ac_is_scalar_type(n->extra)) ||
                    (!n->children.empty() && n->children[0] &&
                     (agg_inside.count(ac_root_name(n->children[0])) ||
                      ctx.pulse_agg_names.count(
                          ac_root_name(n->children[0]))));
                if (agg_decl) agg_inside.insert(n->value);
                if (spawn || agg_type || call_agg) {
                    agg_inside.insert(n->value);
                    bindings.push_back(n->value);
                    // Profitability bound: an arena wins on
                    // allocation churn (many small aggregates /
                    // strings per iteration), not on one large
                    // scalar Vec whose growth reallocations
                    // would copy through the arena (measured:
                    // vec_push 246ms heap vs 336ms auto-capsule;
                    // capsule_loop shape 31ms heap vs 18ms
                    // arena). Require churn evidence: a
                    // str/aggregate-element container, a
                    // Map/Set/forge, several aggregate
                    // bindings, or a spawn inside a nested loop.
                    std::string ty = types[n->value];
                    if (ty.empty() && spawn) {
                        std::function<void(const ASTNodePtr&)> find_ty =
                            [&](const ASTNodePtr& m) {
                                if (!m || !ty.empty()) return;
                                if (m->kind == NodeKind::SpawnExpr)
                                    ty = m->value;
                                for (auto& c : m->children) find_ty(c);
                            };
                        find_ty(n->children[0]);
                    }
                    bool scalar_vec =
                        ty.rfind("Vec<", 0) == 0 &&
                        ty.find("str") == std::string::npos &&
                        ty.find('<', 4) == std::string::npos;
                    if (!scalar_vec || nested_loops > 0)
                        profitable = true;
                }
            }
            if (n->kind == NodeKind::ForStmt && !n->value.empty()) {
                declared.insert(n->value);
                if (!n->children.empty() && n->children[0] &&
                    (agg_inside.count(ac_root_name(n->children[0])) ||
                     ctx.pulse_agg_names.count(
                         ac_root_name(n->children[0]))))
                    agg_inside.insert(n->value);
            }
            if (n->kind == NodeKind::ProbeStmt &&
                !n->children.empty() && n->children[0]) {
                // Payload bindings of a loop-local aggregate
                // subject are arena values: `cur = x` where x
                // came out of a loop-local Option must count
                // as an escape, not slip past by name.
                std::string root = ac_root_name(n->children[0]);
                bool subject_agg = agg_inside.count(root) ||
                    ctx.pulse_agg_names.count(root) ||
                    n->children[0]->kind == NodeKind::CallExpr;
                if (subject_agg)
                    for (size_t i = 1; i < n->children.size(); i++) {
                        auto& arm = n->children[i];
                        if (!arm) continue;
                        auto bit = arm->attrs.find("bindings");
                        if (bit == arm->attrs.end()) continue;
                        size_t start = 0;
                        while (start <= bit->second.size()) {
                            size_t comma = bit->second.find(',', start);
                            std::string name = bit->second.substr(
                                start, comma == std::string::npos
                                           ? std::string::npos
                                           : comma - start);
                            if (!name.empty()) {
                                declared.insert(name);
                                agg_inside.insert(name);
                            }
                            if (comma == std::string::npos) break;
                            start = comma + 1;
                        }
                    }
            }
            int inner = nested_loops +
                ((n->kind == NodeKind::WhileStmt ||
                  n->kind == NodeKind::ForStmt) ? 1 : 0);
            for (auto& c : n->children) collect(c, inner);
        };
    collect(body, 0);
    if (agg_inside.empty()) return false;
    if (!profitable && agg_inside.size() < 2) return false;

    static const std::set<std::string> kBuiltinMethods = {
        "push", "pop", "set", "clear", "remove", "remove_at",
        "reserve", "add", "insert", "sort", "reverse", "len",
        "size", "is_empty", "has", "contains", "contains_key",
        "get", "at", "get_or", "keys", "values", "to_vec",
        "upper", "lower", "trim", "split", "starts_with",
        "ends_with", "replace", "clone", "first", "last"};
    static const std::set<std::string> kReadOnlyMethods = {
        "len", "size", "is_empty", "has", "contains",
        "contains_key", "get", "at", "get_or", "keys", "values",
        "to_vec", "upper", "lower", "trim", "split",
        "starts_with", "ends_with", "replace", "clone",
        "first", "last"};
    bool ok = true;
    std::function<void(const ASTNodePtr&)> scan =
        [&](const ASTNodePtr& n) {
            if (!n || !ok) return;
            switch (n->kind) {
                case NodeKind::CapsuleBlock:
                case NodeKind::LambdaExpr:
                case NodeKind::PulseDecl:
                case NodeKind::AsyncPulseDecl:
                case NodeKind::QuantumStmt:
                case NodeKind::VortexStmt:
                case NodeKind::BypassStmt:
                case NodeKind::ProcExpr:
                case NodeKind::YieldStmt:
                case NodeKind::AwaitExpr:
                case NodeKind::PropagateExpr:
                case NodeKind::UnsafeBlock:
                case NodeKind::EmitStmt:
                case NodeKind::AbsorbStmt:
                    ok = false; return;
                case NodeKind::ReturnStmt:
                    if (!n->children.empty() && n->children[0] &&
                        ac_escapes(n->children[0], agg_inside,
                                   ctx.pulse_agg_names, ctx, types))
                        ok = false;
                    break;
                case NodeKind::AssignExpr: {
                    if (n->children.size() < 2) { ok = false; return; }
                    auto& target = n->children[0];
                    auto& rhs = n->children[1];
                    bool compound = !n->value.empty() && n->value != "=";
                    std::string root = ac_root_name(target);
                    bool target_inside = declared.count(root) > 0;
                    if (target->kind == NodeKind::Identifier) {
                        if (!target_inside &&
                            ac_escapes(rhs, agg_inside,
                                       ctx.pulse_agg_names, ctx, types))
                            ok = false;
                        // Assigning any aggregate value into an
                        // outside aggregate binding stores an
                        // arena copy/buffer beyond the iteration
                        // (the json_at_path shape: `cur = x`
                        // inside the loop, returned after it).
                        if (!target_inside && !compound) {
                            auto tit = types.find(root);
                            if (tit != types.end() &&
                                !tit->second.empty() &&
                                !ac_is_scalar_type(tit->second))
                                ok = false;
                        }
                        // `outside_str += ...` grows an outside
                        // buffer inside the arena.
                        if (!target_inside && compound &&
                            (ac_contains_spawn(rhs) ||
                             rhs->kind == NodeKind::StringLit ||
                             rhs->kind == NodeKind::FStringLit))
                            ok = false;
                    } else {
                        // Store into a field/element: only into a
                        // loop-local container.
                        if (!target_inside) ok = false;
                    }
                    break;
                }
                case NodeKind::CallExpr: {
                    if (n->children.empty() || !n->children[0]) {
                        ok = false; return;
                    }
                    auto& callee = n->children[0];
                    // Builtin collection/str method on a
                    // loop-local (or read-only outside) receiver.
                    if (callee->kind == NodeKind::MemberExpr &&
                        kBuiltinMethods.count(callee->value) &&
                        !ac_lookup_call(ctx, callee, types)) {
                        std::string root = callee->children.empty()
                            ? "" : ac_root_name(callee->children[0]);
                        if (!declared.count(root) &&
                            !kReadOnlyMethods.count(callee->value))
                            ok = false;  // mutating outside container
                        break;
                    }
                    // Region-polymorphic call: a pulse/method
                    // whose inferred summary stores nothing,
                    // touches no globals, and crosses no unknown
                    // boundary allocates into the iteration
                    // arena safely. Mutating an outside
                    // aggregate through it would arena-allocate
                    // that aggregate's growth, so a mutated
                    // mut_ref/own argument (and a mutated
                    // receiver) must be loop-local.
                    auto* rs = ac_lookup_call(ctx, callee, types);
                    if (!ac_region_safe(rs)) { ok = false; return; }
                    if (callee->kind == NodeKind::MemberExpr &&
                        !callee->children.empty() && rs->mutates_self) {
                        std::string root =
                            ac_root_name(callee->children[0]);
                        if (!declared.count(root)) ok = false;
                    }
                    // Region-relative stores: the target
                    // container must be loop-local, or an arena
                    // argument would be stored outside.
                    for (auto& kv : rs->stores_params_into)
                        for (int tj : kv.second) {
                            std::string root;
                            if (tj == -1 &&
                                callee->kind == NodeKind::MemberExpr &&
                                !callee->children.empty())
                                root = ac_root_name(callee->children[0]);
                            else if (tj >= 0 &&
                                     (size_t)tj + 1 < n->children.size())
                                root = ac_root_name(n->children[tj + 1]);
                            if (!declared.count(root)) ok = false;
                        }
                    for (size_t i = 1; i < n->children.size(); i++) {
                        size_t pi = i - 1;
                        if (pi >= rs->param_types.size()) continue;
                        const std::string& pt = rs->param_types[pi];
                        bool own = pt.rfind("own ", 0) == 0;
                        bool mut = pt.rfind("mut_ref ", 0) == 0 &&
                                   rs->mutates_params.count((int)pi);
                        if ((own || mut) && !ac_is_scalar_type(pt)) {
                            std::string root =
                                ac_root_name(n->children[i]);
                            if (!declared.count(root)) ok = false;
                        }
                    }
                    break;
                }
                default: break;
            }
            for (auto& c : n->children) scan(c);
        };
    scan(body);
    return ok;
}

static void ac_walk(ASTNodePtr n, AutoCapsuleCtx& ctx) {
    if (!n) return;
    if (n->kind == NodeKind::PulseDecl ||
        n->kind == NodeKind::AsyncPulseDecl) {
        AutoCapsuleCtx inner = ctx;
        inner.pulse = n->value;
        inner.placements.clear(); // appended back below, not inherited
        inner.pulse_agg_names.clear();
        inner.pulse_types.clear();
        for (auto& c : n->children)
            if (c && c->kind == NodeKind::FieldDecl &&
                !c->value.empty() && !c->extra.empty())
                inner.pulse_types[c->value] = c->extra;
        std::function<void(const ASTNodePtr&)> collect =
            [&](const ASTNodePtr& m) {
                if (!m) return;
                if ((m->kind == NodeKind::AtomDecl ||
                     m->kind == NodeKind::ShadowDecl) &&
                    !m->value.empty()) {
                    if (!m->extra.empty())
                        inner.pulse_types[m->value] = m->extra;
                    if (!m->children.empty() &&
                        ac_contains_spawn(m->children[0])) {
                        inner.pulse_agg_names.insert(m->value);
                        if (inner.pulse_types[m->value].empty() &&
                            m->children[0]->kind == NodeKind::SpawnExpr)
                            inner.pulse_types[m->value] =
                                m->children[0]->value;
                    }
                    if (!m->extra.empty() &&
                        !ac_is_scalar_type(m->extra))
                        inner.pulse_agg_names.insert(m->value);
                }
                for (auto& c : m->children) collect(c);
            };
        collect(n);
        for (auto& c : n->children) ac_walk(c, inner);
        ctx.placements.insert(ctx.placements.end(),
                              inner.placements.begin(),
                              inner.placements.end());
        return;
    }
    if (n->kind == NodeKind::WhileStmt ||
        n->kind == NodeKind::ForStmt) {
        std::vector<std::string> bindings;
        if (ac_loop_qualifies(n, ctx, bindings)) {
            std::string names;
            for (size_t i = 0; i < bindings.size(); i++)
                names += (i ? ", " : "") + bindings[i];
            ctx.placements.push_back(
                "  auto-capsule: " +
                (ctx.pulse.empty() ? std::string("<top-level>")
                                   : ctx.pulse) +
                " loop at line " + std::to_string(n->span.line) +
                " (" + names + ") -> arena, bulk release per "
                "iteration\n");
            if (ctx.apply) {
                auto inner = std::make_shared<ASTNode>(
                    NodeKind::Block);
                inner->span = n->children[1]->span;
                inner->children = n->children[1]->children;
                auto capsule = std::make_shared<ASTNode>(
                    NodeKind::CapsuleBlock, "auto", n->span.line);
                capsule->span = n->span;
                capsule->children.push_back(inner);
                n->children[1]->children = {capsule};
            }
            return;  // outer wrap covers inner loops
        }
    }
    for (auto& c : n->children) ac_walk(c, ctx);
}

static std::string auto_capsule_report(
        Program& prog, const RegionSummaries& regions) {
    AutoCapsuleCtx ctx;
    ac_init_regions(ctx, regions);
    ctx.apply = false;
    for (auto& n : prog) ac_walk(n, ctx);
    if (ctx.placements.empty()) return "";
    std::string out = "  automatic capsule placement "
                      "(region inference):\n";
    for (auto& p : ctx.placements) out += p;
    return out;
}
static void apply_auto_capsule(Program& prog,
                               const CompileConfig& cfg,
                               const RegionSummaries& regions) {
    if (!cfg.auto_capsule) return;
    AutoCapsuleCtx ctx;
    ac_init_regions(ctx, regions);
    ctx.apply = true;
    for (auto& n : prog) ac_walk(n, ctx);
    if (cfg.verbose)
        for (auto& p : ctx.placements) std::cout << "[capsule]" << p;
}

// Apply --pgo-generate / --pgo-use to the merged program.
// Returns false (with res.errors filled) on a bad profile or a
// missing entry point; a no-op returning true when neither flag
// is set.
static bool apply_pgo(Program& prog, const CompileConfig& cfg,
                      CompileResult& res) {
    g_pgo_summary.clear();
    if (cfg.pgo_generate.empty() && cfg.pgo_use.empty()) return true;
    if (!cfg.pgo_generate.empty() && !cfg.pgo_use.empty()) {
        res.errors.push_back(
            "--pgo-generate and --pgo-use are separate builds: "
            "train first, then rebuild with the profile");
        return false;
    }
    PgoCtx ctx;
    ctx.generate = !cfg.pgo_generate.empty();
    PgoProfile prof;
    if (!ctx.generate) {
        std::string err;
        if (!pgo_load_profile(cfg.pgo_use, prof, err)) {
            res.errors.push_back(err);
            return false;
        }
        ctx.prof = &prof;
        for (auto& kv : prof.hits) {
            auto parts = pgo_split_key(kv.first);
            if (parts.size() >= 2 && parts[0] == "pulse")
                ctx.pulse_hits[parts[1]] += kv.second;
        }
    }
    for (auto& n : prog) pgo_count_spawn_decls(n, "", ctx);
    for (auto& n : prog) pgo_walk(n, "", ctx);

    if (ctx.generate) {
        ASTNodePtr main_body;
        std::set<std::string> have_extern;
        for (auto& n : prog) {
            if (!n) continue;
            if (n->kind == NodeKind::ExternDecl)
                have_extern.insert(n->value);
            if (n->kind == NodeKind::PulseDecl && n->value == "main")
                main_body = pgo_pulse_body(n);
        }
        if (!main_body) {
            res.errors.push_back(
                "--pgo-generate needs a pulse main() entry point "
                "to arm the profile counters");
            return false;
        }
        // Arm, then register every site id -> key once; hits
        // after that are bare counter increments.
        std::vector<ASTNodePtr> prologue;
        prologue.push_back(pgo_make_call("xprt_pgo_init",
            {std::make_shared<ASTNode>(NodeKind::StringLit,
                                      cfg.pgo_generate)}));
        for (size_t id = 0; id < ctx.site_keys.size(); id++)
            prologue.push_back(pgo_make_call("xprt_pgo_register",
                {std::make_shared<ASTNode>(NodeKind::IntLit,
                                          std::to_string(id)),
                 std::make_shared<ASTNode>(NodeKind::StringLit,
                                          ctx.site_keys[id])}));
        main_body->children.insert(main_body->children.begin(),
                                   prologue.begin(), prologue.end());
        if (!have_extern.count("xprt_pgo_init"))
            prog.insert(prog.begin(), pgo_make_extern(
                "xprt_pgo_init", {{"s", "str"}}));
        if (!have_extern.count("xprt_pgo_register"))
            prog.insert(prog.begin(), pgo_make_extern(
                "xprt_pgo_register", {{"id", "int"}, {"s", "str"}}));
        if (!have_extern.count("xprt_pgo_hit_id"))
            prog.insert(prog.begin(), pgo_make_extern(
                "xprt_pgo_hit_id", {{"id", "int"}}));
        if (cfg.verbose)
            std::cout << "[pgo] training build: profile -> "
                      << cfg.pgo_generate << "\n";
        return true;
    }

    // Hot-pulse layout: order top-level pulses by measured
    // entry count, hot first, in the slots pulses already
    // occupy (globals and other declarations keep their place;
    // main stays where it is). Declaration order carries no
    // semantics in XPhage, so this is pure code layout.
    {
        std::vector<size_t> slots;
        std::vector<ASTNodePtr> pulses;
        for (size_t i = 0; i < prog.size(); i++) {
            auto& n = prog[i];
            if (n && n->kind == NodeKind::PulseDecl &&
                n->value != "main") {
                slots.push_back(i);
                pulses.push_back(n);
            }
        }
        auto hits_of = [&](const ASTNodePtr& p) {
            auto it = ctx.pulse_hits.find(pgo_sanitize(p->value));
            return it == ctx.pulse_hits.end() ? 0 : it->second;
        };
        std::vector<ASTNodePtr> sorted = pulses;
        std::stable_sort(sorted.begin(), sorted.end(),
            [&](const ASTNodePtr& a, const ASTNodePtr& b) {
                return hits_of(a) > hits_of(b);
            });
        if (sorted != pulses) {
            ctx.matched_sites++;
            for (size_t i = 0; i < slots.size(); i++)
                prog[slots[i]] = sorted[i];
        }
        std::vector<std::pair<long long, std::string>> hot;
        for (auto& kv : ctx.pulse_hits) hot.push_back({kv.second, kv.first});
        std::sort(hot.begin(), hot.end(),
                  [](auto& a, auto& b) { return a.first > b.first; });
        std::string head = "  profile-guided layout/allocation "
                           "(Lysogen Phase 7 PGO, profile: " +
                           cfg.pgo_use + ")\n";
        if (!hot.empty()) {
            head += "    hot pulses:";
            for (size_t i = 0; i < hot.size() && i < 8; i++)
                head += " " + hot[i].second + "(" +
                        std::to_string(hot[i].first) + ")";
            head += "\n";
        }
        for (auto& kv : prof.alloc)
            head += "    alloc " + kv.first + " = " +
                    std::to_string(kv.second) + "\n";
        if (prof.alloc.count("capsule_peak_bytes"))
            head += "    capsule peak working set: " +
                std::to_string(
                    (prof.alloc["capsule_peak_bytes"] + 63) / 64) +
                " cache lines\n";
        g_pgo_summary = head + ctx.summary;
        if (ctx.summary.empty())
            g_pgo_summary +=
                "    no presize/arm-order decision met its "
                "threshold in this profile\n";
    }
    if (ctx.matched_sites == 0 && ctx.pulse_hits.empty())
        res.warnings.push_back(
            "--pgo-use: profile matched no site in this program "
            "(stale profile?); building un-guided");
    if (cfg.verbose) std::cout << g_pgo_summary;
    return true;
}

// ── Layout report (Lysogen Phase 5) ───────────────────────────
// Compiler-controlled data layout, made visible: native word
// layout per forge/enum, field-access counts from the program
// (hot/cold evidence), AoS -> SoA candidates where a Vec<Forge>
// is swept, the stable FFI layout contract for forges crossing
// an extern boundary, small string/vector inline storage, SIMD
// alignment of the element stream, and how many bounds checks
// the proof pass eliminated. The compiler never reorders
// fields today: declaration order IS the layout on every
// backend, which is what makes the FFI/serialization contract
// stable; the report shows where a split would pay.
static std::string build_layout_report(
        const Program& prog,
        const xphage::ir::IRModule& ir) {
    using namespace xphage::ir;
    // Field-access counts + Vec<Forge> use + extern crossings,
    // from one AST walk.
    std::unordered_map<std::string, int> member_uses;
    std::unordered_set<std::string> vec_elems;
    std::unordered_set<std::string> extern_types;
    std::function<void(const ASTNodePtr&, bool)> walk =
        [&](const ASTNodePtr& n, bool in_extern) {
            if (!n) return;
            bool ext = in_extern || n->kind == NodeKind::ExternDecl;
            if (n->kind == NodeKind::MemberExpr && !n->value.empty())
                member_uses[n->value]++;
            for (const std::string* s : {&n->value, &n->extra, &n->extra2}) {
                size_t pos = 0;
                while ((pos = s->find("Vec<", pos)) != std::string::npos) {
                    size_t end = s->find_first_of(",>", pos + 4);
                    if (end != std::string::npos)
                        vec_elems.insert(s->substr(pos + 4, end - pos - 4));
                    pos += 4;
                }
                if (ext && !s->empty()) extern_types.insert(*s);
            }
            for (auto& c : n->children) walk(c, ext);
        };
    for (auto& n : prog) walk(n, false);

    auto type_name_of = [](const IRParam& p) {
        if (!p.type_name.empty()) return p.type_name;
        switch (p.type) {
            case IRType::I64: return std::string("int");
            case IRType::F64: return std::string("float");
            case IRType::Bool: return std::string("bool");
            case IRType::String: return std::string("str");
            case IRType::Ptr: return std::string("*mut int");
            default: return std::string("auto");
        }
    };
    auto is_scalar = [](const std::string& t) {
        static const std::unordered_set<std::string> kScalars = {
            "int", "float", "bool", "char",
            "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64",
            "isize", "usize", "f32", "f64"};
        return kScalars.count(t) > 0 || t.rfind("*", 0) == 0;
    };
    // C layout size/align for an FFI-representable field type;
    // -1 when the type cannot cross an extern boundary.
    std::function<int(const std::string&, int&)> c_size =
        [&](const std::string& t, int& align) -> int {
            align = 8;
            if (t == "i8" || t == "u8" || t == "bool" || t == "char") {
                align = 1; return 1;
            }
            if (t == "i16" || t == "u16") { align = 2; return 2; }
            if (t == "i32" || t == "u32" || t == "f32") {
                align = 4; return 4;
            }
            if (t == "int" || t == "float" || t == "i64" || t == "u64" ||
                t == "isize" || t == "usize" || t == "f64" ||
                t.rfind("*", 0) == 0)
                return 8;
            for (auto& d : ir.types) {
                if (d.name != t || d.is_abstract) continue;
                int off = 0, max_align = 1;
                for (auto& f : d.fields) {
                    int fa = 8;
                    int fs = c_size(type_name_of(f), fa);
                    if (fs < 0) return -1;
                    off = (off + fa - 1) / fa * fa + fs;
                    if (fa > max_align) max_align = fa;
                }
                align = max_align;
                return (off + max_align - 1) / max_align * max_align;
            }
            return -1;
        };

    std::string out = "XPhage layout report (Lysogen Phase 5)\n";
    out += "  native layout: one 8-byte word per field/payload, "
           "declaration order on every backend (never reordered)\n";
    bool any = false;
    for (auto& d : ir.types) {
        if (d.is_abstract) continue;
        any = true;
        int words = d.fields.empty() ? 1 : (int)d.fields.size();
        int bytes = words * 8;
        int lines = (bytes + 63) / 64;
        bool flat = true;
        for (auto& f : d.fields)
            if (!is_scalar(type_name_of(f))) flat = false;
        out += "  forge " + d.name + ": " + std::to_string(bytes) +
               " bytes (" + std::to_string(words) + " words, " +
               std::to_string(lines) + " cache line" +
               (lines == 1 ? "" : "s") + ")" +
               (flat ? ", flat scalar block (memcpy clone/free)" : "") +
               "\n";
        std::vector<std::pair<int, std::string>> hot, cold;
        for (size_t i = 0; i < d.fields.size(); i++) {
            auto& f = d.fields[i];
            int uses = 0;
            auto it = member_uses.find(f.name);
            if (it != member_uses.end()) uses = it->second;
            out += "    +" + std::to_string(i * 8) + " " + f.name +
                   ": " + type_name_of(f) + "  accesses=" +
                   std::to_string(uses) + "\n";
            (uses > 0 ? hot : cold).push_back({uses, f.name});
        }
        if (bytes > 64 && !cold.empty() && !hot.empty()) {
            out += "    hot/cold split candidate: hot {";
            for (size_t i = 0; i < hot.size(); i++)
                out += (i ? ", " : "") + hot[i].second;
            out += "} cold {";
            for (size_t i = 0; i < cold.size(); i++)
                out += (i ? ", " : "") + cold[i].second;
            out += "} — cold fields drag cache lines on every sweep\n";
        }
        if (vec_elems.count(d.name) && d.fields.size() >= 3) {
            out += "    SoA candidate: Vec<" + d.name +
                   "> is array-of-structs; column layout {";
            for (size_t i = 0; i < d.fields.size(); i++)
                out += (i ? ", " : "") + std::string("Vec<") +
                       type_name_of(d.fields[i]) + "> " +
                       d.fields[i].name;
            out += "} streams one field per cache line "
                   "(unit-stride, SIMD-friendly)\n";
        }
        // Stable FFI contract when this forge crosses extern.
        bool crosses = false;
        for (auto& s : extern_types)
            if (s.find(d.name) != std::string::npos) crosses = true;
        if (crosses) {
            int align = 8;
            int sz = c_size(d.name, align);
            if (sz >= 0) {
                out += "    FFI layout contract (stable): C struct, " +
                       std::to_string(sz) + " bytes, align " +
                       std::to_string(align) + ", fields:";
                int off = 0;
                for (auto& f : d.fields) {
                    int fa = 8;
                    int fs = c_size(type_name_of(f), fa);
                    off = (off + fa - 1) / fa * fa;
                    out += " " + f.name + "@" + std::to_string(off);
                    off += fs;
                }
                out += "\n";
            }
        }
    }
    for (auto& e : ir.enums) {
        any = true;
        size_t mx = 0;
        bool flat = true;
        for (auto& v : e.variants) {
            mx = std::max(mx, v.payload.size());
            for (auto& pl : v.payload)
                if (!is_scalar(type_name_of(pl))) flat = false;
        }
        int words = 1 + (int)mx;
        out += "  enum " + e.name + ": " +
               std::to_string(words * 8) + " bytes (tag + " +
               std::to_string(mx) + " payload words)" +
               (flat ? ", flat scalar block (memcpy clone/free)" : "") +
               "\n";
    }
    if (!any) out += "  no forge/enum declarations\n";
    out += "  runtime layout:\n";
    out += "    Vec<T>: small-vector inline storage — header + "
           "first 8 elements in one allocation, element stream "
           "16-byte aligned (SIMD-friendly); growth moves to its "
           "own block, clone is one allocation\n";
    out += "    str: header + inline buffer in one allocation "
           "(capacity >= 16), copies are independent buffers\n";
    out += "    World<T>: struct-of-arrays slot table "
           "(slots/generations/free_list columns; hot generation "
           "column split from cold free list)\n";
    auto bce_e = ir.meta.find("bce_eliminated");
    auto bce_t = ir.meta.find("bce_total_gets");
    if (bce_e != ir.meta.end() && bce_t != ir.meta.end())
        out += "  proof-based check elimination: " + bce_e->second +
               " of " + bce_t->second +
               " Vec index bounds checks proven redundant and "
               "removed (the rest keep their panic contract)\n";
    out += "  FFI/serialization contract: declaration order is "
           "the layout; the compiler does not reorder fields, so "
           "extern C structs and stored formats stay stable\n";
    if (!g_pgo_summary.empty()) out += g_pgo_summary;
    return out;
}


CompileResult compile(const CompileConfig& cfg) {
    // Declarative .xui (fusion Name { ... }) lowers in the
    // compiler; route through the multi-file path, which also
    // synthesizes a screenshot main when the build has none.
    if (cfg.source_path.size() > 4 &&
        cfg.source_path.substr(cfg.source_path.size() - 4) == ".xui" &&
        is_declarative_xui(read_file(cfg.source_path)))
        return compile_multi({cfg.source_path}, cfg);
    auto t0 = std::chrono::steady_clock::now();
    CompileResult res;

    // 1. Read source
    std::string src = read_file(cfg.source_path);
    if (src.empty()) {
        res.errors.push_back("Cannot open: " + cfg.source_path);
        return res;
    }

    // 2. Lex
    xphage::lexer::Lexer lexer(src, cfg.source_path);
    auto tokens = lexer.tokenize();
    for (auto& e : lexer.errors())
        res.errors.push_back(cfg.source_path + ":" +
            std::to_string(e.line) + ":" + std::to_string(e.col) +
            ": error[XP1000]: " + e.message);
    if (lexer.has_errors()) return res;
    if (cfg.verbose)
        std::cout << "[lex] " << tokens.size() << " tokens\n";

    // 3. Parse
    xphage::parse::Parser parser(tokens, cfg.source_path);
    auto ast = parser.parse();
    for (auto& e : parser.errors())
        res.errors.push_back(cfg.source_path + ":" +
            std::to_string(e.line) + ":" + std::to_string(e.col) +
            ": error[XP1000]: " + e.message);
    if (parser.has_errors()) return res;
    if (cfg.verbose) std::cout << "[parse] " << ast.size() << " top-level nodes\n";

    // Resolve `~link "math"` etc. — same as compile_xp(), see there
    // for the full rationale.
    auto stdlib_decls = resolve_stdlib_links(ast, cfg.library_path, res.errors);
    if (!stdlib_decls.empty()) {
        ast.insert(ast.begin(), stdlib_decls.begin(), stdlib_decls.end());
    }
    if (!res.errors.empty()) return res;
    if (!synthesize_realm_main(ast, res.errors)) return res;
    if (!apply_zone_analysis(ast, cfg, res)) return res;

    // 4. AST dump
    if (cfg.emit == EmitKind::AST) {
        std::string out_path = cfg.output_path + ".ast";
        std::ofstream out(out_path);
        out << "; XPhage AST — " << cfg.source_path << "\n";
        std::function<void(const ASTNodePtr&,int)> dump =
            [&](const ASTNodePtr& n, int d) {
                if (!n) return;
                out << std::string(d*2,' ')
                    << "[" << (int)n->kind << "] " << n->value;
                if (!n->extra.empty())  out << " : " << n->extra;
                if (!n->extra2.empty()) out << " -> " << n->extra2;
                out << "\n";
                for (auto& c : n->children) dump(c, d+1);
            };
        for (auto& s : ast) dump(s, 0);
        res.success     = true;
        res.output_path = out_path;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    // ── Semantic Analysis ────────────────────────────────────────
    // See compile_xp() for the full rationale — same standalone
    // pass, same diagnostic formatting.
    RegionSummaries region_summaries;
    {
        xphage::sema::canonicalize_type_names(ast);   // i64/f64/byte -> int/float/u8
        xphage::sema::expand_traits(ast);   // nexus default methods + `Self`
        xphage::sema::SemanticAnalyzer analyzer(src);
        auto analysis = analyzer.analyze(ast);
        region_summaries = analysis.region_summaries;
        for (auto& d : analysis.diagnostics) {
            std::string source_line;
            if (!d.span.file.empty()) {
                std::ifstream f(d.span.file);
                std::string line;
                uint32_t ln = 1;
                while (std::getline(f, line)) {
                    if (ln == d.span.line) { source_line = line; break; }
                    ln++;
                }
            }
            std::string formatted = xphage::diag::format_diagnostic(d, source_line, true);
            if (d.severity == xphage::diag::Severity::Error) {
                res.errors.push_back(formatted);
            } else if (cfg.emit_warnings) {
                res.warnings.push_back(formatted);
            }
        }
        if (!analysis.ok) return res;
        if (cfg.allocation_report) {
            std::cout << analysis.allocation_report << auto_capsule_report(ast, region_summaries);
            res.success = true;
            return res;
        }
    }

    apply_auto_capsule(ast, cfg, region_summaries);

    // ── Monomorphization ─────────────────────────────────────────
    // Runs after semantic analysis (which validated every generic
    // declaration's body once, generically, and bound-checked every
    // call site against its type parameters) and before IR lowering
    // — see monomorphize.hpp's own comment for the full rationale.
    // Replaces `ast` with a version containing zero generic
    // declarations: every generic pulse/forge/enum has become one
    // concrete specialization per distinct set of type arguments
    // actually used, and every call/construction site has been
    // rewritten to reference the right one. IR lowering and both
    // codegen backends need no generics-specific handling as a
    // result — they see exactly the same shape of program they
    // always have.
    {
        auto mono = xphage::generics::monomorphize(ast);
        ast = std::move(mono.program);
        for (auto& e : mono.errors) res.errors.push_back(e.message);
        if (!mono.errors.empty()) return res;
        xphage::sema::lower_assoc_functions(ast);   // Type::fn() -> free function
        // Sized numeric types: canonical names, literal typing, strictness
        // errors, and the per-expression annotations every backend reads.
        if (report_pass_diagnostics(xphage::sema::annotate_numeric_types(ast), res, cfg.emit_warnings))
            return res;
    }

    // Lysogen Phase 7 PGO: instrument or apply the profile on
    // the shared AST, before any backend sees the program.
    if (!apply_pgo(ast, cfg, res)) return res;

    // 5. IR lowering
    std::string mod_name = cfg.source_path.substr(cfg.source_path.find_last_of("/\\")+1);
    auto ir_mod = xphage::middle::lower_to_ir(ast, mod_name);

    if (cfg.layout_report) {
        std::cout << build_layout_report(ast, ir_mod);
        res.success = true;
        return res;
    }
    if (cfg.emit == EmitKind::IR) {
        std::string ir_text  = xphage::middle::dump_ir(ir_mod);
        std::string out_path = cfg.output_path + ".xpir";
        std::ofstream out(out_path); out << ir_text;
        res.success     = true;
        res.output_path = out_path;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    // 6. Code generation
    if (try_llvm_backend(ast, cfg, res, t0)) return res;
    if (try_lysogen_backend(ir_mod, cfg, res, t0)) return res;

    std::string target = cfg.target_triple.empty() ? detect_target() : cfg.target_triple;
    if (cfg.verbose) std::cout << "[codegen] target: " << target << "\n";

    // ── XIL backend path ──────────────────────────────────────
    // Consumes the ir_mod already computed above (step 5) instead of
    // going through the AST-based transpiler. This is the real XIL
    // production path referenced during v3.5.0 stabilization — prior
    // to this wiring, lower_to_ir() was only ever reachable via
    // --emit=ir (a text dump for inspection), and transpile_ir() had
    // no caller that fed its output through actual C++ compilation.
    if (cfg.backend == Backend::XIL) {
        std::string cpp_out = cfg.output_path + "_xil_gen.cpp";
        xphage::codegen_transpiler::TranspilerConfig tcfg;
        tcfg.verbose = cfg.verbose;
        auto tr = xphage::codegen_transpiler::transpile_ir(ir_mod, cpp_out, tcfg);
        if (!tr.success) {
            res.errors.push_back("XIL transpiler: " + tr.error);
            return res;
        }

        if (cfg.emit == EmitKind::Transpiled) {
            res.success     = true;
            res.output_path = cpp_out;
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
            return res;
        }

#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
        res.success     = true;
        res.output_path = cpp_out;
        if (cfg.emit_warnings)
            res.warnings.push_back("iOS sandbox: .cpp generated, cannot invoke compiler");
#else
        std::string cc = cxx_link_cmd(cpp_out, cfg);
        if (cfg.verbose)  std::cout << "[cc] " << cc << "\n";

        if (std::system(cc.c_str()) != 0) {
            res.errors.push_back("C++ compilation failed. Generated source: " + cpp_out);
            return res;
        }
        res.success     = true;
        res.output_path = exe_path(cfg.output_path);
#endif
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        if (cfg.verbose)
            std::cout << "[interface] done (XIL) " << res.elapsed_ms << " ms\n";
        return res;
    }

    // ── Phase 1-3 Transpiler path ─────────────────────────────
    std::string cpp_out = cfg.output_path + "_gen.cpp";
    xphage::codegen_transpiler::TranspilerConfig tcfg;
    tcfg.verbose = cfg.verbose;
    auto tr = xphage::codegen_transpiler::transpile_ast(ast, cpp_out, tcfg);
    if (!tr.success) {
        res.errors.push_back("Transpiler: " + tr.error);
        return res;
    }

    if (cfg.emit == EmitKind::Transpiled) {
        res.success     = true;
        res.output_path = cpp_out;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    res.success     = true;
    res.output_path = cpp_out;
    if (cfg.emit_warnings)
        res.warnings.push_back("iOS sandbox: .cpp generated, cannot invoke compiler");
#else
    std::string cc = cxx_link_cmd(cpp_out, cfg);
    if (cfg.verbose)  std::cout << "[cc] " << cc << "\n";

    if (std::system(cc.c_str()) != 0) {
        res.errors.push_back("C++ compilation failed. Generated source: " + cpp_out);
        return res;
    }
    res.success     = true;
    res.output_path = exe_path(cfg.output_path);
#endif

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
    if (cfg.verbose)
        std::cout << "[interface] done " << res.elapsed_ms << " ms\n";
    return res;
}

int run_file(const std::string& path) {
    CompileConfig cfg;
    cfg.source_path = path;
#ifdef _WIN32
    cfg.output_path = "xp_run_" +
#else
    cfg.output_path = "/tmp/xp_run_" +
#endif
        std::to_string(std::hash<std::string>{}(path) & 0xFFFF);
    cfg.verbose     = false;
    cfg.optimize    = false;
    auto res = compile(cfg);
    if (!res.success) {
        for (auto& e : res.errors) std::cerr << e << "\n";
        return 1;
    }
#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    std::cout << "[iOS] Generated: " << res.output_path << "\n";
    return 0;
#else
    return run_program(res.output_path);
#endif
}

void start_repl() {
    std::cout << "\033[1;36m";
    std::cout << "  __  __    ____  _\n";
    std::cout << "  \\ \\/ /   |  _ \\| |__   __ _  __ _  ___\n";
    std::cout << "   \\  / _  | |_) | '_ \\ / _` |/ _` |/ _ \\\n";
    std::cout << "   /  \\ _| |  __/| | | | (_| | (_| |  __/\n";
    std::cout << "  /_/\\_\\   |_|   |_| |_|\\__,_|\\__, |\\___|\n";
    std::cout << "                               |___/\033[0m\n";
    std::cout << "\033[1;32mv" << xphage::VERSION << "\033[0m  "
              << "\033[1;35mAeonCoreX Lab\033[0m";
    if (xphage::codegen_llvm::is_available())
        std::cout << "  \033[1;33m[LLVM " << xphage::codegen_llvm::llvm_version_str() << "]\033[0m";
    std::cout << "\n\033[1;36mType 'exit' to quit.\033[0m\n\n";

    std::string line;
    std::string session_src;

    while (true) {
        std::cout << "\033[1;32mxp> \033[0m";
        if (!std::getline(std::cin, line)) break;
        if (line == "exit" || line == "quit") break;
        if (line.empty()) continue;
        if (line == "help") {
            std::cout
                << "  :clear  — clear session\n"
                << "  :dump   — show accumulated source\n"
                << "  :run    — run accumulated source\n"
                << "  Any XPhage expression/statement\n";
            continue;
        }
        if (line == ":clear")  { session_src.clear(); std::cout << "[repl] cleared\n"; continue; }
        if (line == ":dump")   { std::cout << session_src; continue; }
        if (line == ":run") {
            std::string tmp = "/tmp/xp_repl_sess.xp0";
            std::ofstream f(tmp); f << session_src; f.close();
            run_file(tmp); continue;
        }
        session_src += line + "\n";
        std::string tmp = "/tmp/xp_repl_line.xp0";
        { std::ofstream f(tmp); f << session_src; }
        xphage::lexer::Lexer lex(session_src, "<repl>");
        auto toks = lex.tokenize();
        if (lex.has_errors()) {
            for (auto& e : lex.errors())
                std::cerr << "\033[1;31m[err]\033[0m "
                          << e.line << ": " << e.message << "\n";
            continue;
        }
        xphage::parse::Parser p(toks, "<repl>");
        auto ast  = p.parse();
        if (p.has_errors()) {
            for (auto& e : p.errors())
                std::cerr << "\033[1;31m[err]\033[0m "
                          << e.line << ": " << e.message << "\n";
        } else {
            run_file(tmp);
        }
    }
    std::cout << "\033[1;33mGoodbye!\033[0m\n";
}

} // namespace xphage::interface

// ============================================================
// XPhage .xp Single-File + Smart Multi-File Compilation
// Handles: .xp / .xp0 / .xh / .xui / mixed combinations
// AeonCoreX Lab
// ============================================================
#include "../include/section_detector.hpp"

namespace xphage::interface {

enum class FileLayer { Single, Execution, Logic, UI, Unknown };

static FileLayer detect_layer(const std::string& path) {
    std::string ext;
    auto dot = path.find_last_of('.');
    if (dot != std::string::npos) ext = path.substr(dot);
    if (ext == ".xp")  return FileLayer::Single;
    if (ext == ".xp0") return FileLayer::Execution;
    if (ext == ".xh")  return FileLayer::Logic;
    if (ext == ".xui") return FileLayer::UI;
    return FileLayer::Unknown;
}

static Program parse_file(const std::string& path, std::vector<std::string>& errors) {
    std::string src = read_file(path);
    if (src.empty()) { errors.push_back("Cannot open: " + path); return {}; }
    std::string parse_path = path;
    // Compiler-native declarative .xui lowering (xui_lower.hpp):
    // a .xui file with `fusion Name { ... }` screens lowers to
    // builder-API source here, before lex/parse, so every
    // backend and tool sees the same program. Legacy .xui
    // without a declarative screen parses as before.
    if (path.size() > 4 && path.substr(path.size() - 4) == ".xui") {
        auto lowered = lower_xui(path, src);
        if (lowered.declarative) {
            if (!lowered.ok) { errors.push_back(lowered.error); return {}; }
            src = lowered.xp_source;
            parse_path = path + ".lowered.xp";
        }
    }
    xphage::lexer::Lexer lexer(src, parse_path);
    auto tokens = lexer.tokenize();
    for (auto& e : lexer.errors())
        errors.push_back(path + ":" + std::to_string(e.line) + ":" +
                         std::to_string(e.col) + ": error[XP1000]: " + e.message);
    if (lexer.has_errors()) return {};
    xphage::parse::Parser parser(tokens, parse_path);
    auto ast = parser.parse();
    for (auto& e : parser.errors())
        errors.push_back(path + ":" + std::to_string(e.line) + ":" +
                         std::to_string(e.col) + ": " + e.message);
    return ast;
}

// ── Stdlib module resolution ───────────────────────────────────
// `~link "math"` must locate library/math/math.xh on disk, parse
// it the same way any source file is parsed, and merge its
// declarations (function signatures, forge types, atom constants)
// into the program being compiled — so that calling sqrt(x) after
// `~link "math"` resolves to a real signature instead of being an
// undeclared-identifier error from the C++ compiler.
//
// Resolution order for the library root, first match wins:
//   1. cfg.library_path, if the caller set one explicitly
//   2. $XPHAGE_HOME/library
//   3. <directory containing the running executable>/../library
//      (covers an installed layout: bin/xphage + library/ as
//      siblings, e.g. /usr/local/{bin,library})
//   4. ./library (relative to the current working directory —
//      convenient for running from a source checkout)
namespace fs = std::filesystem;

static std::string find_library_root(const std::string& configured) {
    if (!configured.empty() && fs::exists(configured)) return configured;

    if (const char* home = std::getenv("XPHAGE_HOME")) {
        fs::path p = fs::path(home) / "library";
        if (fs::exists(p)) return p.string();
    }

    // Executable-relative (release layout: bin/xphage + library/
    // as siblings). Best-effort — if the executable path cannot
    // be determined, this check simply doesn't match and we fall
    // through to the next option.
    if (std::string home = exe_relative_home(); !home.empty()) {
        fs::path candidate = fs::path(home) / "library";
        if (fs::exists(candidate)) return candidate.string();
    }

    if (fs::exists("./library")) return "./library";

    return "";
}

// A module is loaded at most once per compile, even if `~link`ed
// from multiple files or accidentally repeated — re-parsing and
// re-merging the same .xh twice would otherwise produce duplicate
// forge/pulse declarations and a confusing "redefinition" error.
static const std::unordered_set<std::string>& stdlib_module_names();

static Program resolve_module(const std::string& name,
                               const std::string& library_root,
                               std::unordered_set<std::string>& loaded,
                               std::vector<std::string>& errors) {
    if (loaded.count(name)) return {};
    loaded.insert(name);

    if (library_root.empty()) {
        errors.push_back("error[XP2071]: ~link \"" + name + "\": stdlib library/ directory "
            "not found (set XPHAGE_HOME or run from a directory containing library/)");
        return {};
    }

    fs::path xh_path = fs::path(library_root) / name / (name + ".xh");
    if (!fs::exists(xh_path)) {
        errors.push_back("error[XP2071]: ~link \"" + name + "\": no such stdlib module "
            "(expected " + xh_path.string() + ")");
        return {};
    }

    Program own = parse_file(xh_path.string(), errors);

    // A stdlib module can itself `~link` another one (collections returns
    // Option, which lives in core). Load those dependencies too, and put
    // them BEFORE this module's own declarations so a type is always
    // declared ahead of its first use. `loaded` (shared across the whole
    // compile) keeps a dependency that two modules both name from being
    // merged twice.
    Program merged;
    for (auto& n : own) {
        if (!n || n->kind != NodeKind::LinkStmt) continue;
        if (!stdlib_module_names().count(n->value)) continue;
        auto dep = resolve_module(n->value, library_root, loaded, errors);
        merged.insert(merged.end(), dep.begin(), dep.end());
    }
    merged.insert(merged.end(), own.begin(), own.end());
    return merged;
}

// Walks the program for every LinkStmt, resolves modules it
// recognises as stdlib names, and returns their merged
// declarations. Unrecognised ~link targets (e.g. "fusion-ui", a
// Spore package, or a bare path like "core/types" from a project's
// own multi-file layout) are left alone — only known stdlib module
// names are resolved here.
static const std::unordered_set<std::string>& stdlib_module_names() {
    static const std::unordered_set<std::string> names = {
        "core", "io", "math", "string", "collections", "net", "os", "crypt", "ai", "solver", "json", "task", "gfx", "csv", "regex", "datetime", "world", "ffi"
    };
    return names;
}

static Program resolve_stdlib_links(const Program& prog,
                                     const std::string& configured_library_path,
                                     std::vector<std::string>& errors) {
    Program extra;
    std::unordered_set<std::string> loaded;
    // A build may list stdlib module files explicitly (xpm passes
    // the resolved .xh files alongside the entry). Those modules
    // are already in the program: seed `loaded` from declaration
    // span paths shaped .../library/<mod>/<mod>.xh so ~link does
    // not merge a second copy (duplicate-definition errors).
    for (auto& n : prog) {
        if (!n || n->span.file.empty()) continue;
        // Windows span paths use backslashes (explicit stdlib files
        // passed as D:\...\library\crypt\crypt.xh); normalise so
        // the suffix check below matches on every platform —
        // without this, ~link merged a second copy on Windows and
        // every explicit-stdlib build failed XP2010.
        std::string f = n->span.file;
        for (auto& c : f) if (c == '\\') c = '/';
        // A relative explicit path (library/os/os.xh) has no
        // leading slash for the suffix to anchor on.
        if (f.empty() || f[0] != '/') f = "/" + f;
        for (auto& mod : stdlib_module_names()) {
            std::string suffix = "/library/" + mod + "/" + mod + ".xh";
            if (f.size() >= suffix.size() &&
                f.compare(f.size() - suffix.size(), suffix.size(), suffix) == 0)
                loaded.insert(mod);
        }
    }
    std::string root; // computed lazily, only if a stdlib ~link is actually present
    bool root_computed = false;

    for (auto& n : prog) {
        if (!n || n->kind != NodeKind::LinkStmt) continue;
        if (!stdlib_module_names().count(n->value)) {
            // Unrecognised targets are normally a Spore package or a
            // project path and are left alone — but a bare name one
            // edit away from a stdlib module ("maths", "strin",
            // "jso") is almost certainly a typo, and silently
            // ignoring it turned into a confusing cascade of
            // undefined-name errors for everything the module
            // provides. Name it (XP2071). Distance is capped at 1
            // so real package names (cli, test, log, http, toml,
            // rand) never trip this.
            const std::string& name = n->value;
            bool bare = !name.empty() &&
                        name.find_first_of("/.") == std::string::npos;
            if (bare) {
                auto edit1 = [](std::string a, std::string b) {
                    if (a.size() > b.size()) std::swap(a, b);
                    size_t la = a.size(), lb = b.size();
                    if (lb - la > 1) return false;
                    size_t i = 0, j = 0; int edits = 0;
                    while (i < la && j < lb) {
                        if (a[i] == b[j]) { i++; j++; continue; }
                        if (++edits > 1) return false;
                        if (la == lb) { i++; j++; } else { j++; }
                    }
                    return edits + (int)(lb - j) <= 1;
                };
                for (const auto& mod : stdlib_module_names()) {
                    if (edit1(name, mod)) {
                        errors.push_back(
                            "error[XP2071]: ~link \"" + name +
                            "\": no such standard library module; did you mean ~link \"" +
                            mod + "\"? (if \"" + name +
                            "\" is a package, this name is too close to the stdlib "
                            "module to tell apart — rename the package)");
                        break;
                    }
                }
            }
            continue;
        }

        if (!root_computed) {
            root = find_library_root(configured_library_path);
            root_computed = true;
        }
        auto module_decls = resolve_module(n->value, root, loaded, errors);
        extra.insert(extra.end(), module_decls.begin(), module_decls.end());
    }
    return extra;
}


SourceAnalysis analyze_source(const std::string& path,
                              const std::string& source_text,
                              const std::string& library_path) {
    SourceAnalysis out;
    // Declarative .xui: analyze the lowered program; a lowering
    // error is the diagnostic (XP2100 with the .xui line/col).
    std::string effective_source = source_text;
    if (path.size() > 4 && path.substr(path.size() - 4) == ".xui") {
        auto lowered = lower_xui(path, source_text);
        if (lowered.declarative) {
            if (!lowered.ok) {
                out.diagnostics.push_back(
                    {"XP2100", lowered.error, 1, 1, 1, true});
                return out;
            }
            effective_source = lowered.xp_source;
        }
    }
    xphage::lexer::Lexer lexer(effective_source, path);
    auto tokens = lexer.tokenize();
    for (auto& e : lexer.errors())
        out.diagnostics.push_back({"XP1000", e.message, e.line, e.col, 1, true});
    if (lexer.has_errors()) return out;
    xphage::parse::Parser parser(tokens, path);
    auto ast = parser.parse();
    for (auto& e : parser.errors())
        out.diagnostics.push_back({"XP1000", e.message, e.line, e.col, 1, true});
    if (parser.has_errors()) return out;

    // The buffer's own declarations (before stdlib merging).
    auto sig_of = [](const ASTNodePtr& n) {
        std::string sig;
        switch (n->kind) {
            case NodeKind::PulseDecl:
            case NodeKind::AsyncPulseDecl: {
                sig = (n->kind == NodeKind::AsyncPulseDecl ? "async pulse " : "pulse ")
                    + n->value + "(";
                bool first = true;
                for (auto& c : n->children) {
                    if (c->kind != NodeKind::FieldDecl) continue;
                    if (!first) sig += ", ";
                    first = false;
                    sig += c->value;
                    if (!c->extra.empty()) sig += ": " + c->extra;
                }
                sig += ")";
                if (!n->extra2.empty()) sig += " -> " + n->extra2;
                break;
            }
            case NodeKind::ForgeDecl: sig = "forge " + n->value; break;
            case NodeKind::EnumDecl:  sig = "enum " + n->value; break;
            case NodeKind::NexusDecl: sig = "nexus " + n->value; break;
            case NodeKind::RealmDecl: sig = "realm " + n->value; break;
            default:
                sig = n->value;
                if (!n->extra.empty()) sig += ": " + n->extra;
                break;
        }
        return sig;
    };
    std::function<void(const Program&)> collect = [&](const Program& prog) {
        for (auto& n : prog) {
            if (!n || n->value.empty()) continue;
            const char* kind = nullptr;
            switch (n->kind) {
                case NodeKind::PulseDecl:      kind = "pulse"; break;
                case NodeKind::AsyncPulseDecl: kind = "pulse"; break;
                case NodeKind::ForgeDecl:      kind = "forge"; break;
                case NodeKind::EnumDecl:       kind = "enum"; break;
                case NodeKind::NexusDecl:      kind = "nexus"; break;
                case NodeKind::RealmDecl:      kind = "realm"; break;
                case NodeKind::AtomDecl:       kind = "atom"; break;
                case NodeKind::ShadowDecl:     kind = "shadow"; break;
                case NodeKind::ConstDecl:      kind = "const"; break;
                case NodeKind::GlobalDecl:     kind = "global"; break;
                case NodeKind::FluxDecl:       kind = "flux"; break;
                default: break;
            }
            if (kind)
                out.declarations.push_back({n->value, kind, sig_of(n),
                                            n->span.line, n->span.col});
            if (n->kind == NodeKind::RealmDecl) collect(n->children);
        }
    };
    collect(ast);

    std::vector<std::string> link_errors;
    auto stdlib_decls = resolve_stdlib_links(ast, library_path, link_errors);
    for (auto& e : link_errors)
        out.diagnostics.push_back({"XP2071", e, 1, 1, 1, true});
    if (!stdlib_decls.empty())
        ast.insert(ast.begin(), stdlib_decls.begin(), stdlib_decls.end());

    xphage::sema::canonicalize_type_names(ast);
    xphage::sema::expand_traits(ast);
    xphage::sema::SemanticAnalyzer analyzer(effective_source);
    auto analysis = analyzer.analyze(ast);
    for (auto& d : analysis.diagnostics) {
        // Only the buffer's own file: stdlib spans are not the
        // editor user's to fix from here.
        if (!d.span.file.empty() && d.span.file != path) continue;
        out.diagnostics.push_back({
            d.code, d.message,
            d.span.line ? d.span.line : 1,
            d.span.col ? d.span.col : 1,
            d.underline_len ? d.underline_len : 1,
            d.severity == xphage::diag::Severity::Error});
    }
    {
        auto za = analyze_zones(ast);
        for (auto& i : za.issues) {
            if (i.path != path) continue;
            if (i.zone != Zone::Logic && i.zone != Zone::UI) continue;
            out.diagnostics.push_back(
                {i.code, i.message, i.line, 1, 1, false});
        }
    }
    return out;
}

ProjectLayerAnalysis analyze_xp_layers(const std::string& xp_path) {
    ProjectLayerAnalysis result;

    std::string src = read_file(xp_path);
    if (src.empty()) return result; // unreadable — treat as having nothing;
                                     // the real compile attempt will report
                                     // the actual "cannot open" error properly

    xphage::lexer::Lexer lexer(src, xp_path);
    auto tokens = lexer.tokenize();
    if (lexer.has_errors()) return result; // let the real compile surface this

    xphage::parse::Parser parser(tokens, xp_path);
    auto ast = parser.parse();
    if (parser.has_errors()) return result; // same — don't duplicate diagnostics here

    auto sectioned = SectionDetector::classify_all(ast);

    bool has_main_pulse = false;
    bool has_top_level_stmt = false;

    for (auto& sn : sectioned) {
        if (!sn.node) continue;

        if (sn.section == Section::Logic) result.has_logic = true;
        if (sn.section == Section::UI)    result.has_ui    = true;

        if (sn.node->kind == NodeKind::PulseDecl || sn.node->kind == NodeKind::AsyncPulseDecl) {
            if (!sn.node->value.empty()) result.declared_symbol_names.push_back(sn.node->value);
            if (sn.node->value == "main") {
                bool has_body = false;
                for (auto& c : sn.node->children)
                    if (c && c->kind == NodeKind::Block) { has_body = true; break; }
                if (has_body) has_main_pulse = true;
            }
        }
        if (sn.node->kind == NodeKind::ForgeDecl || sn.node->kind == NodeKind::NexusDecl) {
            if (!sn.node->value.empty()) result.declared_symbol_names.push_back(sn.node->value);
        }
        if (sn.section == Section::Execution &&
            sn.node->kind != NodeKind::PulseDecl && sn.node->kind != NodeKind::AsyncPulseDecl &&
            sn.node->kind != NodeKind::ImplDecl) {
            // A bare top-level statement (beam, atom assignment, etc.)
            // outside any function — this is the "implicit main()"
            // pattern, and counts as a real execution entry point the
            // same way an explicit `pulse main` does.
            has_top_level_stmt = true;
        }
    }

    result.has_execution = has_main_pulse || has_top_level_stmt;
    // Self-sufficient = has a real way to run (has_execution). Logic
    // and UI are optional layers — a program with no forge/nexus and
    // no UI at all (e.g. "beam \"hello\"") is still completely valid
    // and self-sufficient on its own.
    result.is_self_sufficient = result.has_execution;

    return result;
}

// Extracts just the declared forge/nexus/pulse names from any
// source file (used for a sibling module being considered for
// merge, not the main .xp — hence a separate, lighter-weight
// helper rather than reusing ProjectLayerAnalysis's full shape).
std::vector<std::string> declared_symbol_names_in_file(const std::string& path) {
    std::vector<std::string> errors; // discarded — a sibling with a parse
                                      // error simply contributes no names
                                      // here; the real compile attempt
                                      // (if we do end up merging it) will
                                      // surface the actual error properly
    auto ast = parse_file(path, errors);
    std::vector<std::string> names;
    for (auto& n : ast) {
        if (!n) continue;
        if ((n->kind == NodeKind::PulseDecl || n->kind == NodeKind::AsyncPulseDecl ||
             n->kind == NodeKind::ForgeDecl || n->kind == NodeKind::NexusDecl) &&
            !n->value.empty() && n->value != "main") {
            names.push_back(n->value);
        }
    }
    return names;
}

CompileResult compile_xp(const CompileConfig& cfg) {
    auto t0 = std::chrono::steady_clock::now();
    CompileResult res;

    std::string src = read_file(cfg.source_path);
    if (src.empty()) { res.errors.push_back("Cannot open: " + cfg.source_path); return res; }

    xphage::lexer::Lexer lexer(src, cfg.source_path);
    auto tokens = lexer.tokenize();
    for (auto& e : lexer.errors())
        res.errors.push_back(cfg.source_path + ":" + std::to_string(e.line) +
            ":" + std::to_string(e.col) + ": error[XP1000]: " + e.message);
    if (lexer.has_errors()) return res;
    xphage::parse::Parser parser(tokens, cfg.source_path);
    auto ast = parser.parse();
    for (auto& e : parser.errors())
        res.errors.push_back(cfg.source_path + ":" + std::to_string(e.line) +
            ":" + std::to_string(e.col) + ": error[XP1000]: " + e.message);
    if (parser.has_errors()) return res;

    // Resolve `~link "math"` etc. against the stdlib library/
    // directory and merge in the declarations they bring in scope,
    // before anything downstream (section split, transpile, IR
    // lowering) sees the program. A resolution failure (module not
    // found, library/ missing) is reported as a normal compile
    // error rather than silently ignored — calling an unresolved
    // stdlib function should fail clearly, not fall through to a
    // raw C++ "not declared in this scope".
    auto stdlib_decls = resolve_stdlib_links(ast, cfg.library_path, res.errors);
    if (!stdlib_decls.empty()) {
        ast.insert(ast.begin(), stdlib_decls.begin(), stdlib_decls.end());
    }
    if (!res.errors.empty()) return res;
    if (!synthesize_realm_main(ast, res.errors)) return res;
    if (!apply_zone_analysis(ast, cfg, res)) return res;

    // ── Semantic Analysis ────────────────────────────────────────
    // A standalone pass (Parser → AST → Semantic Analyzer → Verified
    // AST → ...), run after parsing and stdlib resolution, before
    // any code generation. This is what catches undefined variables/
    // functions, arity mismatches, and duplicate declarations as
    // proper XPhage-level diagnostics — with the real source location
    // and a "did you mean" suggestion where possible — instead of
    // letting them through to the generated C++ and surfacing as a
    // g++ error pointing at internal, synthesized code.
    RegionSummaries region_summaries;
    {
        xphage::sema::canonicalize_type_names(ast);   // i64/f64/byte -> int/float/u8
        xphage::sema::expand_traits(ast);   // nexus default methods + `Self`
        xphage::sema::SemanticAnalyzer analyzer(src);
        auto analysis = analyzer.analyze(ast);
        region_summaries = analysis.region_summaries;
        for (auto& d : analysis.diagnostics) {
            std::string source_line;
            // Best-effort: read the actual offending line from the
            // file the diagnostic points at, for a rustc-style
            // snippet. This may be a different file than
            // cfg.source_path (e.g. a merged stdlib module or
            // sibling), which is exactly why the diagnostic's own
            // span.file — not cfg.source_path — is used here.
            if (!d.span.file.empty()) {
                std::ifstream f(d.span.file);
                std::string line;
                uint32_t ln = 1;
                while (std::getline(f, line)) {
                    if (ln == d.span.line) { source_line = line; break; }
                    ln++;
                }
            }
            std::string formatted = xphage::diag::format_diagnostic(d, source_line, true);
            if (d.severity == xphage::diag::Severity::Error) {
                res.errors.push_back(formatted);
            } else if (cfg.emit_warnings) {
                res.warnings.push_back(formatted);
            }
        }
        if (!analysis.ok) return res;
        if (cfg.allocation_report) {
            std::cout << analysis.allocation_report << auto_capsule_report(ast, region_summaries);
            res.success = true;
            return res;
        }
    }

    apply_auto_capsule(ast, cfg, region_summaries);

    // ── Monomorphization ─────────────────────────────────────────
    // See compile()'s identical block for the full rationale.
    {
        auto mono = xphage::generics::monomorphize(ast);
        ast = std::move(mono.program);
        for (auto& e : mono.errors) res.errors.push_back(e.message);
        if (!mono.errors.empty()) return res;
        xphage::sema::lower_assoc_functions(ast);   // Type::fn() -> free function
        // Sized numeric types: canonical names, literal typing, strictness
        // errors, and the per-expression annotations every backend reads.
        if (report_pass_diagnostics(xphage::sema::annotate_numeric_types(ast), res, cfg.emit_warnings))
            return res;
    }

    if (cfg.verbose) {
        auto split_info = SectionDetector::classify_all(ast);
        int logic=0, ui=0, exec=0;
        for (auto& s : split_info) {
            if (s.section == Section::Logic)     logic++;
            else if (s.section == Section::UI)   ui++;
            else                                  exec++;
        }
        std::cout << "[xp split] Logic:" << logic << " UI:" << ui << " Execution:" << exec << "\n";
    }

    auto split = SectionDetector::split(ast);
    Program merged;
    merged.insert(merged.end(), split.logic.begin(),     split.logic.end());
    merged.insert(merged.end(), split.ui.begin(),        split.ui.end());
    merged.insert(merged.end(), split.execution.begin(), split.execution.end());

    if (cfg.emit == EmitKind::AST) {
        std::string out_path = cfg.output_path + ".ast";
        std::ofstream out(out_path);
        out << "; XPhage AST — " << cfg.source_path << "\n";
        std::function<void(const ASTNodePtr&,int)> dump =
            [&](const ASTNodePtr& n, int d) {
                if (!n) return;
                out << std::string(d*2,' ')
                    << "[" << (int)n->kind << "] " << n->value;
                if (!n->extra.empty())  out << " : " << n->extra;
                if (!n->extra2.empty()) out << " -> " << n->extra2;
                out << "\n";
                for (auto& c : n->children) dump(c, d+1);
            };
        for (auto& s : merged) dump(s, 0);
        res.success     = true;
        res.output_path = out_path;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms  = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    if (!apply_pgo(merged, cfg, res)) return res;

    std::string mod_name = cfg.source_path.substr(cfg.source_path.find_last_of("/\\") + 1);
    auto ir_mod = xphage::middle::lower_to_ir(merged, mod_name);

    if (cfg.layout_report) {
        std::cout << build_layout_report(merged, ir_mod);
        res.success = true;
        return res;
    }
    if (cfg.emit == EmitKind::IR) {
        std::string txt = xphage::middle::dump_ir(ir_mod);
        std::string out = cfg.output_path + ".xpir";
        std::ofstream f(out); f << txt;
        res.success = true; res.output_path = out;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    // Catch duplicate declarations BEFORE invoking the C++ compiler,
    // so the error is a clear XPhage diagnostic, not a cryptic
    // "redefinition of struct X" from the generated C++.
    auto dup_errors = SectionDetector::check_duplicates(merged);
    if (!dup_errors.empty()) {
        for (auto& e : dup_errors) res.errors.push_back("error: " + e);
        return res;
    }

    if (try_llvm_backend(merged, cfg, res, t0)) return res;
    if (try_lysogen_backend(ir_mod, cfg, res, t0)) return res;

    // ── XIL backend path (multi-file / Tri-Modular merge) ──────
    // Mirrors the Backend::XIL branch in compile_xp() above, reusing
    // the ir_mod already computed from the merged Program at this
    // call site (.xh + .xui + .xp0 combos, or split single-.xp files).
    if (cfg.backend == Backend::XIL) {
        std::string cpp_out = cfg.output_path + "_xil_gen.cpp";
        xphage::codegen_transpiler::TranspilerConfig tcfg2;
        tcfg2.verbose = cfg.verbose;
        auto trx = xphage::codegen_transpiler::transpile_ir(ir_mod, cpp_out, tcfg2);
        if (!trx.success) { res.errors.push_back("XIL transpiler: " + trx.error); return res; }

        if (cfg.emit == EmitKind::Transpiled) {
            res.success = true; res.output_path = cpp_out;
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
            return res;
        }

#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
        res.success = true; res.output_path = cpp_out;
        res.warnings.push_back("iOS: generated C++ at " + cpp_out);
#else
        std::string cc_x = cxx_link_cmd(cpp_out, cfg);
        if (cfg.verbose) std::cout << "[cc] " << cc_x << "\n";
        if (std::system(cc_x.c_str()) != 0) {
            res.errors.push_back("C++ compilation failed. Check: " + cpp_out);
            return res;
        }
        res.success = true; res.output_path = exe_path(cfg.output_path);
#endif
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    std::string cpp_out = cfg.output_path + "_gen.cpp";
    xphage::codegen_transpiler::TranspilerConfig tcfg;
    tcfg.verbose = cfg.verbose;
    auto tr = xphage::codegen_transpiler::transpile_ast(merged, cpp_out, tcfg);
    if (!tr.success) { res.errors.push_back("Transpiler: " + tr.error); return res; }

    if (cfg.emit == EmitKind::Transpiled) {
        res.success = true; res.output_path = cpp_out;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

#if defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE
    res.success = true; res.output_path = cpp_out;
    res.warnings.push_back("iOS: generated C++ at " + cpp_out);
#else
    std::string cc = cxx_link_cmd(cpp_out, cfg);
    if (cfg.verbose) std::cout << "[cc] " << cc << "\n";
    if (std::system(cc.c_str()) != 0) {
        res.errors.push_back("C++ compilation failed. Check: " + cpp_out);
        return res;
    }
    res.success = true; res.output_path = exe_path(cfg.output_path);
#endif

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
    return res;
}

CompileResult compile_multi(const std::vector<std::string>& paths,
                             const CompileConfig& base_cfg) {
    auto t0 = std::chrono::steady_clock::now();
    CompileResult res;

    Program logic_nodes, ui_nodes, exec_nodes;

    for (auto& path : paths) {
        FileLayer layer = detect_layer(path);
        if (layer == FileLayer::Unknown) {
            res.warnings.push_back("[warn] Unknown file type: " + path + " — skipping");
            continue;
        }
        auto ast = parse_file(path, res.errors);
        if (!res.errors.empty()) return res;

        if (layer == FileLayer::Single) {
            auto split = SectionDetector::split(ast);
            logic_nodes.insert(logic_nodes.end(), split.logic.begin(), split.logic.end());
            ui_nodes.insert(ui_nodes.end(),        split.ui.begin(),    split.ui.end());
            exec_nodes.insert(exec_nodes.end(),    split.execution.begin(), split.execution.end());
        } else if (layer == FileLayer::Logic) {
            logic_nodes.insert(logic_nodes.end(), ast.begin(), ast.end());
        } else if (layer == FileLayer::UI) {
            ui_nodes.insert(ui_nodes.end(), ast.begin(), ast.end());
        } else {
            exec_nodes.insert(exec_nodes.end(), ast.begin(), ast.end());
        }
    }

    Program merged;
    merged.insert(merged.end(), logic_nodes.begin(), logic_nodes.end());
    merged.insert(merged.end(), ui_nodes.begin(),    ui_nodes.end());
    merged.insert(merged.end(), exec_nodes.begin(),  exec_nodes.end());

    // Declarative .xui screens in this build (lowered in
    // parse_file): they target the Fusion engine builder API,
    // so a build without the engine modules fails here with
    // the remedy named, not as a cascade of undefined pulses.
    // When the build has no main of its own, synthesize the
    // standalone screenshot main; a hand-written .xp0 shell
    // main always wins and no main is invented.
    {
        std::string xui_screen, xui_stem;
        for (auto& path : paths) {
            if (path.size() <= 4 ||
                path.substr(path.size() - 4) != ".xui") continue;
            auto lowered = lower_xui(path, read_file(path));
            if (!lowered.declarative || lowered.screens.empty()) continue;
            if (xui_screen.empty()) {
                xui_screen = lowered.screens[0];
                std::string base = path.substr(
                    path.find_last_of("/\\") == std::string::npos
                        ? 0 : path.find_last_of("/\\") + 1);
                xui_stem = base.substr(0, base.size() - 4);
            }
        }
        if (!xui_screen.empty()) {
            bool has_main = false, has_engine = false;
            for (auto& n : merged) {
                if (!n) continue;
                if ((n->kind == NodeKind::PulseDecl ||
                     n->kind == NodeKind::AsyncPulseDecl) &&
                    n->value == "main") has_main = true;
                if (n->kind == NodeKind::PulseDecl &&
                    n->value == "fusion_new") has_engine = true;
            }
            if (!has_engine) {
                res.errors.push_back(
                    "error[XP2100]: declarative .xui lowers to the Fusion "
                    "engine builder API, but no engine module is in this "
                    "build (fusion_new not found) — add the Fusion engine "
                    "modules to the build, e.g. `xphage build app.xui "
                    "src/aeoncorex/fusion/fusion.xp "
                    "src/aeoncorex/fusion/font/font.xp "
                    "src/aeoncorex/fusion/core/core.xp "
                    "src/aeoncorex/fusion/widgets/widgets.xp "
                    "src/aeoncorex/fusion/text/text.xp "
                    "src/aeoncorex/fusion/layout/layout.xp "
                    "src/aeoncorex/fusion/input/input.xp "
                    "src/aeoncorex/fusion/animation/animation.xp "
                    "src/aeoncorex/fusion/render/render.xp`, or build "
                    "with XPM (`xpm new myapp --template=fusion`, then "
                    "`xpm run`), which resolves the engine for you");
                return res;
            }
            if (!has_main) {
                std::string main_src =
                    synthesize_xui_main(xui_screen, xui_stem);
                xphage::lexer::Lexer lexer(main_src, xui_stem + ".xui");
                auto tokens = lexer.tokenize();
                xphage::parse::Parser parser(tokens, xui_stem + ".xui");
                auto main_ast = parser.parse();
                if (parser.has_errors()) {
                    res.errors.push_back(
                        "error[XP2100]: internal: synthesized .xui main "
                        "failed to parse");
                    return res;
                }
                merged.insert(merged.end(), main_ast.begin(),
                              main_ast.end());
            }
        }
    }

    if (!synthesize_realm_main(merged, res.errors)) return res;

    if (base_cfg.verbose)
        std::cout << "[multi] L:" << logic_nodes.size()
                  << " UI:" << ui_nodes.size() << " E:" << exec_nodes.size() << " merged\n";

    xphage::codegen_transpiler::TranspilerConfig tcfg;
    tcfg.verbose = base_cfg.verbose;
    std::string cpp_out = base_cfg.output_path + "_gen.cpp";

    auto dup_errors = SectionDetector::check_duplicates(merged);
    if (!dup_errors.empty()) {
        for (auto& e : dup_errors) res.errors.push_back("error: " + e);
        return res;
    }

    // Resolve `~link "math"` etc. from EVERY file in the build, not
    // just a single-file entry: a library module listed alongside
    // the entry may link the stdlib it uses itself. This path
    // previously resolved no ~link at all, so a multi-file library
    // could not rely on the stdlib and every build had to list
    // modules by hand (Fusion UI workaround). Runs after the
    // user-vs-user duplicate check above; a user declaration that
    // collides with a stdlib one is then caught by semantic
    // analysis, exactly as in compile_xp(). Modules load at most
    // once per compile (see resolve_module), so several files
    // linking the same module merge it a single time.
    {
        auto stdlib_decls = resolve_stdlib_links(merged, base_cfg.library_path, res.errors);
        if (!res.errors.empty()) return res;
        if (!stdlib_decls.empty())
            merged.insert(merged.begin(), stdlib_decls.begin(), stdlib_decls.end());
    }

    if (!apply_zone_analysis(merged, base_cfg, res)) return res;

    // ── Semantic Analysis ────────────────────────────────────────
    // Same standalone pass as compile()/compile_xp() — run here on
    // the fully merged (Logic+UI+Execution) program, after the
    // structural duplicate check above but before any code
    // generation, so a Mixed-mode build gets the same quality of
    // diagnostics as a single-file one.
    RegionSummaries region_summaries;
    {
        xphage::sema::SemanticAnalyzer analyzer; // no single source_text — this
                                                   // is a merge of possibly several
                                                   // files; per-diagnostic source
                                                   // lines are read from each
                                                   // diagnostic's own span.file below
        xphage::sema::canonicalize_type_names(merged);
        xphage::sema::expand_traits(merged);
        auto analysis = analyzer.analyze(merged);
        region_summaries = analysis.region_summaries;
        for (auto& d : analysis.diagnostics) {
            std::string source_line;
            if (!d.span.file.empty()) {
                std::ifstream f(d.span.file);
                std::string line;
                uint32_t ln = 1;
                while (std::getline(f, line)) {
                    if (ln == d.span.line) { source_line = line; break; }
                    ln++;
                }
            }
            std::string formatted = xphage::diag::format_diagnostic(d, source_line, true);
            if (d.severity == xphage::diag::Severity::Error) {
                res.errors.push_back(formatted);
            } else if (base_cfg.emit_warnings) {
                res.warnings.push_back(formatted);
            }
        }
        if (!analysis.ok) return res;
        if (base_cfg.allocation_report) {
            std::cout << analysis.allocation_report << auto_capsule_report(merged, region_summaries);
            res.success = true;
            return res;
        }
    }

    apply_auto_capsule(merged, base_cfg, region_summaries);

    // ── Monomorphization ─────────────────────────────────────────
    // See compile()'s identical block for the full rationale.
    {
        auto mono = xphage::generics::monomorphize(merged);
        merged = std::move(mono.program);
        for (auto& e : mono.errors) res.errors.push_back(e.message);
        if (!mono.errors.empty()) return res;
        xphage::sema::lower_assoc_functions(merged);
        if (report_pass_diagnostics(xphage::sema::annotate_numeric_types(merged), res, base_cfg.emit_warnings))
            return res;
    }

    if (!apply_pgo(merged, base_cfg, res)) return res;

    if (try_llvm_backend(merged, base_cfg, res, t0)) return res;

    // ── XIL backend path ────────────────────────────────────────
    // This is the multi-file (.xh + .xui + .xp0) entry point used by
    // the golden test suite. ir_mod is computed lazily here (rather
    // than always, like compile_xp() does) since most callers use
    // the default AST-based transpiler and don't need it.
    if (base_cfg.layout_report) {
        auto ir_mod = xphage::middle::lower_to_ir(merged, "layout");
        std::cout << build_layout_report(merged, ir_mod);
        res.success = true;
        return res;
    }
    if (base_cfg.backend == Backend::XIL || base_cfg.backend == Backend::Lysogen) {
        std::string mod_name = base_cfg.output_path.substr(
            base_cfg.output_path.find_last_of("/\\") + 1);
        auto ir_mod = xphage::middle::lower_to_ir(merged, mod_name);

        if (base_cfg.emit == EmitKind::IR) {
            std::string txt = xphage::middle::dump_ir(ir_mod);
            std::string out = base_cfg.output_path + ".xpir";
            std::ofstream f(out); f << txt;
            res.success = true; res.output_path = out;
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
            return res;
        }

        if (try_lysogen_backend(ir_mod, base_cfg, res, t0)) return res;

        auto trx = xphage::codegen_transpiler::transpile_ir(ir_mod, cpp_out, tcfg);
        if (!trx.success) { res.errors.push_back("XIL transpiler: " + trx.error); return res; }

        if (base_cfg.emit == EmitKind::Transpiled) {
            res.success = true; res.output_path = cpp_out;
            auto t1 = std::chrono::steady_clock::now();
            res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
            return res;
        }

#if !(defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE)
        std::string cc_x = cxx_link_cmd(cpp_out, base_cfg);
        if (base_cfg.verbose) std::cout << "[cc] " << cc_x << "\n";
        if (std::system(cc_x.c_str()) != 0) {
            res.errors.push_back("C++ compilation failed. Check: " + cpp_out);
            return res;
        }
#endif
        res.success = true; res.output_path = exe_path(base_cfg.output_path);
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

    auto tr = xphage::codegen_transpiler::transpile_ast(merged, cpp_out, tcfg);
    if (!tr.success) { res.errors.push_back("Transpiler: " + tr.error); return res; }

    if (base_cfg.emit == EmitKind::Transpiled) {
        res.success = true; res.output_path = cpp_out;
        auto t1 = std::chrono::steady_clock::now();
        res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
        return res;
    }

#if !(defined(TARGET_OS_IPHONE) && TARGET_OS_IPHONE)
    std::string cc = cxx_link_cmd(cpp_out, base_cfg);
    if (base_cfg.verbose) std::cout << "[cc] " << cc << "\n";
    if (std::system(cc.c_str()) != 0) {
        res.errors.push_back("C++ compilation failed. Check: " + cpp_out);
        return res;
    }
#endif
    res.success = true; res.output_path = exe_path(base_cfg.output_path);
    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
    return res;
}

SplitResult split_xp(const SplitConfig& cfg) {
    SplitResult res;
    std::vector<std::string> errs;
    auto ast = parse_file(cfg.source_path, errs);
    if (!errs.empty()) { res.error = errs[0]; return res; }

    auto split = SectionDetector::split(ast);
    res.logic_nodes = (int)split.logic.size();
    res.ui_nodes    = (int)split.ui.size();
    res.exec_nodes  = (int)split.execution.size();

    std::string base = cfg.source_path;
    auto dot = base.find_last_of('.');
    if (dot != std::string::npos) base = base.substr(0, dot);
    auto sep = base.find_last_of("/\\");
    std::string stem = (sep != std::string::npos) ? base.substr(sep+1) : base;

    res.xh_path  = cfg.output_dir + "/" + stem + ".xh";
    res.xui_path = cfg.output_dir + "/" + stem + ".xui";
    res.xp0_path = cfg.output_dir + "/" + stem + ".xp0";

    std::string xh_src  = SectionDetector::emit_xh(split.logic, cfg.source_path);
    std::string xui_src = SectionDetector::emit_xui(split.ui,    cfg.source_path);
    std::string xp0_src = SectionDetector::emit_xp0(split.execution, {stem}, cfg.source_path);

    if (cfg.dry_run || cfg.verbose) {
        std::cout << "\n\033[1;36m── .xh (Logic Layer) ──────────────────\033[0m\n" << xh_src
                  << "\n\033[1;36m── .xui (UI Layer) ───────────────────\033[0m\n" << xui_src
                  << "\n\033[1;36m── .xp0 (Execution Layer) ────────────\033[0m\n" << xp0_src;
    }

    if (!cfg.dry_run) {
        auto write_if = [](const std::string& path, const std::string& src) {
            std::ofstream f(path); f << src;
        };
        if (!split.logic.empty())     write_if(res.xh_path,  xh_src);
        if (!split.ui.empty())        write_if(res.xui_path, xui_src);
        if (!split.execution.empty()) write_if(res.xp0_path, xp0_src);

        std::cout << "\033[1;32m[split]\033[0m " << cfg.source_path << " → ";
        if (!split.logic.empty())     std::cout << stem << ".xh ";
        if (!split.ui.empty())        std::cout << stem << ".xui ";
        if (!split.execution.empty()) std::cout << stem << ".xp0";
        std::cout << "\n";
        std::cout << "  Logic nodes    : " << res.logic_nodes << "\n";
        std::cout << "  UI nodes       : " << res.ui_nodes    << "\n";
        std::cout << "  Execution nodes: " << res.exec_nodes  << "\n";
    }
    res.success = true;
    return res;
}

} // namespace xphage::interface
