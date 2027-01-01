// ============================================================
// xphage_codegen_llvm — LLVM AST Visitor Backend
// Phase 1-3: complete codegen. No C++ intermediate.
// LLVM 16-21 compatible via version-gated macros.
// AeonCoreX Lab
// ============================================================
#include "codegen_llvm.hpp"
#include "xphage/ast.hpp"
#include "xphage/fn_type.hpp"
#include "lexer.hpp"
#include "parser.hpp"

// ── non-LLVM stub (always compiled, safe fallback) ───────────
#ifndef ENABLE_LLVM

namespace xphage::codegen_llvm {
bool        is_available()     { return false; }
std::string llvm_version_str() { return "disabled"; }

LLVMResult compile_ast(const Program&, const std::string& o, const LLVMConfig&) {
    LLVMResult r; r.error = "LLVM backend not compiled in (rebuild with -DENABLE_LLVM=ON)"; return r;
}
LLVMResult compile_ir(const xphage::ir::IRModule&, const std::string& o, const LLVMConfig&) {
    LLVMResult r; r.error = "LLVM backend not compiled in"; return r;
}
bool link_binary(const std::vector<std::string>&, const std::string&,
                 const std::string&, bool,
                 const std::vector<std::string>&,
                 const std::string&) { return false; }
} // namespace

void XPhageLLVMCompiler::compile_tokens(const std::vector<Token>&, std::string) {
    fprintf(stderr, "[LLVM] disabled — rebuild with -DENABLE_LLVM=ON\n");
}

#else  // ENABLE_LLVM ─────────────────────────────────────────
#include "llvm_detail.hpp"


// ─────────────────────────────────────────────────────────────
// Optimisation helper
// ─────────────────────────────────────────────────────────────
static void run_optimisations(Module& M, TargetMachine* TM, int opt_level) {
    if (opt_level == 0) return;

#ifdef XP_USE_NEW_PM
    LoopAnalysisManager      LAM;
    FunctionAnalysisManager  FAM;
    CGSCCAnalysisManager     CGAM;
    ModuleAnalysisManager    MAM;

    PassBuilder PB(TM);
    PB.registerModuleAnalyses(MAM);
    PB.registerCGSCCAnalyses(CGAM);
    PB.registerFunctionAnalyses(FAM);
    PB.registerLoopAnalyses(LAM);
    PB.crossRegisterProxies(LAM, FAM, CGAM, MAM);

    OptimizationLevel ol;
    switch (opt_level) {
        case 1:  ol = OptimizationLevel::O1; break;
        case 3:  ol = OptimizationLevel::O3; break;
        default: ol = OptimizationLevel::O2; break;
    }
    auto MPM = PB.buildPerModuleDefaultPipeline(ol);
    MPM.run(M, MAM);
#else
    legacy::PassManager PM;
    TM->addPassesToEmitFile(PM, *raw_null_ostream::Create(), nullptr,
                             XP_ASM_FILETYPE);
#endif
}

// ─────────────────────────────────────────────────────────────
// Public API
// ─────────────────────────────────────────────────────────────
namespace xphage::codegen_llvm {

bool is_available() { return true; }

std::string llvm_version_str() {
    return std::string(LLVM_VERSION_STRING) +
           " (LLVM " + std::to_string(LLVM_VERSION_MAJOR) + ")";
}

LLVMResult compile_ast(const Program& ast,
                        const std::string& output_obj,
                        const LLVMConfig& cfg) {
    LLVMResult res;
    auto t0 = std::chrono::steady_clock::now();

    // Initialise all LLVM targets
    InitializeAllTargetInfos();
    InitializeAllTargets();
    InitializeAllTargetMCs();
    InitializeAllAsmParsers();
    InitializeAllAsmPrinters();

    LLVMContext ctx;
    auto mod = std::make_unique<Module>("xphage", ctx);
    // The target triple must be on the module before codegen:
    // struct-by-value FFI classification reads it in gen_extern.
    {
        std::string triple0 = cfg.target_triple.empty()
            ? sys::getDefaultTargetTriple() : cfg.target_triple;
#if LLVM_VERSION_MAJOR >= 21
        mod->setTargetTriple(llvm::Triple(triple0));
#else
        mod->setTargetTriple(triple0);
#endif
    }

    // Codegen
    try {
        ASTCodegen cg(ctx, *mod);
        cg.gen_module(ast);
    } catch (const std::exception& e) {
        res.error = std::string("Codegen exception: ") + e.what();
        return res;
    }

    // Optional: dump LLVM IR
    if (cfg.emit_llvm_ir) {
        std::string ir_path = output_obj + ".ll";
        std::error_code ec;
        raw_fd_ostream ll_out(ir_path, ec);
        if (!ec) {
            mod->print(ll_out, nullptr);
            res.llvm_ir_path = ir_path;
        }
    }

    // Select target
    // LLVM 21: Module stores a Triple (setTargetTriple(Triple))
    // and Target::createTargetMachine takes a Triple.
    // LLVM 22: TargetRegistry::lookupTarget takes a Triple
    // (the StringRef overload is gone). Older LLVM takes the
    // triple as a string in all three places.
    std::string triple = cfg.target_triple.empty()
        ? sys::getDefaultTargetTriple() : cfg.target_triple;
    llvm::Triple target_triple(triple);
#if LLVM_VERSION_MAJOR >= 21
    mod->setTargetTriple(target_triple);
#else
    mod->setTargetTriple(triple);
#endif

    std::string err_str;
#if LLVM_VERSION_MAJOR >= 22
    const Target* tgt = TargetRegistry::lookupTarget(target_triple, err_str);
#else
    const Target* tgt = TargetRegistry::lookupTarget(triple, err_str);
#endif
    if (!tgt) { res.error = "Target lookup failed: " + err_str; return res; }

    TargetOptions opts;
    XP_RM rm;
    if (cfg.pic) rm = Reloc::PIC_;

    // "native" is a clang/llvm-mc CLI convenience alias — it is NOT a
    // real MCPU string the C++ TargetMachine API understands (caught
    // by actually running this against real LLVM for the first time:
    // createTargetMachine("native", ...) doesn't error out cleanly,
    // it silently produces a subtarget that doesn't match the host's
    // real capabilities — "'native' is not a recognized processor for
    // this target" from LLVM's own diagnostics, followed by a fatal
    // "64-bit code requested on a subtarget that doesn't support it").
    // The correct way to ask for "whatever CPU is actually running
    // this" in the C++ API is sys::getHostCPUName().
    std::string cpu = cfg.cpu.empty() || cfg.cpu == "native"
                     ? std::string(sys::getHostCPUName()) : cfg.cpu;
    std::string feat = cfg.features;

    auto TM = std::unique_ptr<TargetMachine>(
#if LLVM_VERSION_MAJOR >= 21
        tgt->createTargetMachine(target_triple, cpu, feat, opts, rm));
#else
        tgt->createTargetMachine(triple, cpu, feat, opts, rm));
#endif
    mod->setDataLayout(TM->createDataLayout());

    // Reloc::PIC_ on the TargetMachine alone was not enough — caught
    // by actually linking real generated output: a program with any
    // string literal (needing a real relocation against .rodata)
    // failed with "relocation R_X86_64_32 ... can not be used when
    // making a PIE object", even with cfg.pic true. The module itself
    // also needs its own PIC/PIE level module flags for the code
    // generator to consistently treat every relocation as PIC-safe —
    // Reloc::Model on the TargetMachine governs the default codegen
    // relocation model, but these module flags are what several
    // codegen paths (including how a global constant's address gets
    // materialized) actually key off of. BigPIC/Large matches what a
    // normal position-independent Linux executable needs — the same
    // thing `-fPIE -fPIC` would produce from clang/gcc — matching
    // what the system `cc` this backend shells out to for the final
    // link step (see link_binary below) links by default.
    if (cfg.pic) {
        mod->setPICLevel(PICLevel::BigPIC);
        mod->setPIELevel(PIELevel::Large);
    }

    // Optimise
    run_optimisations(*mod, TM.get(), cfg.opt_level);

    // Verify module
    std::string verr;
    raw_string_ostream vs(verr);
    if (verifyModule(*mod, &vs)) {
        if (cfg.verbose) errs() << "[xphage llvm] module verify warning: " << verr << "\n";
    }

    // Emit object
    std::error_code ec;
    raw_fd_ostream dest(output_obj, ec, sys::fs::OF_None);
    if (ec) { res.error = "Cannot open output: " + ec.message(); return res; }

    legacy::PassManager PM;
    if (TM->addPassesToEmitFile(PM, dest, nullptr, XP_OBJ_FILETYPE)) {
        res.error = "Cannot emit object file for this target";
        return res;
    }
    PM.run(*mod);
    dest.flush();

    auto t1 = std::chrono::steady_clock::now();
    res.elapsed_ms = std::chrono::duration<double,std::milli>(t1-t0).count();
    res.output_obj  = output_obj;
    res.success     = true;

    if (cfg.verbose)
        outs() << "[llvm] " << triple << " → " << output_obj
               << "  (" << res.elapsed_ms << " ms)\n";
    return res;
}

LLVMResult compile_ir(const xphage::ir::IRModule& mod,
                       const std::string& output_obj,
                       const LLVMConfig& cfg) {
    LLVMResult r;
    r.error = "compile_ir: the LLVM backend compiles from the AST; use compile_ast instead.";
    return r;
}

bool link_binary(const std::vector<std::string>& objs,
                 const std::string& xprt_lib,
                 const std::string& output_bin,
                 bool verbose,
                 const std::vector<std::string>& extra_libs,
                 const std::string& target_triple) {
    // WASI target: link with the wasi-sdk clang driver (crt1 +
    // wasi-libc + emulated getpid/signal/process-clocks/pthread
    // stubs xprt is built against). The SDK is located via
    // $XPHAGE_WASI_SDK / $WASI_SDK_PATH; xprt_lib must be the
    // matching runtime archive (xprt/libxprt-wasm32.a or
    // libxprt-wasm64.a, built by `make xprt-wasm` /
    // `make xprt-wasm64`), which the interface resolves.
    // NOTE: upstream wasi-sdk/wasi-libc ship no wasm64 sysroot
    // yet, so a wasm64-wasi link fails loudly in the SDK driver
    // until upstream lands one; codegen/object emission works.
    if (target_triple.find("wasm") != std::string::npos) {
        std::string sdk;
        if (const char* e = std::getenv("XPHAGE_WASI_SDK")) sdk = e;
        else if (const char* e = std::getenv("WASI_SDK_PATH")) sdk = e;
        if (sdk.empty()) {
            errs() << "[xphage link] wasm target needs the wasi-sdk: "
                      "set XPHAGE_WASI_SDK (or WASI_SDK_PATH) to its "
                      "install directory\n";
            return false;
        }
        std::string cmd = "\"" + sdk + "/bin/clang\" --target=" + target_triple;
        for (auto& o : objs) cmd += " \"" + o + "\"";
        if (!xprt_lib.empty()) cmd += " \"" + xprt_lib + "\"";
        cmd += " -lwasi-emulated-getpid -lwasi-emulated-signal"
               " -lwasi-emulated-process-clocks -lwasi-emulated-pthread"
               " -lm";
        for (auto& lib : extra_libs) cmd += " " + lib;
        cmd += " -o \"" + output_bin + "\"";
        if (verbose) errs() << "[xphage link] " << cmd << "\n";
        return std::system(cmd.c_str()) == 0;
    }
    // Build link command: cc objs... xprt.a -lm -lpthread -o bin
    std::string cmd = "cc";
    for (auto& o : objs) cmd += " \"" + o + "\"";
    if (!xprt_lib.empty()) cmd += " \"" + xprt_lib + "\"";
    cmd += " -lm -lpthread";
    // User FFI libraries (-L/-l on the command line), as the other
    // backends already forward them; without this an extern "C"
    // call into a user library linked on every backend but LLVM.
    for (auto& lib : extra_libs) cmd += " " + lib;
#if defined(_WIN32)
    // xprt's net primitives are Winsock2-backed on Windows.
    cmd += " -lws2_32";
#endif
#if !defined(_WIN32) && !defined(__APPLE__) && !defined(__ANDROID__) && !defined(__FreeBSD__) && !defined(__OpenBSD__) && !defined(__NetBSD__) && !defined(__DragonFly__)
    // libstdc++fs is GCC-only; Apple Clang/libc++ has no such
    // library (see XP_FS_LINK_LIB in interface.cpp).
    cmd += " -lstdc++fs";
#endif
    std::string out = output_bin;
#if defined(_WIN32)
    if (out.size() < 4 || out.substr(out.size() - 4) != ".exe") out += ".exe";
#endif
    cmd += " -o \"" + out + "\"";
    if (verbose) errs() << "[xphage link] " << cmd << "\n";
    return std::system(cmd.c_str()) == 0;
}

} // namespace xphage::codegen_llvm

// Legacy bridge
void XPhageLLVMCompiler::compile_tokens(const std::vector<Token>& toks,
                                         std::string output_obj) {
    fprintf(stderr, "[llvm] token-based compile not supported in v4 — use compile_ast\n");
}

#endif // ENABLE_LLVM
