#pragma once
// ============================================================
// xphage_interface — Compiler Pipeline
// Source → Lex → Parse → IR → Codegen → Binary
// AeonCoreX — github.com/xphage-lang
// ============================================================
#include "xphage/ast.hpp"
#include "zone.hpp"
#include "diagnostic.hpp"
#include <string>
#include <vector>
#include <cctype>
#include <cstdlib>
#ifndef _WIN32
#include <sys/wait.h>
#endif

namespace xphage::interface {

enum class Backend  { Transpiler, LLVM, XIL, Lysogen };
enum class EmitKind { Binary, Transpiled, AST, IR, LLVMir, Object, Xcu };

struct CompileConfig {
    std::string source_path;
    std::string output_path   = "a.out";
    std::string target_triple;          // empty = auto-detect
    Backend     backend       = Backend::Transpiler;
    EmitKind    emit          = EmitKind::Binary;
    bool        optimize      = false;
    bool        verbose       = false;
    bool        emit_warnings = true;
    bool        message_format_json = false; // --message-format=json
    bool        allocation_report = false; // print Lysogen Phase 2 report, no codegen
    bool        unsafe_report = false;     // print Lysogen Phase 4 unsafe-surface report, no codegen
    bool        layout_report = false;     // print Lysogen Phase 5 layout report, no codegen
    // Lysogen Phase 7 profile-guided optimization: generate =
    // build a training binary that writes this profile file on
    // exit; use = rebuild guided by a profile a training run
    // wrote (Vec presizing, probe-arm order, hot-pulse layout).
    bool        auto_capsule = true;  // bounded automatic arena placement for loop bodies
    std::string pgo_generate;
    std::string pgo_use;
    ZoneMode    zone_mode = ZoneMode::Warn; // trust-zone findings: warn (default) / strict (errors) / off
    // Extra linker arguments for FFI / native dependencies, e.g.
    // {"-L/path/to/libs", "-lnative_demo"} or a direct .a/.so path
    // such as "/path/to/libnative_demo.a". Passed through verbatim
    // to the final C++ link command (transpiler backend) or to the
    // LLVM backend's link_binary step.
    std::vector<std::string> link_libs;
    // Root directory containing the stdlib modules (io/, math/,
    // string/, etc.), each as <library_path>/<name>/<name>.xh.
    // Resolution order if empty: $XPHAGE_HOME/library, then a
    // path relative to the running executable, then ./library.
    std::string library_path;
};

struct CompileResult {
    bool                     success    = false;
    std::string              output_path;
    std::vector<std::string> errors;
    std::vector<std::string> warnings;
    // Structured form of the sema/pass diagnostics above, for
    // --message-format=json (errors/warnings keep the rendered
    // text for the human format).
    std::vector<xphage::diag::Diagnostic> diagnostics;
    double                   elapsed_ms = 0.0;
};

// ── AST-based project layer analysis ──────────────────────────
// Used by the driver's project-discovery logic to decide, *before*
// attempting any merge, whether a .xp file is self-sufficient or
// genuinely needs a sibling module. This replaces a purely
// filename-based "if main.xui exists, merge it" rule (which breaks
// when a .xp and a same-named Tri-Modular set both happen to exist
// for unrelated reasons — e.g. two independent examples of the same
// program) with a semantic one: does the .xp's own AST already
// have a real Logic declaration, a real UI declaration, and a real
// Execution entry point?
struct ProjectLayerAnalysis {
    bool has_logic     = false;  // any ForgeDecl/NexusDecl/non-body PulseDecl/etc.
    bool has_ui        = false;  // any FusionDecl/StrandDecl
    bool has_execution = false;  // a real entry point (pulse main, or any
                                  // top-level statement outside a function)
    bool is_self_sufficient = false; // has_logic-or-n/a AND has_execution
                                      // (UI is optional — not every program
                                      // has a UI layer at all)
    std::vector<std::string> declared_symbol_names; // forge/nexus/pulse names,
                                                      // for duplicate-symbol
                                                      // checks against a
                                                      // candidate sibling
                                                      // before merging
};
ProjectLayerAnalysis analyze_xp_layers(const std::string& xp_path);

// Extracts just the declared forge/nexus/pulse names from any
// source file — used by the driver's discovery logic to check a
// candidate sibling module for symbol-name overlap with a .xp's
// own declared symbols before deciding it's safe to merge them.
std::vector<std::string> declared_symbol_names_in_file(const std::string& path);


// ── Generated-program naming / execution ─────────────────────
// On Windows the linked binary must carry .exe and be invoked
// as .\name.exe: cmd.exe (which std::system uses) rejects the
// POSIX ./name form ('.' is not recognized...). POSIX paths
// pass through unchanged.
inline std::string exe_path(std::string path) {
#ifdef _WIN32
    std::string base = path.substr(path.find_last_of("/\\") + 1);
    std::string lower = base;
    for (auto& c : lower) c = (char)tolower((unsigned char)c);
    if (lower.size() < 4 || lower.substr(lower.size() - 4) != ".exe")
        path += ".exe";
#endif
    return path;
}
inline std::string run_command(const std::string& path) {
#ifdef _WIN32
    std::string p = exe_path(path);
    for (auto& c : p) if (c == '/') c = '\\';
    bool has_dir = p.find('\\') != std::string::npos;
    bool drive = p.size() > 1 && p[1] == ':';
    if (!has_dir && !drive) p = ".\\" + p;
    if (p.find(' ') != std::string::npos)
        return "\"\"" + p + "\"\"";  // cmd /c ""path with spaces""
    return p;
#else
    if (path.find('/') == std::string::npos) return "./" + path;
    return path;
#endif
}
// Run a generated program and return ITS exit status, decoded.
// std::system returns a wait-status on POSIX, not an exit code:
// returning it raw from main() truncates to the low byte, so a
// panic (exit 101) or a segfaulting program reported success (0).
// Decode WEXITSTATUS for normal exits and use the shell convention
// 128+signal for signal deaths. On Windows std::system already
// returns the child's exit code directly.
inline int run_program(const std::string& path) {
    int status = std::system(run_command(path).c_str());
#ifdef _WIN32
    return status == -1 ? 1 : status;
#else
    if (status == -1) return 1;
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return 1;
#endif
}

// ── Source analysis for tools (LSP) ──────────────────────────
// Lex + parse + stdlib ~link resolution + real semantic analysis
// of one in-memory source buffer, without codegen. Diagnostics
// carry the file/line/col of the buffer's own declarations;
// diagnostics whose span file is a stdlib module are dropped
// (the editor cannot fix those from this buffer). `declarations`
// lists the buffer's own top-level names for completion/hover/
// go-to-definition.
struct SourceDiagnostic {
    std::string code;      // "XP2001" / "XP1000"
    std::string message;
    uint32_t    line = 1;  // 1-based
    uint32_t    col  = 1;  // 1-based
    uint32_t    length = 1;
    bool        is_error = true;
};
struct SourceDeclaration {
    std::string name;
    std::string kind;      // pulse / forge / enum / nexus / atom / ...
    std::string signature; // one-line human signature
    uint32_t    line = 1;
    uint32_t    col  = 1;
};
struct SourceAnalysis {
    std::vector<SourceDiagnostic>  diagnostics;
    std::vector<SourceDeclaration> declarations;
};
SourceAnalysis analyze_source(const std::string& path,
                              const std::string& source_text,
                              const std::string& library_path = "");

CompileResult compile(const CompileConfig& cfg);
int           run_file(const std::string& path);
void          start_repl();

// ── Single-file .xp support ───────────────────────────────────
CompileResult compile_xp(const CompileConfig& cfg);

// Split .xp file into .xh + .xui + .xp0 on disk
struct SplitConfig {
    std::string source_path;
    std::string output_dir  = ".";
    bool        dry_run     = false;
    bool        verbose     = false;
};
struct SplitResult {
    bool        success = false;
    std::string xh_path, xui_path, xp0_path;
    std::string error;
    int         logic_nodes = 0, ui_nodes = 0, exec_nodes = 0;
};
SplitResult split_xp(const SplitConfig& cfg);

// Smart multi-file compile (.xh + .xui + .xp0 / .xp in any combination)
CompileResult compile_multi(const std::vector<std::string>& paths,
                             const CompileConfig& base_cfg);

} // namespace xphage::interface
