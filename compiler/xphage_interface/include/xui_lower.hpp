#pragma once
// ============================================================
// xui_lower — compiler-native declarative .xui lowering
// AeonCoreX — github.com/xphage-lang
//
// Lowers the declarative Fusion UI vocabulary (vision book
// Ch. 16-18 + README Fusion section: `fusion Name { ... }`,
// Orbit/OrbitH/Signal/Mesh/Scaffold, Vision/Trigger/Input/
// Toggle/Slider/Image/Spacer/Divider, weave() chains, atom
// styles, flux + emit/absorb) to builder-API XPhage source,
// which then flows through the normal lex/parse/sema/codegen
// pipeline on every backend. This replaces the Python
// prototype (fusion-ui/tools/xui_compile.py), which is kept
// only as a test oracle; the accepted subset and diagnostics
// deliberately mirror it, with two changes:
//
//   * flux reactive observer: there is NO generated
//     update_<Screen> pulse. The compiler tracks, per bound
//     Vision(f"...{count}..."), exactly which flux variables
//     its template depends on, and inlines a re-render of
//     only the dependent bound nodes immediately after each
//     flux assignment in an absorb handler. A flux change
//     therefore re-renders bound views with no hand-written
//     or generated update plumbing in user code.
//   * an absorb body the subset cannot lower is a hard
//     error (XP2100), never a warning with the handler
//     silently dropped.
//
// The lowered program provides, per screen, build_<Name>(e)
// -> int (root node id), ACTION_<EVENT> constants, the flux
// declarations, and absorb_event(e, action) when handlers
// exist. It deliberately provides no main(): the driver
// synthesizes one (synthesize_xui_main) only when the whole
// build has no main of its own, so a .xui screen can be
// driven by a hand-written .xp0 shell instead.
// ============================================================
#include <string>
#include <vector>

namespace xphage::interface {

struct XuiLowerResult {
    bool declarative = false;          // file uses `fusion Name { ... }`
    bool ok = false;                   // lowering succeeded
    std::string xp_source;             // lowered builder-API source
    std::vector<std::string> screens;  // fusion screen names, in order
    std::string error;                 // "path:line:col: error[XP2100]: ..."
};

// True when `source` contains a top-level declarative screen
// (`fusion Name {`). Legacy .xui files without one keep the
// old parse path untouched.
bool is_declarative_xui(const std::string& source);

// Lower one declarative .xui file. `path` is used only for
// diagnostics and the generated header comment.
XuiLowerResult lower_xui(const std::string& path, const std::string& source);

// Screenshot main for a standalone .xui build (no user main):
// builds the first screen at 420x760 on the Fusion default
// background, renders one frame, writes <stem>.png under the
// optional output-directory argument. Mirrors the prototype
// tool's default main (initial frame, no simulated clicks).
std::string synthesize_xui_main(const std::string& screen,
                                const std::string& stem);

} // namespace xphage::interface
