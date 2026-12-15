#pragma once
// ============================================================
// Lysogen Memory Model, Phase 4 — Tri-Modular Trust Zone
//
// Every source file carries a trust zone from its extension:
//   .xh  Logic    — strictest: no FFI, no unsafe/raw pointers,
//                   no ambient authority (shell/env/glob/net)
//   .xui UI       — declarative + flux; same capability limits
//                   as Logic, and no mutable alias may enter or
//                   leave through a pulse signature
//   .xp0 Engine   — full capability: FFI, raw buffers, unsafe,
//                   platform shell live here, declared and
//                   counted by the unsafe-surface report
//   .xp  Beginner — all layers in one file; capability is
//                   allowed for compatibility and counted, and
//                   --zone=strict turns the same findings into
//                   errors when a project is ready to split
//
// Zone crossing ownership rule: data crosses a zone boundary
// by value copy, owned transfer (`own`), immutable share
// (`ref`), generational handle, or an FFI capsule declared in
// the Engine zone. An undeclared mutable alias does not cross:
// a `mut_ref` return from Logic/UI, or a `mut_ref` parameter
// into UI, is XP3014. A `mut_ref` parameter into Logic is a
// declared lend and stays legal (the stdlib API uses it).
//
// Migration rule: findings are warnings by default in the
// restricted zones and silent in .xp/.xp0, so no existing
// project breaks. `--zone=strict` promotes every finding to
// an error; `--zone=off` silences them. Stdlib modules
// (library/<mod>/<mod>.xh) are the trusted implementation
// layer: their extern surface is counted in the report, never
// warned about, because wrapping FFI is their job.
//
// The analysis is purely syntactic over the merged AST, keyed
// by each node's span file, so it runs identically before
// every backend and adds no runtime cost to generated code.
// ============================================================
#include "xphage/ast.hpp"
#include <cstdint>
#include <string>
#include <vector>

namespace xphage::interface {

enum class Zone { Logic, UI, Engine, Beginner, Unknown };
enum class ZoneMode { Warn, Strict, Off };

Zone zone_of_path(const std::string& path);
const char* zone_name(Zone z);
// True for .../library/<mod>/<mod>.xh (the trusted stdlib).
bool is_stdlib_path(const std::string& path);

struct ZoneIssue {
    std::string code;    // XP3010..XP3014
    std::string path;
    uint32_t    line = 1;
    Zone        zone = Zone::Unknown;
    std::string message; // full teaching message, no severity prefix
};

struct ZoneAnalysis {
    std::vector<ZoneIssue> issues;
    std::string report; // --unsafe-report text
};

// Analyse a merged program (user files + merged stdlib). Nodes
// are attributed to zones by span.file; a lowered declarative
// .xui (span file "<path>.xui.lowered.xp") counts as UI.
ZoneAnalysis analyze_zones(const Program& prog);

} // namespace xphage::interface
