#pragma once
// ============================================================
// xphage/version.hpp — the single source of truth for the
// X-Phage product version in compiled code.
//
// The version lives in the VERSION file at the repository root;
// this constant MUST be kept in sync with it. Everything that
// prints a version (the --version banner, the REPL banner,
// generated-code headers, the CMake project version) reads the
// value from here / from the VERSION file — never hard-code a
// version string anywhere else.
//
// v0.1.1 is the current release; v0.1.0 was the first real stable release. All earlier version
// numbers that appeared in this tree (v1.0–v4.x, the 3.x line)
// were internal stub milestones, never shipped releases — see
// HISTORY.md.
// ============================================================

namespace xphage {

inline constexpr const char* VERSION = "0.1.1";

} // namespace xphage
