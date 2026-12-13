#pragma once
// ============================================================
// xphage tools — fmt / doc / lsp subcommands
//
// Placement: these live in the compiler binary because each one
// needs compiler internals that are not a stable external API —
// the formatter needs the lexer's view of strings/comments, the
// LSP needs real semantic diagnostics, and the docs tool
// verifies examples by compiling them. Ecosystem tools (XPM,
// Spore, xforge) stay in their own repositories and treat the
// compiler as an external binary; the docs tool's output is
// plain static HTML + index.json, which is exactly what a
// registry like Spore can fetch without linking the compiler.
// ============================================================
#include <string>
#include <vector>

namespace xphage::tools {

// `xphage fmt [--check] <files...>` — format in place, or with
// --check report files that are not formatted (exit 1).
// With no files, formats stdin to stdout.
int cmd_fmt(const std::vector<std::string>& args);

// `xphage doc [--out=DIR] [--check-examples] <files...>` —
// generate API HTML + index.json from /// doc comments.
// --check-examples compiles and runs every ```xphage example
// (a `// expect: <line>` comment pins an expected output line).
int cmd_doc(const std::vector<std::string>& args);

// `xphage lsp` — Language Server Protocol over stdio:
// initialize, didOpen/didChange/didClose with live diagnostics
// from the real semantic analyzer, completion, hover,
// go-to-definition, shutdown/exit.
int cmd_lsp(const std::vector<std::string>& args);

// The formatter itself (also used by tests): idempotent,
// semicolon-less stdlib style, 4-space indent. Strings, char
// literals, f-strings and comments are preserved verbatim.
std::string format_source(const std::string& src);

} // namespace xphage::tools
