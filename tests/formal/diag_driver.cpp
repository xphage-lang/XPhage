// Differential-test driver for the diagnostic renderer
// model: constructs Diagnostic values directly (including
// severities and shapes no emission site produces today,
// e.g. Note) over a fixed grid, and prints the plain and
// colour rendering of each, length-prefixed, so
// check_renderer_behaviour.py can compare the real C++
// format_diagnostic against the Lean model's mirror
// (diagFormat in tests/formal/lean/XPhageCore.lean) byte
// for byte, and check strip-ANSI(colour) == plain on
// every grid point.  Test tooling only; not part of the
// compiler.
#include "diagnostic.hpp"

#include <iostream>
#include <string>
#include <vector>

namespace {

using xphage::diag::Diagnostic;
using xphage::diag::DiagSource;
using xphage::diag::Severity;

struct SpanShape {
    uint32_t line, col, end_line, end_col, underline;
};

struct SourceShape {
    const char* first;
    const char* last;
};

} // namespace

int main() {
    const Severity severities[] = {Severity::Error,
        Severity::Warning, Severity::Note, Severity::Help};
    const char* codes[] = {"", "XP2001"};
    const char* messages[] = {"boom `x`", ""};
    const SpanShape spans[] = {
        {1, 1, 0, 0, 1},     // point
        {3, 8, 0, 0, 6},     // point, wide underline
        {10, 0, 0, 0, 1},    // column 0, two-digit line
        {2, 1, 4, 11, 1},    // multi-line, skipped line
        {2, 1, 3, 5, 1},     // multi-line, adjacent
        {5, 1, 7, 0, 5},     // multi-line, end_col unset
        {5, 1, 7, 1, 5},     // multi-line, end_col 1
        {100, 20, 102, 3, 2} // three-digit gutter
    };
    const SourceShape sources[] = {
        {"pulse f() {", "  return 1"},
        {"", ""},
        {"x", ""},
        {"  shadow y = 2  \t ", "last line   "},
        {"a", "b"},
    };
    const char* files[] = {"main.xp", ""};
    // secondary: 0 none, 1 labelled point with source,
    // 2 unlabelled point without source,
    // 3 labelled multi-line with source
    const int secondaries[] = {0, 1, 2, 3};
    const bool helps[] = {false, true};

    long index = 0;
    for (Severity sev : severities)
    for (const char* code : codes)
    for (const char* message : messages)
    for (const SpanShape& span : spans)
    for (const SourceShape& source : sources)
    for (const char* file : files)
    for (int secondary : secondaries)
    for (bool help : helps) {
        Diagnostic d;
        d.code = code;
        d.severity = sev;
        d.message = message;
        d.span.line = span.line;
        d.span.col = span.col;
        d.span.file = file;
        d.span.end_line = span.end_line;
        d.span.end_col = span.end_col;
        d.underline_len = span.underline;
        DiagSource ds;
        ds.primary_first = source.first;
        ds.primary_last = source.last;
        if (secondary != 0) {
            d.has_secondary = true;
            d.secondary_span.file = file;
            if (secondary == 1) {
                d.secondary_span.line = 1;
                d.secondary_span.col = 1;
                d.secondary_label = "previous definition here";
                ds.secondary_first = "pulse f() {";
            } else if (secondary == 2) {
                d.secondary_span.line = 9;
                d.secondary_span.col = 0;
            } else {
                d.secondary_span.line = 1;
                d.secondary_span.col = 1;
                d.secondary_span.end_line = 3;
                d.secondary_span.end_col = 0;
                d.secondary_label = "declared here";
                ds.secondary_first = "forge Point {";
                ds.secondary_last = "}";
            }
        }
        if (help) d.help = "try `y` instead";
        std::string plain =
            xphage::diag::format_diagnostic(d, ds, false);
        std::string colour =
            xphage::diag::format_diagnostic(d, ds, true);
        std::cout << "CASE " << index++ << "\n";
        std::cout << "PLAIN " << plain.size() << "\n" << plain;
        std::cout << "COLOUR " << colour.size() << "\n" << colour;
    }
    return 0;
}
