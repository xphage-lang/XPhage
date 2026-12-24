#!/usr/bin/env python3
"""Behavioural refinement check: diagnostic renderer model.

The colour and multi-line checks pinned strip-ANSI(colour)
== plain on emitted-diagnostic corpora.  The Lean core now
proves that property for every diagnostic record and
source bundle with ESC-free plain text
(diagStripAnsi_format_colour in
tests/formal/lean/XPhageCore.lean).  A theorem about a
model only binds the compiler if the model is the
compiler's renderer, so this check ties the two together:
it constructs Diagnostic values directly over a grid --
all four severities (Note and Help included, which no
emission site produces as a diagnostic severity today),
empty and present code, empty and present message, point
and multi-line spans (skipped line, adjacent, end_col
unset / 1 / set, two- and three-digit gutters, column 0),
present and absent source lines (including trailing
whitespace the tail underline trims), empty and present
file, secondary absent / labelled with source /
unlabelled without source / multi-line, help absent and
present -- renders each with the real C++
format_diagnostic through tests/formal/diag_driver.cpp,
and compares plain and colour byte for byte against the
mirror below, which transcribes the Lean model's
diagFormat definition by definition.  It also checks
strip-ANSI(colour) == plain with the same regex the
corpus checks use, on every grid point.

Honest scope: the grid is finite, so model-equals-C++ is
a differential over the grid, not a proof; the universal
quantification is over the model.  Suggested replacements
are not rendered by format_diagnostic and are not in the
model.  Plain text containing an ESC byte is outside the
theorem's hypotheses and outside this grid.

Usage: python3 tests/formal/check_renderer_behaviour.py [repo-root]
Exit: 0 when every grid point agrees, 1 on mismatch.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]
ANSI = re.compile(r"\x1b\[[0-9;]*m")

# ── Mirror of the Lean model (diagFormat and friends) ──────

SEVERITY_STR = ["error", "warning", "note", "help"]
SEVERITY_COLOR = ["\x1b[1;31m", "\x1b[1;33m",
                  "\x1b[1;36m", "\x1b[1;32m"]


def make_underline(col, length, gutter, marker):
    return " " * gutter + " | " + " " * col + marker * length


def last_line(span):
    line, _col, end_line, _end_col = span
    return end_line if end_line > line else line


def render_snippet(span, underline_len, marker, first, last,
                   color, reset):
    line, col, end_line, end_col = span
    if first == "":
        return ""
    multi = end_line > line and last != ""
    if multi:
        gutter = max(len(str(line)), len(str(last_line(span))))
    else:
        gutter = len(str(line))

    def pad(n):
        return " " * (gutter - len(str(n))) + str(n)

    col0 = col - 1 if col > 0 else 0
    out = " " * gutter + " |\n"
    out += pad(line) + " | " + first + "\n"
    if not multi:
        out += color + make_underline(col0, underline_len,
                                      gutter, marker) + reset + "\n"
    else:
        to_eol = len(first) - col0 if col0 < len(first) else 1
        out += color + make_underline(col0, to_eol, gutter,
                                      marker) + reset + "\n"
        if last_line(span) > line + 1:
            out += " " * gutter + " ...\n"
        out += pad(last_line(span)) + " | " + last + "\n"
        if end_col > 1:
            tail = end_col - 1
        else:
            tail = len(last.rstrip(" \t"))
            if tail == 0:
                tail = 1
        out += color + make_underline(0, tail, gutter,
                                      marker) + reset + "\n"
    out += " " * gutter + " |\n"
    return out


def diag_format(d, src, use_color):
    (code, sev, message, span, underline, secondary,
     sec_span, sec_label, help_text) = d
    p_first, p_last, s_first, s_last = src
    reset = "\x1b[0m" if use_color else ""
    color = SEVERITY_COLOR[sev] if use_color else ""
    bold = "\x1b[1m" if use_color else ""
    out = color + SEVERITY_STR[sev]
    if code != "":
        out += "[" + code + "]"
    out += reset + bold + ": " + message + reset + "\n"
    out += "  --> " + (span[4] or "<unknown>") + ":"
    out += str(span[0]) + ":" + str(span[1]) + "\n"
    out += render_snippet(span[:4], underline, "^",
                          p_first, p_last, color, reset)
    if secondary:
        out += "  --> " + (sec_span[4] or "<unknown>") + ":"
        out += str(sec_span[0]) + ":" + str(sec_span[1])
        if sec_label != "":
            out += " (" + sec_label + ")"
        out += "\n"
        out += render_snippet(sec_span[:4], 1, "-",
                              s_first, s_last, color, reset)
    if help_text is not None:
        out += "  = " + (SEVERITY_COLOR[3] if use_color else "")
        out += "help" + reset + ": " + help_text + "\n"
    return out


# ── The grid, in the driver's enumeration order ────────────

def grid():
    severities = [0, 1, 2, 3]
    codes = ["", "XP2001"]
    messages = ["boom `x`", ""]
    spans = [(1, 1, 0, 0, 1), (3, 8, 0, 0, 6), (10, 0, 0, 0, 1),
             (2, 1, 4, 11, 1), (2, 1, 3, 5, 1), (5, 1, 7, 0, 5),
             (5, 1, 7, 1, 5), (100, 20, 102, 3, 2)]
    sources = [("pulse f() {", "  return 1"), ("", ""),
               ("x", ""), ("  shadow y = 2  \t ", "last line   "),
               ("a", "b")]
    files = ["main.xp", ""]
    for sev in severities:
        for code in codes:
            for message in messages:
                for (line, col, el, ec, underline) in spans:
                    for (first, last) in sources:
                        for file in files:
                            for secondary in [0, 1, 2, 3]:
                                for help_flag in [False, True]:
                                    span = (line, col, el, ec, file)
                                    sec_span = (0, 0, 0, 0, file)
                                    sec_label = ""
                                    s_first = s_last = ""
                                    if secondary == 1:
                                        sec_span = (1, 1, 0, 0, file)
                                        sec_label = ("previous "
                                                     "definition here")
                                        s_first = "pulse f() {"
                                    elif secondary == 2:
                                        sec_span = (9, 0, 0, 0, file)
                                    elif secondary == 3:
                                        sec_span = (1, 1, 3, 0, file)
                                        sec_label = "declared here"
                                        s_first = "forge Point {"
                                        s_last = "}"
                                    d = (code, sev, message, span,
                                         underline, secondary != 0,
                                         sec_span, sec_label,
                                         "try `y` instead"
                                         if help_flag else None)
                                    src = (first, last,
                                           s_first, s_last)
                                    yield d, src


def main():
    cxx = os.environ.get("CXX", "c++")
    includes = ["include", "compiler/xphage_sema/include",
                "compiler/xphage_ast/include"]
    sources = ["tests/formal/diag_driver.cpp",
               "compiler/xphage_sema/src/diagnostic.cpp"]
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "diag_driver"
        build = subprocess.run(
            [cxx, "-std=c++17"]
            + [f"-I{ROOT / i}" for i in includes]
            + [str(ROOT / s) for s in sources]
            + ["-o", str(driver)],
            capture_output=True, text=True)
        if build.returncode != 0:
            print("FAIL diag driver build")
            print(build.stderr[-2000:])
            return 1
        out = subprocess.run([str(driver)], capture_output=True,
                             text=True).stdout
    # Parse the length-prefixed records.
    records = []
    pos = 0
    while pos < len(out):
        assert out.startswith("CASE ", pos), out[pos:pos + 40]
        pos = out.index("\n", pos) + 1
        assert out.startswith("PLAIN ", pos)
        end = out.index("\n", pos)
        n = int(out[pos + 6:end])
        plain = out[end + 1:end + 1 + n]
        pos = end + 1 + n
        assert out.startswith("COLOUR ", pos), out[pos:pos + 40]
        end = out.index("\n", pos)
        n = int(out[pos + 7:end])
        colour = out[end + 1:end + 1 + n]
        pos = end + 1 + n
        records.append((plain, colour))
    cases = list(grid())
    if len(records) != len(cases):
        print(f"FAIL grid size: driver {len(records)} "
              f"mirror {len(cases)}")
        return 1
    failures = 0
    for i, ((d, src), (plain, colour)) in enumerate(
            zip(cases, records)):
        want_plain = diag_format(d, src, False)
        want_colour = diag_format(d, src, True)
        if plain != want_plain or colour != want_colour:
            failures += 1
            if failures <= 3:
                print(f"FAIL case {i} d={d!r} src={src!r}")
                print(f"  plain  want {want_plain!r}")
                print(f"  plain  got  {plain!r}")
                print(f"  colour want {want_colour!r}")
                print(f"  colour got  {colour!r}")
        elif ANSI.sub("", colour) != plain:
            failures += 1
            if failures <= 3:
                print(f"FAIL strip case {i}: {colour!r} "
                      f"!= plain {plain!r}")
    if failures:
        print(f"\nRENDERER BEHAVIOUR CHECK FAILED: "
              f"{failures} of {len(cases)} grid points")
        return 1
    print(f"renderer behaviour check: C++ format_diagnostic "
          f"agrees with the Lean model mirror, and "
          f"strip-ANSI(colour) == plain, on {len(cases)} "
          f"grid points (all severities and span shapes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
