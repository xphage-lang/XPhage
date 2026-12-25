#!/usr/bin/env python3
"""Behavioural refinement check: multi-line spans + secondary
snippets.

Span used to be a point (line, col, file) plus an underline
length, with no end position, and the renderer took one
source line, so a construct spanning lines could only point
at its first line and a secondary span rendered as a bare
location line.  Span now carries an optional end position
(end_line/end_col, 0 = unset = the start, so point spans
are unchanged), the duplicate-definition family
(XP2010/XP2011) records the declaration's extent from its
subtree, and the renderer shows a multi-line span's first
and last line (carets to end of first line, a `...`
continuation marker when whole lines are skipped, carets
from column 1 to the end column on the last line) and a
secondary snippet with `-` markers wherever the source is
available.  This check pins five shapes byte for byte in
plain and colour rendering, the emission end fields, and
the strip-ANSI-equals-plain property: a multi-line
duplicate pulse (skipped line in the primary, adjacent
secondary), a multi-line duplicate forge and enum (skipped
line in the secondary; field/variant nodes record no
column, so end_col is 0 and the tail underline runs to the
last line's text), a single-line duplicate pulse (end on
the start line; rendering otherwise as before plus the
secondary snippet), and an XP3020 loan (point spans, end
unset, secondary snippet shown).  Same corpus pinned in
Lean as multilineCorpusSources / multilineCorpusExpected /
multilineCorpusRendered / multilineCorpusColour.

Primary sources for the shape: the rustc dev guide's
diagnostics chapter (a Span is a range; primary spans get
`^`, secondary spans `-`, labels on both), Clang's
diagnostics subsystem (a SourceLocation caret plus
SourceRanges highlighted per line; TextDiagnostic splits a
multi-line range into per-line segments), with Maranget
(JFP 2007) and Leroy (CACM 2009) as cited in the earlier
diagnostic sections — diagnostics as specified behaviour,
behavioural refinement by differential testing.  The
first/last-line elision, gutter and marker choices are
this project's own; no code copied.

Honest scope: corpus differential.  Only the
duplicate-definition family records an extent today; other
emission sites still emit point spans and render as
before.  A declaration's end is its last inner token, not
its closing brace (no AST node carries the brace), and
some node kinds record no column, leaving end_col 0.
Suggested replacements still have no emission site.

Usage: python3 tests/formal/check_multiline_behaviour.py [repo-root]
Exit: 0 when every corpus emission and rendering agrees, 1
on any mismatch.
"""

import glob
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]
ANSI = re.compile(r"\x1b\[[0-9;]*m")

# (source, [(code, line, col, severity, underline, end_line,
# end_col, has_secondary, secondary_line, secondary_col,
# secondary_end_line, secondary_end_col, secondary_label,
# message)], ok, plain_rendered, colour_rendered)
CORPUS = [('pulse f() -> int {\n  return 1\n}\npulse f() -> int {\n  shadow y = 2\n  return y\n}\npulse main() -> int { return f() }\n', [('XP2010', 4, 1, 'error', 1, 6, 11, 1, 1, 1, 2, 11, 'previous definition of `f` here', 'the function `f` is defined multiple times')], 0, 'error[XP2010]: the function `f` is defined multiple times\n  --> <corpus>:4:1\n  |\n4 | pulse f() -> int {\n  | ^^^^^^^^^^^^^^^^^^\n  ...\n6 |   return y\n  | ^^^^^^^^^^\n  |\n  --> <corpus>:1:1 (previous definition of `f` here)\n  |\n1 | pulse f() -> int {\n  | ------------------\n2 |   return 1\n  | ----------\n  |\n---\n', '\x1b[1;31merror[XP2010]\x1b[0m\x1b[1m: the function `f` is defined multiple times\x1b[0m\n  --> <corpus>:4:1\n  |\n4 | pulse f() -> int {\n\x1b[1;31m  | ^^^^^^^^^^^^^^^^^^\x1b[0m\n  ...\n6 |   return y\n\x1b[1;31m  | ^^^^^^^^^^\x1b[0m\n  |\n  --> <corpus>:1:1 (previous definition of `f` here)\n  |\n1 | pulse f() -> int {\n\x1b[1;31m  | ------------------\x1b[0m\n2 |   return 1\n\x1b[1;31m  | ----------\x1b[0m\n  |\n---\n'), ('forge Point {\n  x: int\n  y: int\n}\nforge Point {\n  z: int\n}\npulse main() -> int { return 0 }\n', [('XP2011', 5, 1, 'error', 5, 6, 0, 1, 1, 1, 3, 0, 'previous definition of `Point` here', 'the type `Point` is defined multiple times')], 0, 'error[XP2011]: the type `Point` is defined multiple times\n  --> <corpus>:5:1\n  |\n5 | forge Point {\n  | ^^^^^^^^^^^^^\n6 |   z: int\n  | ^^^^^^^^\n  |\n  --> <corpus>:1:1 (previous definition of `Point` here)\n  |\n1 | forge Point {\n  | -------------\n  ...\n3 |   y: int\n  | --------\n  |\n---\n', '\x1b[1;31merror[XP2011]\x1b[0m\x1b[1m: the type `Point` is defined multiple times\x1b[0m\n  --> <corpus>:5:1\n  |\n5 | forge Point {\n\x1b[1;31m  | ^^^^^^^^^^^^^\x1b[0m\n6 |   z: int\n\x1b[1;31m  | ^^^^^^^^\x1b[0m\n  |\n  --> <corpus>:1:1 (previous definition of `Point` here)\n  |\n1 | forge Point {\n\x1b[1;31m  | -------------\x1b[0m\n  ...\n3 |   y: int\n\x1b[1;31m  | --------\x1b[0m\n  |\n---\n'), ('enum Color {\n  Red\n  Green\n}\nenum Color {\n  Blue\n}\npulse main() -> int { return 0 }\n', [('XP2011', 5, 1, 'error', 5, 6, 0, 1, 1, 1, 3, 0, 'previous definition of `Color` here', 'the type `Color` is defined multiple times')], 0, 'error[XP2011]: the type `Color` is defined multiple times\n  --> <corpus>:5:1\n  |\n5 | enum Color {\n  | ^^^^^^^^^^^^\n6 |   Blue\n  | ^^^^^^\n  |\n  --> <corpus>:1:1 (previous definition of `Color` here)\n  |\n1 | enum Color {\n  | ------------\n  ...\n3 |   Green\n  | -------\n  |\n---\n', '\x1b[1;31merror[XP2011]\x1b[0m\x1b[1m: the type `Color` is defined multiple times\x1b[0m\n  --> <corpus>:5:1\n  |\n5 | enum Color {\n\x1b[1;31m  | ^^^^^^^^^^^^\x1b[0m\n6 |   Blue\n\x1b[1;31m  | ^^^^^^\x1b[0m\n  |\n  --> <corpus>:1:1 (previous definition of `Color` here)\n  |\n1 | enum Color {\n\x1b[1;31m  | ------------\x1b[0m\n  ...\n3 |   Green\n\x1b[1;31m  | -------\x1b[0m\n  |\n---\n'), ('pulse f() -> int { return 1 }\npulse f() -> int { return 2 }\npulse main() -> int { return f() }\n', [('XP2010', 2, 1, 'error', 1, 2, 28, 1, 1, 1, 1, 28, 'previous definition of `f` here', 'the function `f` is defined multiple times')], 0, 'error[XP2010]: the function `f` is defined multiple times\n  --> <corpus>:2:1\n  |\n2 | pulse f() -> int { return 2 }\n  | ^\n  |\n  --> <corpus>:1:1 (previous definition of `f` here)\n  |\n1 | pulse f() -> int { return 1 }\n  | -\n  |\n---\n', '\x1b[1;31merror[XP2010]\x1b[0m\x1b[1m: the function `f` is defined multiple times\x1b[0m\n  --> <corpus>:2:1\n  |\n2 | pulse f() -> int { return 2 }\n\x1b[1;31m  | ^\x1b[0m\n  |\n  --> <corpus>:1:1 (previous definition of `f` here)\n  |\n1 | pulse f() -> int { return 1 }\n\x1b[1;31m  | -\x1b[0m\n  |\n---\n'), ('pulse main() -> int {\n  shadow v = spawn Vec<int> {}\n  v.push(1)\n  shadow r: ref Vec<int> = v\n  v.push(2)\n  return r.len()\n}\n', [('XP3020', 5, 5, 'error', 1, 0, 0, 1, 4, 0, 4, 29, 'loan `r` issued here', 'mutating `v` while loan `r` of `v` is still live: the loan would observe stale storage')], 0, 'error[XP3020]: mutating `v` while loan `r` of `v` is still live: the loan would observe stale storage\n  --> <corpus>:5:5\n  |\n5 |   v.push(2)\n  |     ^\n  |\n  --> <corpus>:4:0 (loan `r` issued here)\n  |\n4 |   shadow r: ref Vec<int> = v\n  | -\n  |\n  = help: use `r` before this mutation, re-borrow after it, or bind a plain copy before mutating\n---\n', '\x1b[1;31merror[XP3020]\x1b[0m\x1b[1m: mutating `v` while loan `r` of `v` is still live: the loan would observe stale storage\x1b[0m\n  --> <corpus>:5:5\n  |\n5 |   v.push(2)\n\x1b[1;31m  |     ^\x1b[0m\n  |\n  --> <corpus>:4:0 (loan `r` issued here)\n  |\n4 |   shadow r: ref Vec<int> = v\n\x1b[1;31m  | -\x1b[0m\n  |\n  = \x1b[1;32mhelp\x1b[0m: use `r` before this mutation, re-borrow after it, or bind a plain copy before mutating\n---\n')]


def main() -> int:
    cxx = os.environ.get("CXX", "c++")
    includes = [
        "include",
        "compiler/xphage_lexer/include",
        "compiler/xphage_parse/include",
        "compiler/xphage_sema/include",
        "compiler/xphage_ast/include",
        "compiler/xphage_middle/include",
        "compiler/xphage_lysogen/include",
        "compiler/xphage_generics/include",
    ]
    sources = [
        "tests/formal/sema_driver.cpp",
        "compiler/xphage_lexer/src/lexer.cpp",
        "compiler/xphage_parse/src/parser.cpp",
    ] + sorted(
        str(Path(p).relative_to(ROOT))
        for p in glob.glob(str(ROOT / "compiler/xphage_sema/src/*.cpp"))
    )
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "sema_driver"
        build = subprocess.run(
            [cxx, "-std=c++17"]
            + [f"-I{ROOT / i}" for i in includes]
            + [str(ROOT / s) for s in sources]
            + ["-o", str(driver)],
            capture_output=True, text=True,
        )
        if build.returncode != 0:
            print("FAIL sema driver build")
            print(build.stderr[-2000:])
            return 1
        failures = 0
        for source, expected, want_ok, want_plain, want_colour in CORPUS:
            run = subprocess.run(
                [str(driver)], input=source,
                capture_output=True, text=True,
            )
            got = []
            got_ok = None
            for line in run.stdout.splitlines():
                p = line.split("\t")
                if p[0] == "ok":
                    got_ok = int(p[1])
                    continue
                got.append((p[0], int(p[1]), int(p[2]), p[4],
                            int(p[5]), int(p[13]), int(p[14]),
                            int(p[7]), int(p[8]), int(p[9]),
                            int(p[15]), int(p[16]), p[10], p[3]))
            plain = subprocess.run(
                [str(driver), "render"], input=source,
                capture_output=True, text=True,
            ).stdout
            colour = subprocess.run(
                [str(driver), "render-color"], input=source,
                capture_output=True, text=True,
            ).stdout
            if (got == [tuple(r) for r in expected]
                    and got_ok == want_ok
                    and plain == want_plain
                    and colour == want_colour
                    and ANSI.sub("", colour) == plain):
                print(f"ok   multiline corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL multiline corpus {source[:40]!r}")
                print(f"  expected {expected} ok={want_ok}")
                print(f"  got      {got} ok={got_ok}")
                if plain != want_plain:
                    print(f"  expected plain {want_plain!r}")
                    print(f"  got plain      {plain!r}")
                if colour != want_colour:
                    print(f"  expected colour {want_colour!r}")
                    print(f"  got colour      {colour!r}")
                if ANSI.sub("", colour) != plain:
                    print("  stripped colour != plain")
        if failures:
            print(f"\nMULTILINE BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\nmultiline behaviour check: C++ multi-line spans, "
            f"secondary snippets and rendering agree with the "
            f"modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
