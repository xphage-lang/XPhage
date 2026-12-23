#!/usr/bin/env python3
"""Behavioural refinement check: real C++ lexer vs Lean model.

The table check (check_refinement.py) proves the modelled
tables agree with the C++ tables.  This check goes one step
further, to behaviour: it compiles a small driver around the
real lexer (lex_driver.cpp), runs it over a pinned corpus,
and compares the token stream — kind, value, suffix — with
the expected stream.  The same corpus and expected streams
are pinned in the Lean model as `lexSource` examples in
tests/formal/lean/XPhageCore.lean (the "behavioural
refinement" section), so the C++ lexer and the modelled
lexer agree on every corpus input, token for token.

Honest scope: a corpus differential, not a proof over all
inputs.  It covers keyword/identifier maximal munch, the
~link token, comments, operator maximal munch, integer and
float literals with type suffixes, radix literals, strings,
f-strings, char literals and the tuple-index number rule.
Positions, error recovery and parser behaviour are not
checked here.

Usage: python3 tests/formal/check_lex_behaviour.py [repo-root]
Exit: 0 when every corpus stream agrees, 1 on any mismatch.
"""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

# (source, [(kind, value, suffix), ...]) — pinned identically
# in the Lean model.  Keep the two in sync: a corpus change
# here without the Lean examples (or the reverse) is a
# refinement claim about nothing.
CORPUS = [
    (
        "pulse main() -> int { shadow x = 42i32; beam x + 1; }",
        [
            ("keyword", "pulse", ""), ("ident", "main", ""),
            ("op", "(", ""), ("op", ")", ""), ("op", "->", ""),
            ("keyword", "int", ""), ("op", "{", ""),
            ("keyword", "shadow", ""), ("ident", "x", ""),
            ("op", "=", ""), ("intLit", "42", "i32"),
            ("op", ";", ""), ("keyword", "beam", ""),
            ("ident", "x", ""), ("op", "+", ""),
            ("intLit", "1", ""), ("op", ";", ""),
            ("op", "}", ""), ("eof", "", ""),
        ],
    ),
    (
        'pulsex ~link "net" // hi\n/* block */ 3.14f32 0xFFu8 <<= |>',
        [
            ("ident", "pulsex", ""), ("link", "~link", ""),
            ("stringLit", "net", ""),
            ("floatLit", "3.14", "f32"),
            ("intLit", "255", "u8"), ("op", "<<=", ""),
            ("op", "|>", ""), ("eof", "", ""),
        ],
    ),
    (
        "a <<= 2 b -> c d => e f :: g h .. i j |> k",
        [
            ("ident", "a", ""), ("op", "<<=", ""),
            ("intLit", "2", ""), ("ident", "b", ""),
            ("op", "->", ""), ("ident", "c", ""),
            ("ident", "d", ""), ("op", "=>", ""),
            ("ident", "e", ""), ("ident", "f", ""),
            ("op", "::", ""), ("ident", "g", ""),
            ("ident", "h", ""), ("op", "..", ""),
            ("ident", "i", ""), ("ident", "j", ""),
            ("op", "|>", ""), ("ident", "k", ""),
            ("eof", "", ""),
        ],
    ),
    (
        "42 42i32 3.14 1e5 0b101 0o17",
        [
            ("intLit", "42", ""), ("intLit", "42", "i32"),
            ("floatLit", "3.14", ""), ("floatLit", "1e5", ""),
            ("intLit", "5", ""), ("intLit", "0", ""),
            ("ident", "o17", ""), ("eof", "", ""),
        ],
    ),
    (
        '"hi" f"yo {x}" \'a\'',
        [
            ("stringLit", "hi", ""),
            ("fstringLit", "yo {x}", ""),
            ("charLit", "97", ""), ("eof", "", ""),
        ],
    ),
    (
        "shadow shadowx int intx true null",
        [
            ("keyword", "shadow", ""), ("ident", "shadowx", ""),
            ("keyword", "int", ""), ("ident", "intx", ""),
            ("keyword", "true", ""), ("keyword", "null", ""),
            ("eof", "", ""),
        ],
    ),
    (
        "x.0.0 y.5",
        [
            ("ident", "x", ""), ("op", ".", ""),
            ("intLit", "0", ""), ("op", ".", ""),
            ("intLit", "0", ""), ("ident", "y", ""),
            ("op", ".", ""), ("intLit", "5", ""),
            ("eof", "", ""),
        ],
    ),
]


def main() -> int:
    cxx = os.environ.get("CXX", "c++")
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "lex_driver"
        build = subprocess.run(
            [
                cxx, "-std=c++17",
                f"-I{ROOT / 'include'}",
                f"-I{ROOT / 'compiler/xphage_lexer/include'}",
                str(ROOT / "tests/formal/lex_driver.cpp"),
                str(ROOT / "compiler/xphage_lexer/src/lexer.cpp"),
                "-o", str(driver),
            ],
            capture_output=True, text=True,
        )
        if build.returncode != 0:
            print("FAIL lex driver build")
            print(build.stderr[-2000:])
            return 1
        failures = 0
        for source, expected in CORPUS:
            run = subprocess.run(
                [str(driver)], input=source,
                capture_output=True, text=True,
            )
            got = [
                tuple(line.split("\t"))
                for line in run.stdout.splitlines()
            ]
            if got == expected:
                print(f"ok   lex corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL lex corpus {source[:40]!r}")
                print(f"  expected {expected}")
                print(f"  got      {got}")
        if failures:
            print(f"\nLEX BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\nlex behaviour check: C++ lexer agrees with the "
            f"modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
