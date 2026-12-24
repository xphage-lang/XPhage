#!/usr/bin/env python3
"""Behavioural refinement check: diagnostic emission vs model.

The analyser check pins code and message.  This check pins
the rest of emission: span (line, col), severity, underline
length and whether a help suggestion is attached, over a
multi-line corpus so spans are exercised.  Same driver
(sema_driver.cpp), same corpus pinned in Lean as
diagCorpusSources / diagCorpusExpected.

Honest scope: corpus differential; secondary spans,
suggested replacements, formatted rendering and XP3xxx
ownership diagnostics are not covered here.

Usage: python3 tests/formal/check_diag_behaviour.py [repo-root]
Exit: 0 when every corpus emission agrees, 1 on any mismatch.
"""

import glob
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

CORPUS = [('pulse main() -> int {\n  shadow counter = 1;\n  beam countr;\n}\n', [('XP2001', 3, 8, 'error', 6, 1, 'cannot find value `countr` in this scope')]), ('pulse main() -> int {\n  shadow x: int = "hi";\n  beam x;\n}\n', [('XP2065', 2, 19, 'error', 1, 1, 'mismatched types in initializer: expected `int`, found `str`')]), ('pulse main() -> int {\n  shadow x = 1;\n  shadow x = 2;\n  beam x;\n}\n', [('XP2020', 3, 0, 'warning', 1, 0, 'variable `x` shadows a previous declaration in the same scope')]), ('pulse f(a: int) -> int {\n  return a;\n}\npulse main() -> int {\n  beam f(1, 2);\n}\n', [('XP2004', 5, 10, 'error', 1, 1, 'this function takes 1 argument but 2 were supplied')])]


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
        for source, expected in CORPUS:
            run = subprocess.run(
                [str(driver)], input=source,
                capture_output=True, text=True,
            )
            got = []
            for line in run.stdout.splitlines():
                p = line.split("\t")
                if p[0] == "ok":
                    continue
                got.append((p[0], int(p[1]), int(p[2]), p[4],
                            int(p[5]), int(p[6]), p[3]))
            if got == expected:
                print(f"ok   diag corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL diag corpus {source[:40]!r}")
                print(f"  expected {expected}")
                print(f"  got      {got}")
        if failures:
            print(f"\nDIAG BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\ndiag behaviour check: C++ diagnostic emission "
            f"agrees with the modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
