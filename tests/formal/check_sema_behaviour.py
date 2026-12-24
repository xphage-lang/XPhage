#!/usr/bin/env python3
"""Behavioural refinement check: real C++ analyser vs Lean model.

The parser check pins parse trees.  This check goes one stage
further, to semantic analysis: it compiles a driver around the
real lexer+parser+analyser (sema_driver.cpp), runs it over a
pinned corpus, and compares the diagnostics — code and
message, in emission order — plus the ok verdict, with the
expected rows.  The same corpus is pinned in the Lean model
as semaCorpusSources / semaCorpusExpected, and every pinned
code is proved there to be in the diagnostic registry.

Corpus: undefined name (XP2001), initializer type mismatch
(XP2065), same-scope shadowing warning (XP2020, still ok),
a clean program, wrong argument count (XP2004), return type
mismatch (XP2065).

Honest scope: a corpus differential, not a proof over all
inputs.  Spans are pinned by the diagnostic check; ownership
(XP3xxx), generics and trait behaviour are not covered here.

Usage: python3 tests/formal/check_sema_behaviour.py [repo-root]
Exit: 0 when every corpus result agrees, 1 on any mismatch.
"""

import glob
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

CORPUS = [('pulse main() -> int { beam countr; }', [('XP2001', 'cannot find value `countr` in this scope'), ('ok', '0')]), ('pulse main() -> int { shadow x: int = "hi"; beam x; }', [('XP2065', 'mismatched types in initializer: expected `int`, found `str`'), ('ok', '0')]), ('pulse main() -> int { shadow x = 1; shadow x = 2; beam x; }', [('XP2020', 'variable `x` shadows a previous declaration in the same scope'), ('ok', '1')]), ('pulse main() -> int { shadow x = 1; beam x; }', [('ok', '1')]), ('pulse f(a: int) -> int { return a; } pulse main() -> int { beam f(1, 2); }', [('XP2004', 'this function takes 1 argument but 2 were supplied'), ('ok', '0')]), ('pulse main() -> int { return "no"; }', [('XP2065', 'mismatched types in return value: expected `int`, found `str`'), ('ok', '0')])]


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
                parts = line.split("\t")
                if parts[0] == "ok":
                    got.append(("ok", parts[1]))
                else:
                    got.append((parts[0], parts[3]))
            if got == expected:
                print(f"ok   sema corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL sema corpus {source[:40]!r}")
                print(f"  expected {expected}")
                print(f"  got      {got}")
        if failures:
            print(f"\nSEMA BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\nsema behaviour check: C++ analyser agrees with the "
            f"modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
