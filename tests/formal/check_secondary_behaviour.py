#!/usr/bin/env python3
"""Behavioural refinement check: secondary spans + rendering.

The diagnostic check pins primary span, severity, underline and
help.  This check pins the rest of emission: secondary span and
label (duplicate pulse/forge/enum, "previous definition here"),
suggested-replacement presence (none in this corpus; the field
has no emission site in the compiler today, and the pin records
that), and the exact formatted rendering from format_diagnostic
without colour.  Same driver (sema_driver.cpp, now printing the
secondary/replacement fields and a render mode), same corpus
pinned in Lean as secondaryCorpusSources /
secondaryCorpusExpected / secondaryCorpusRendered /
secondaryCorpusOk.

Rendering note: the pinned renderings gained a secondary
snippet block (the secondary line with a `-` marker) when
multi-line span support landed; the emission rows are
unchanged.  Colour and multi-line rendering are pinned by
check_colour_behaviour.py / check_multiline_behaviour.py.

Honest scope: corpus differential.

Usage: python3 tests/formal/check_secondary_behaviour.py [repo-root]
Exit: 0 when every corpus emission and rendering agrees, 1 on
any mismatch.
"""

import glob
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

CORPUS = [('pulse f() -> int { return 1 }\npulse f() -> int { return 2 }\npulse main() -> int { return f() }\n', [('XP2010', 2, 1, 'error', 1, 0, 1, 1, 1, 'previous definition of `f` here', 0, '', 'the function `f` is defined multiple times')], 0, 'error[XP2010]: the function `f` is defined multiple times\n  --> <corpus>:2:1\n  |\n2 | pulse f() -> int { return 2 }\n  | ^\n  |\n  --> <corpus>:1:1 (previous definition of `f` here)\n  |\n1 | pulse f() -> int { return 1 }\n  | -\n  |\n---\n'), ('forge Point { x: int }\nforge Point { y: int }\npulse main() -> int { return 0 }\n', [('XP2011', 2, 1, 'error', 5, 0, 1, 1, 1, 'previous definition of `Point` here', 0, '', 'the type `Point` is defined multiple times')], 0, 'error[XP2011]: the type `Point` is defined multiple times\n  --> <corpus>:2:1\n  |\n2 | forge Point { y: int }\n  | ^^^^^\n  |\n  --> <corpus>:1:1 (previous definition of `Point` here)\n  |\n1 | forge Point { x: int }\n  | -\n  |\n---\n'), ('enum Color { Red Green }\nenum Color { Blue }\npulse main() -> int { return 0 }\n', [('XP2011', 2, 1, 'error', 5, 0, 1, 1, 1, 'previous definition of `Color` here', 0, '', 'the type `Color` is defined multiple times')], 0, 'error[XP2011]: the type `Color` is defined multiple times\n  --> <corpus>:2:1\n  |\n2 | enum Color { Blue }\n  | ^^^^^\n  |\n  --> <corpus>:1:1 (previous definition of `Color` here)\n  |\n1 | enum Color { Red Green }\n  | -\n  |\n---\n'), ('pulse main() -> int {\n  shadow counter = 1;\n  beam countr;\n  return 0\n}\n', [('XP2001', 3, 8, 'error', 6, 1, 0, 0, 0, '', 1, 'counter', 'cannot find value `countr` in this scope')], 0, 'error[XP2001]: cannot find value `countr` in this scope\n  --> <corpus>:3:8\n  |\n3 |   beam countr;\n  |        ^^^^^^\n  |\n  = suggestion: replace with `counter`\n  = help: did you mean `counter`?\n---\n'), ('pulse main() -> int {\n  shadow x = 1;\n  shadow x = 2;\n  beam x;\n  return 0\n}\n', [('XP2020', 3, 0, 'warning', 1, 0, 0, 0, 0, '', 0, '', 'variable `x` shadows a previous declaration in the same scope')], 1, 'warning[XP2020]: variable `x` shadows a previous declaration in the same scope\n  --> <corpus>:3:0\n  |\n3 |   shadow x = 2;\n  | ^\n  |\n---\n')]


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
        for source, expected, want_ok, want_rendered in CORPUS:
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
                            int(p[5]), int(p[6]), int(p[7]),
                            int(p[8]), int(p[9]), p[10],
                            int(p[11]), p[12], p[3]))
            render = subprocess.run(
                [str(driver), "render"], input=source,
                capture_output=True, text=True,
            )
            if (got == [tuple(r) for r in expected]
                    and got_ok == want_ok
                    and render.stdout == want_rendered):
                print(f"ok   secondary corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL secondary corpus {source[:40]!r}")
                print(f"  expected {expected} ok={want_ok}")
                print(f"  got      {got} ok={got_ok}")
                if render.stdout != want_rendered:
                    print(f"  expected rendered {want_rendered!r}")
                    print(f"  got rendered      {render.stdout!r}")
        if failures:
            print(f"\nSECONDARY BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\nsecondary behaviour check: C++ secondary spans and "
            f"rendering agree with the modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
