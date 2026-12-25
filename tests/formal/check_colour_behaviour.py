#!/usr/bin/env python3
"""Behavioural refinement check: diagnostic colour rendering.

The secondary-span check pinned the exact formatted
rendering without colour and said colour rendering,
multi-line spans and secondary snippets remained
unrefined.  This check pins colour: five programs (error
with did-you-mean help, shadowing warning, duplicate pulse
with a secondary span, XP3020 loan invalidated across
lines with secondary span and help, XP3018 warning with
help) rendered through the driver's new render-color mode
(format_diagnostic with use_color=true), byte for byte
including every ANSI escape, plus the property that
stripping ANSI SGR sequences from the colour rendering
gives exactly the plain rendering.  Same corpus pinned in
Lean as colourCorpusSources / colourCorpusRendered.

Rendering note: the duplicate-pulse and XP3020 pins gained
a secondary snippet block (secondary line, `-` marker,
severity colour) when multi-line span support landed; the
strip-ANSI-equals-plain property is unchanged and still
checked on every shape.

Honest scope: corpus differential.  True multi-line spans
are pinned by check_multiline_behaviour.py.

Usage: python3 tests/formal/check_colour_behaviour.py [repo-root]
Exit: 0 when every colour rendering agrees, 1 on mismatch.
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

CORPUS = [('pulse main() -> int {\n  shadow counter = 1;\n  beam countr;\n  return 0\n}\n', '\x1b[1;31merror[XP2001]\x1b[0m\x1b[1m: cannot find value `countr` in this scope\x1b[0m\n  --> <corpus>:3:8\n  |\n3 |   beam countr;\n\x1b[1;31m  |        ^^^^^^\x1b[0m\n  |\n  = \x1b[1;32msuggestion\x1b[0m: replace with `counter`\n  = \x1b[1;32mhelp\x1b[0m: did you mean `counter`?\n---\n'), ('pulse main() -> int {\n  shadow x = 1;\n  shadow x = 2;\n  beam x;\n  return 0\n}\n', '\x1b[1;33mwarning[XP2020]\x1b[0m\x1b[1m: variable `x` shadows a previous declaration in the same scope\x1b[0m\n  --> <corpus>:3:0\n  |\n3 |   shadow x = 2;\n\x1b[1;33m  | ^\x1b[0m\n  |\n---\n'), ('pulse f() -> int { return 1 }\npulse f() -> int { return 2 }\npulse main() -> int { return f() }\n', '\x1b[1;31merror[XP2010]\x1b[0m\x1b[1m: the function `f` is defined multiple times\x1b[0m\n  --> <corpus>:2:1\n  |\n2 | pulse f() -> int { return 2 }\n\x1b[1;31m  | ^\x1b[0m\n  |\n  --> <corpus>:1:1 (previous definition of `f` here)\n  |\n1 | pulse f() -> int { return 1 }\n\x1b[1;31m  | -\x1b[0m\n  |\n---\n'), ('pulse main() -> int {\n  shadow v = spawn Vec<int> {}\n  v.push(1)\n  shadow r: ref Vec<int> = v\n  v.push(2)\n  return r.len()\n}\n', '\x1b[1;31merror[XP3020]\x1b[0m\x1b[1m: mutating `v` while loan `r` of `v` is still live: the loan would observe stale storage\x1b[0m\n  --> <corpus>:5:5\n  |\n5 |   v.push(2)\n\x1b[1;31m  |     ^\x1b[0m\n  |\n  --> <corpus>:4:0 (loan `r` issued here)\n  |\n4 |   shadow r: ref Vec<int> = v\n\x1b[1;31m  | -\x1b[0m\n  |\n  = \x1b[1;32mhelp\x1b[0m: use `r` before this mutation, re-borrow after it, or bind a plain copy before mutating\n---\n'), ('extern "C" pulse xp_demo_read(p: *mut u8, n: int) -> int\npulse main() -> int { return 0 }\n', '\x1b[1;33mwarning[XP3018]\x1b[0m\x1b[1m: extern pulse `xp_demo_read` crosses a pointer or callback with no FFI contract\x1b[0m\n  --> <corpus>:1:0\n  |\n1 | extern "C" pulse xp_demo_read(p: *mut u8, n: int) -> int\n\x1b[1;33m  | ^^^^^^^^^^^^\x1b[0m\n  |\n  = \x1b[1;32mhelp\x1b[0m: declare the boundary, e.g. `contract { nonnull(p) length(p, n) owner(caller) free(none) thread(safe) callback(scoped) }` after the signature\n---\n')]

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
        for source, want_colour in CORPUS:
            colour = subprocess.run(
                [str(driver), "render-color"], input=source,
                capture_output=True, text=True,
            ).stdout
            plain = subprocess.run(
                [str(driver), "render"], input=source,
                capture_output=True, text=True,
            ).stdout
            if colour == want_colour and ANSI.sub("", colour) == plain:
                print(f"ok   colour corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL colour corpus {source[:40]!r}")
                print(f"  expected {want_colour!r}")
                print(f"  got      {colour!r}")
                if ANSI.sub("", colour) != plain:
                    print(f"  stripped != plain {plain!r}")
        if failures:
            print(f"\nCOLOUR BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\ncolour behaviour check: C++ colour rendering "
            f"agrees with the modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
