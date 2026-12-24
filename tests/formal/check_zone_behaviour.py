#!/usr/bin/env python3
"""Behavioural refinement check: trust-zone XP3010-XP3014.

The ownership corpora pin the sema-emitted XP3xxx codes.
XP3010-XP3014 are emitted by the interface trust-zone
analysis (compiler/xphage_interface/src/zone.cpp), keyed by
each file's extension, so this check drives that analysis
directly through tests/formal/zone_driver.cpp: source on
stdin, file name as argv[1].  Corpus: XP3010 extern
declaration in Logic, XP3011 unsafe block plus raw pointer
in Logic (two rows, one shape), XP3012 ambient authority
(bypass) in Logic, XP3013 top-level execution in Logic and
in UI, XP3014 mut_ref return from Logic and mut_ref
parameter into UI, plus three clean shapes (extern in
Engine, mut_ref parameter into Logic as a declared lend,
flux in UI).  Each finding pins code, path, line, zone and
message -- exactly what ZoneIssue carries; it has no
column, severity or help, because severity is the caller's
mode (warning by default, error under --zone=strict).
Same corpus pinned in Lean as zoneCorpusPaths /
zoneCorpusSources / zoneCorpusExpected.

Honest scope: corpus differential over one file at a time;
multi-file zone crossing calls, stdlib-trusted paths,
generated .xui lowering and the --unsafe-report text are
not covered here.

Usage: python3 tests/formal/check_zone_behaviour.py [repo-root]
Exit: 0 when every corpus finding agrees, 1 on any mismatch.
"""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

CORPUS = [('corpus.xh', 'extern "C" pulse abs(x: i32) -> i32\n', [('XP3010', 'corpus.xh', 1, 'Logic (.xh)', 'extern (FFI) declaration `abs` in the Logic (.xh) zone: foreign code is an Engine-zone capability. Declare it in a .xp0 file and expose a safe pulse to this zone, so the unsafe surface stays in one auditable place')]), ('corpus.xh', 'pulse f() -> int {\n  unsafe { shadow p: *mut void = cast(0, *mut void) return cast(p, int) }\n}\n', [('XP3011', 'corpus.xh', 2, 'Logic (.xh)', '`unsafe` block in the Logic (.xh) zone: raw capability belongs in the Engine zone (.xp0). Move it behind a safe pulse signature (copy / own / ref / handle) and call that'), ('XP3011', 'corpus.xh', 2, 'Logic (.xh)', 'raw pointer in the Logic (.xh) zone: pointers are an Engine-zone (.xp0) capability. Cross the zone boundary with a copy, `own`, `ref`, or a generational handle instead')]), ('corpus.xh', 'pulse f() { bypass "true" }\n', [('XP3012', 'corpus.xh', 1, 'Logic (.xh)', '`bypass` (shell command) in the Logic (.xh) zone: ambient authority (shell, environment, filesystem, network) is an Engine-zone capability. Pass the value in as data from .xp0 instead, so this zone stays pure and testable')]), ('corpus.xh', 'beam "logic top-level"\n', [('XP3013', 'corpus.xh', 1, 'Logic (.xh)', 'execution statement at the top level of a .xh (Logic) file: Logic declares, Engine (.xp0) executes. Move it into a pulse body or into the .xp0 file')]), ('corpus.xh', 'pulse leak(v: mut_ref Vec<int>) -> mut_ref Vec<int> { return v }\n', [('XP3014', 'corpus.xh', 1, 'Logic (.xh)', 'pulse `leak` in the Logic (.xh) zone returns `mut_ref`: a mutable alias must not escape its zone. Return a copy, an `own` value, an immutable `ref`, or a generational handle instead')]), ('corpus.xui', 'pulse render(v: mut_ref Vec<int>) -> int { return v.len() }\n', [('XP3014', 'corpus.xui', 1, 'UI (.xui)', 'UI pulse `render` takes `mut_ref` parameter `v`: the UI zone must not hold a mutable alias of Logic/Engine data. Pass a copy, a `ref`, a handle, or mutate through `flux`/an event')]), ('corpus.xui', 'beam "ui top-level"\n', [('XP3013', 'corpus.xui', 1, 'UI (.xui)', 'execution code at the top level of a .xui (UI) file: the UI zone declares screens and flux state; execution belongs in Engine (.xp0) or an event handler')]), ('corpus.xp0', 'extern "C" pulse abs(x: i32) -> i32\npulse main() -> int { return cast(abs(-1), int) }\n', []), ('corpus.xh', 'pulse bump(v: mut_ref Vec<int>) { v.push(1) }\n', []), ('corpus.xui', 'flux title: str = "Home"\npulse title_len() -> int { return title.len() }\n', [])]

def main() -> int:
    cxx = os.environ.get("CXX", "c++")
    includes = [
        "include",
        "compiler/xphage_lexer/include",
        "compiler/xphage_parse/include",
        "compiler/xphage_ast/include",
        "compiler/xphage_interface/include",
    ]
    sources = [
        "tests/formal/zone_driver.cpp",
        "compiler/xphage_lexer/src/lexer.cpp",
        "compiler/xphage_parse/src/parser.cpp",
        "compiler/xphage_interface/src/zone.cpp",
    ]
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "zone_driver"
        build = subprocess.run(
            [cxx, "-std=c++17"]
            + [f"-I{ROOT / i}" for i in includes]
            + [str(ROOT / s) for s in sources]
            + ["-o", str(driver)],
            capture_output=True, text=True,
        )
        if build.returncode != 0:
            print("FAIL zone driver build")
            print(build.stderr[-2000:])
            return 1
        failures = 0
        for path, source, expected in CORPUS:
            run = subprocess.run(
                [str(driver), path], input=source,
                capture_output=True, text=True,
            )
            got = []
            got_count = None
            for line in run.stdout.splitlines():
                p = line.split("\t")
                if p[0] == "count":
                    got_count = int(p[1])
                    continue
                got.append((p[0], p[1], int(p[2]), p[3], p[4]))
            if got == [tuple(r) for r in expected] and got_count == len(expected):
                print(f"ok   zone corpus {path} {source[:32]!r}")
            else:
                failures += 1
                print(f"FAIL zone corpus {path} {source[:32]!r}")
                print(f"  expected {expected}")
                print(f"  got      {got} count={got_count}")
        if failures:
            print(f"\nZONE BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\nzone behaviour check: C++ trust-zone findings "
            f"agree with the modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
