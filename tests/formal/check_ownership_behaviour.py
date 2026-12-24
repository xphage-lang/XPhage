#!/usr/bin/env python3
"""Behavioural refinement check: ownership XP3xxx vs model.

The analyser and diagnostic checks pin XP2xxx emission.  This
check pins the ownership block: XP3001-XP3008, one program shape
each, with code, span (line, col), severity, underline length,
help attachment and message, plus two clean programs (shared
borrow reused, single move) that must analyse ok.  Same driver
(sema_driver.cpp), same corpus pinned in Lean as
ownershipCorpusSources / ownershipCorpusExpected /
ownershipCorpusOk.

Honest scope: corpus differential; capsule, trust-zone,
Echo/task and FFI codes (XP3009-XP3021), partial moves and
reborrow chains are not covered here.

Usage: python3 tests/formal/check_ownership_behaviour.py [repo-root]
Exit: 0 when every corpus emission agrees, 1 on any mismatch.
"""

import glob
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

CORPUS = [('pulse consume(xs: own Vec<int>) -> int { return xs.len() }\npulse main() -> int {\n  shadow scores: Vec<int> = spawn Vec<int> {}\n  beam consume(scores)\n  beam scores.len()\n  return 0\n}\n', [('XP3001', 5, 8, 'error', 6, 1, 'use of moved value `scores`')], 0), ('pulse f(a: mut_ref Vec<int>, b: mut_ref Vec<int>) -> int { return a.len() }\npulse main() -> int {\n  shadow xs: Vec<int> = spawn Vec<int> {}\n  beam f(xs, xs)\n  return 0\n}\n', [('XP3002', 4, 14, 'error', 2, 1, 'cannot borrow `xs` as `mut_ref` because `xs` is already borrowed as `mut_ref` in this call')], 0), ('pulse f(xs: ref Vec<int>) -> int {\n  xs.push(1)\n  return xs.len()\n}\npulse main() -> int { return 0 }\n', [('XP3003', 2, 6, 'error', 4, 1, 'cannot call mutating method `push` through `xs`, as it is a read-only `ref`')], 0), ('pulse consume(xs: own Vec<int>) -> int { return xs.len() }\npulse main() -> int {\n  shadow scores: Vec<int> = spawn Vec<int> {}\n  shadow i = 0\n  while i < 2 { beam consume(scores); i = i + 1 }\n  return 0\n}\n', [('XP3004', 5, 30, 'error', 6, 1, 'move of `scores` inside a loop: it is declared outside the loop, so the next iteration would use a moved value')], 0), ('pulse bad() -> ref Vec<int> {\n  shadow xs: Vec<int> = spawn Vec<int> {}\n  return xs\n}\npulse main() -> int { return 0 }\n', [('XP3005', 3, 10, 'error', 2, 1, 'cannot return a `ref` to `xs`: it is destroyed when this pulse returns, so the borrow would dangle')], 0), ('pulse take(v: own Vec<int>) -> int { return v.len() }\npulse fwd(v: ref Vec<int>) -> int {\n  return take(v)\n}\npulse main() -> int { return 0 }\n', [('XP3006', 3, 15, 'error', 1, 1, 'cannot move borrowed value `v` into an `own` parameter: this pulse only borrows it, so it cannot give ownership away')], 0), ('forge Holder { items: ref Vec<int> }\npulse main() -> int { return 0 }\n', [('XP3007', 1, 0, 'error', 12, 1, 'field type `ref Vec<int>` stores a borrow: `ref`/`mut_ref` cannot be stored')], 0), ('pulse main() -> int {\n  shadow xs: Vec<int> = spawn Vec<int> {}\n  xs.push(1)\n  for x in xs { xs.push(9) }\n  return 0\n}\n', [('XP3008', 4, 20, 'error', 2, 1, 'cannot mutate `xs` while iterating `xs`: changing a container during iteration invalidates the iteration')], 0), ('pulse f(xs: ref Vec<int>) -> int { return xs.len() }\npulse main() -> int {\n  shadow xs: Vec<int> = spawn Vec<int> {}\n  beam f(xs)\n  beam xs.len()\n  return 0\n}\n', [], 1), ('pulse consume(xs: own Vec<int>) -> int { return xs.len() }\npulse main() -> int {\n  shadow scores: Vec<int> = spawn Vec<int> {}\n  beam consume(scores)\n  return 0\n}\n', [], 1)]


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
        for source, expected, want_ok in CORPUS:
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
                            int(p[5]), int(p[6]), p[3]))
            if got == expected and got_ok == want_ok:
                print(f"ok   ownership corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL ownership corpus {source[:40]!r}")
                print(f"  expected {expected} ok={want_ok}")
                print(f"  got      {got} ok={got_ok}")
        if failures:
            print(f"\nOWNERSHIP BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\nownership behaviour check: C++ ownership diagnostics "
            f"agree with the modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
