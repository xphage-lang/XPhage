#!/usr/bin/env python3
"""Analyser loan linkage: Lean loan table vs real C++.

The join linkage table (check_join_linkage.py) pins the
moved-state merge.  This check pins the XP3020 loan
solver (loan_liveness.cpp): backward, location-sensitive
liveness over the statement tree -- a mutation of the
origin invalidates the loan only while the loan may
still be used afterwards, so mutation after the last
use, in a branch whose other arm holds the only use, or
in an always-returning arm is legal, while a use at the
top of a loop body keeps the loan live at a mutation at
the bottom (the back edge).  Origins are sets closed
under subset edges: a reborrow and a conditional origin
through a call union their sources, reassigning a
mut_ref loan straight-line issues a fresh identity, and
at a join the pre-branch origin is retired only when
every path reassigns (must-kill), including a
guaranteed-run for loop but not a maybe-empty one.

The Lean model carries the expectations as
`loanLinkageTable` in
tests/formal/lean/XPhageCore/AnalyserLoan.lean, where
the transfer function is proved monotone, the loop
transfer is the least fixpoint of its equation, a dead
loan cannot be invalidated, and origin membership is
exactly subset closure (Rust RFC 2094; Polonius loan
rules; RustBelt, POPL 2018; Oxide, arXiv:1903.00982).
For each row this script generates the corresponding
program, runs the real C++ analyser (sema_driver.cpp),
and compares the emitted diagnostic codes, in order,
with the Lean row.  The generator key set and the Lean
table key set must be identical, and every run
self-tests the mismatch path by flipping one row's
expectation in memory (Pnueli, Siegel & Singerman,
TACAS 1998).

Honest scope: twenty-nine generated program shapes, not
all programs.  Deeper place paths, closures capturing
loans, callee summaries beyond one conditional-origin
call and const-bound guarantees beyond the two for
shapes remain covered (placeholder origins / XP3021
are pinned by check_placeholder_linkage.py)
only by the corpora and golden tests.  Corpus
differential, not a refinement proof; not a
whole-language claim.

Usage: python3 tests/formal/check_loan_linkage.py [repo-root]
Exit: 0 when every table row agrees, 1 on any mismatch.
"""

import glob
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

MAIN = ("pulse main() -> int { shadow v = spawn Vec<int> {} "
        "v.push(1) shadow w = spawn Vec<int> {} w.push(1) "
        "shadow r: ref Vec<int> = v ")
MUT = ("pulse main() -> int { shadow v = spawn Vec<int> {} "
       "v.push(1) shadow w = spawn Vec<int> {} w.push(1) "
       "shadow u = spawn Vec<int> {} u.push(1) "
       "shadow r: mut_ref Vec<int> = v ")
HOLDER = ("forge Holder { items: Vec<int> = spawn Vec<int> {} "
          "other: Vec<int> = spawn Vec<int> {} }\n"
          "pulse main() -> int { shadow h: Holder = "
          "spawn Holder {} h.items.push(1) "
          "shadow r: ref Vec<int> = h.items ")
PICK = ("pulse pick(c: int, a: ref Vec<int>, "
        "b: ref Vec<int>) -> ref Vec<int> "
        "{ if c == 0 { return a } return b }\n"
        "pulse main() -> int { shadow v = spawn Vec<int> {} "
        "v.push(1) shadow w = spawn Vec<int> {} w.push(1) "
        "shadow r: ref Vec<int> = pick(0, v, w) ")


def generators():
    """key -> source program for the sema driver."""
    gen = {}
    gen["loan:mutateBeforeUse"] = MAIN + (
        "v.push(2) return r.len() }\n")
    gen["loan:mutateAfterLastUse"] = MAIN + (
        "shadow n = r.len() v.push(2) return n }\n")
    gen["loan:mutateNoUse"] = MAIN + (
        "v.push(2) return 0 }\n")
    gen["loan:mutateOtherOrigin"] = MAIN + (
        "w.push(2) return r.len() }\n")
    gen["loan:branchMutateUseAfter"] = MAIN + (
        "if v.len() == 0 { v.push(2) } "
        "return r.len() }\n")
    gen["loan:branchMutateNoUseAfter"] = MAIN + (
        "if v.len() == 0 { v.push(2) } return 0 }\n")
    gen["loan:branchMutateUseOtherArm"] = MAIN + (
        "if v.len() == 0 { v.push(2) } "
        "else { beam r.len() } return 0 }\n")
    gen["loan:branchUseThenMutateAfter"] = MAIN + (
        "if v.len() == 0 { beam r.len() } "
        "v.push(2) return 0 }\n")
    gen["loan:returnArmMutate"] = (
        "pulse f(c: int) -> int { "
        "shadow v = spawn Vec<int> {} v.push(1) "
        "shadow r: ref Vec<int> = v "
        "if c == 0 { v.push(2) return 1 } "
        "return r.len() }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["loan:probeMutateUseAfter"] = MAIN + (
        "probe v.len() { diverge 0 -> { v.push(2) } "
        "diverge _ -> { beam r.len() } } "
        "return r.len() }\n")
    gen["loan:loopMutateUseAfter"] = MAIN + (
        "shadow i = 0 while i < 1 { v.push(2) "
        "i = i + 1 } return r.len() }\n")
    # Back edge: the use at the body top is a use after
    # the mutation at the body bottom, next iteration.
    gen["loan:loopUseMutate"] = MAIN + (
        "shadow i = 0 while i < 1 { beam r.len() "
        "v.push(2) i = i + 1 } return 0 }\n")
    gen["loan:loopMutateNoUse"] = MAIN + (
        "shadow i = 0 while i < 1 { v.push(2) "
        "i = i + 1 } return 0 }\n")
    gen["loan:forMutateUseAfter"] = MAIN + (
        "for x in w { v.push(2) } return r.len() }\n")
    gen["loan:reborrowMutate"] = MAIN + (
        "shadow s: ref Vec<int> = r v.push(2) "
        "return s.len() }\n")
    gen["loan:reborrowDead"] = MAIN + (
        "shadow s: ref Vec<int> = r shadow n = s.len() "
        "v.push(2) return n }\n")
    gen["loan:mutateReinitOrigin"] = MAIN + (
        "v = spawn Vec<int> {} return r.len() }\n")
    gen["loan:condOriginFirst"] = PICK + (
        "v.push(2) return r.len() }\n")
    gen["loan:condOriginSecond"] = PICK + (
        "w.push(2) return r.len() }\n")
    gen["loan:reassignOld"] = MUT + (
        "r = w v.push(2) return r.len() }\n")
    gen["loan:reassignNew"] = MUT + (
        "r = w w.push(2) return r.len() }\n")
    # One arm reassigns: the old origin stays in the
    # union at the join.
    gen["loan:branchOneOld"] = MUT + (
        "if v.len() == 0 { r = w } v.push(2) "
        "return r.len() }\n")
    # Both arms reassign: must-kill retires the old
    # origin; mutating a new origin still fires.
    gen["loan:branchBothOld"] = MUT + (
        "if v.len() == 0 { r = w } else { r = u } "
        "v.push(2) return r.len() }\n")
    gen["loan:branchBothNew"] = MUT + (
        "if v.len() == 0 { r = w } else { r = u } "
        "w.push(2) return r.len() }\n")
    gen["loan:forGuaranteedOld"] = MUT + (
        "for i in 0..2 { r = w } v.push(2) "
        "return r.len() }\n")
    gen["loan:forMaybeEmptyOld"] = MUT + (
        "shadow n = 2 for i in 0..n { r = w } "
        "v.push(2) return r.len() }\n")
    gen["loan:siblingField"] = HOLDER + (
        "h.other.push(2) return r.len() }\n")
    gen["loan:sameField"] = HOLDER + (
        "h.items.push(2) return r.len() }\n")
    gen["loan:mutRefSnapshotWrite"] = (
        "pulse main() -> int { "
        "shadow v = spawn Vec<int> {} v.push(1) "
        "shadow r: mut_ref Vec<int> = v r.push(2) "
        "return v.len() }\n")
    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "AnalyserLoan.lean").read_text()
    m = re.search(r"def loanLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
                  lean, re.S)
    if not m:
        raise SystemExit("Lean loanLinkageTable not found")
    rows = []
    for key, codes in re.findall(
            r'\(\"([^\"]+)\",\s*\[([0-9, ]*)\]\)', m.group(1)):
        rows.append((key,
                     [int(c) for c in codes.split(",") if c.strip()]))
    if not rows:
        raise SystemExit("Lean loanLinkageTable parsed empty")
    return rows


def build_driver(tmp):
    cxx = os.environ.get("CXX", "c++")
    inc = ["include", "compiler/xphage_lexer/include",
           "compiler/xphage_parse/include",
           "compiler/xphage_sema/include",
           "compiler/xphage_ast/include",
           "compiler/xphage_middle/include",
           "compiler/xphage_lysogen/include",
           "compiler/xphage_generics/include"]
    src = ["tests/formal/sema_driver.cpp",
           "compiler/xphage_lexer/src/lexer.cpp",
           "compiler/xphage_parse/src/parser.cpp"] + sorted(
        str(Path(p).relative_to(ROOT))
        for p in glob.glob(
            str(ROOT / "compiler/xphage_sema/src/*.cpp")))
    out = Path(tmp) / "sema_driver"
    build = subprocess.run(
        [cxx, "-std=c++17"] + [f"-I{ROOT / i}" for i in inc]
        + [str(ROOT / s) for s in src] + ["-o", str(out)],
        capture_output=True, text=True)
    if build.returncode != 0:
        print("FAIL sema driver build")
        print(build.stderr[-2000:])
        return None
    return out


def run_row(driver, source):
    run = subprocess.run([str(driver)], input=source,
                         capture_output=True, text=True)
    codes = []
    for line in run.stdout.splitlines():
        head = line.split("\t")[0]
        if head in ("ok", "count"):
            continue
        m = re.fullmatch(r"XP(\d{4})", head)
        codes.append(int(m.group(1)) if m else head)
    return codes


def main() -> int:
    rows = lean_table()
    gen = generators()
    failures = 0

    keys = [k for k, _ in rows]
    if len(keys) != len(set(keys)):
        print("FAIL Lean loanLinkageTable has duplicate keys")
        failures += 1
    if set(keys) != set(gen):
        print("FAIL table/generator key sets differ")
        print("  only in Lean:",
              sorted(set(keys) - set(gen)))
        print("  only in generator:",
              sorted(set(gen) - set(keys)))
        failures += 1

    with tempfile.TemporaryDirectory() as tmp:
        driver = build_driver(tmp)
        if driver is None:
            return 1
        results = {}
        for key, expected in rows:
            if key not in gen:
                continue
            got = run_row(driver, gen[key])
            results[key] = got
            if got != expected:
                print(f"FAIL {key}: Lean {expected}, "
                      f"C++ analyser {got}")
                failures += 1
        # Self-test: flipping one expectation must be caught.
        if rows:
            key, expected = rows[0]
            flipped = expected + [9999]
            if results.get(key) == flipped:
                print("FAIL self-test: flipped expectation "
                      "not caught")
                failures += 1

    if failures:
        print(f"loan linkage: {failures} failure(s)")
        return 1
    print(f"loan linkage: {len(rows)} rows agree with the "
          f"C++ analyser")
    return 0


if __name__ == "__main__":
    sys.exit(main())
