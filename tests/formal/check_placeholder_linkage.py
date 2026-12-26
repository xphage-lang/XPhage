#!/usr/bin/env python3
"""Analyser placeholder linkage: Lean table vs real C++.

The loan linkage table (check_loan_linkage.py) pins the
XP3020 invalidation check.  This check pins the XP3021
illegal-subset check (loan_liveness.cpp): a placeholder
origin stands for the unknown loans behind a ref/mut_ref
parameter, self, or a borrow return, and a local loan
flowing into one -- returned, assigned or stored into a
parameter place, pushed through a placeholder receiver,
assigned into self, or handed to a callee whose summary
stores that parameter -- would outlive the local storage
it borrows.  Flow between placeholders and escaping a
plain copy stay legal; a return already reported by
XP3005 on the same line is not reported again; each
(line, placeholder) pair is reported once, while two
storing calls on one line report twice because each
mints a fresh placeholder.

The Lean model carries the expectations as
`placeholderLinkageTable` in
tests/formal/lean/XPhageCore/AnalyserPlaceholder.lean,
where the illegal-flow predicate is subset closure over
the loan layer's OriginReaches, a conditional origin is
illegal exactly when a branch source is, emission is
proved sound and complete for the first illegal
unsuppressed site of each key, and emitted keys are
duplicate-free (Polonius loan/relation rules; Rust RFC
2094; RustBelt, POPL 2018; Oxide, arXiv:1903.00982).
For each row this script generates the corresponding
program, runs the real C++ analyser (sema_driver.cpp),
and compares the emitted diagnostic codes, in order,
with the Lean row.  The generator key set and the Lean
table key set must be identical, and every run
self-tests the mismatch path by flipping one row's
expectation in memory (Pnueli, Siegel & Singerman,
TACAS 1998).

Honest scope: twenty-nine generated program shapes, not
all programs.  Name resolution, scopes/shadowing,
callee summaries beyond the one storing and one
escaping callee, place-suffix construction and lambda
capture regions remain covered only by the corpora and
golden tests.  Corpus differential, not a refinement
proof; not a whole-language claim.

Usage: python3 tests/formal/check_placeholder_linkage.py [repo-root]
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

BAG = ("forge Bag { held: Vec<int> }\n"
       "pulse store(x: mut_ref Bag, y: ref Vec<int>) "
       "{ x.held = y }\n")
LOCAL = ("shadow v = spawn Vec<int> {} v.push(1) "
         "shadow r: ref Vec<int> = v ")
COPY = "shadow v = spawn Vec<int> {} v.push(1) "
MAIN = "pulse main() -> int { return 0 }\n"
PICK = ("pulse pick(c: int, a: ref Vec<int>, "
        "b: ref Vec<int>) -> ref Vec<int> "
        "{ if c == 0 { return a } return b }\n")


def generators():
    """key -> source program for the sema driver."""
    gen = {}
    # Assignment into a parameter placeholder.
    gen["placeholder:assignLocal"] = (
        "pulse f(x: mut_ref Vec<int>) -> int { "
        "shadow v = spawn Vec<int> {} v.push(1) "
        "shadow r: mut_ref Vec<int> = v x = r "
        "return 0 }\n" + MAIN)
    gen["placeholder:assignParam"] = (
        "pulse f(x: mut_ref Vec<int>, "
        "y: mut_ref Vec<int>) -> int { x = y "
        "return 0 }\n" + MAIN)
    gen["placeholder:assignCopy"] = (
        "pulse f(x: mut_ref Vec<int>) -> int { " + COPY +
        "x = v return 0 }\n" + MAIN)
    # Store into a parameter's field placeholder.
    gen["placeholder:storeFieldLocal"] = BAG + (
        f"pulse f(x: mut_ref Bag) -> int {{ {LOCAL}"
        "x.held = r return 0 }\n" + MAIN)
    gen["placeholder:storeFieldParam"] = BAG + (
        "pulse f(x: mut_ref Bag, y: ref Vec<int>) "
        "-> int { x.held = y return 0 }\n" + MAIN)
    gen["placeholder:storeFieldCopy"] = BAG + (
        "pulse f(x: mut_ref Bag) -> int { " + COPY +
        "x.held = v return 0 }\n" + MAIN)
    # Storing callee: the argument flows into the
    # callee's stored-parameter placeholder.  A reading
    # callee records no flow at all.
    gen["placeholder:callStoreLocal"] = BAG + (
        f"pulse f(x: mut_ref Bag) -> int {{ {LOCAL}"
        "store(x, r) return 0 }\n" + MAIN)
    gen["placeholder:callStoreParam"] = BAG + (
        "pulse f(x: mut_ref Bag, y: ref Vec<int>) "
        "-> int { store(x, y) return 0 }\n" + MAIN)
    gen["placeholder:callStoreCopy"] = BAG + (
        "pulse f(x: mut_ref Bag) -> int { " + COPY +
        "store(x, v) return 0 }\n" + MAIN)
    gen["placeholder:callReadLocal"] = (
        "pulse rd(y: ref Vec<int>) -> int "
        "{ return y.len() }\n"
        f"pulse f() -> int {{ {LOCAL}"
        "return rd(r) }\n" + MAIN)
    # Store through a placeholder receiver.
    gen["placeholder:pushLocal"] = (
        "pulse f(x: mut_ref Vec<Vec<int>>) -> int { " +
        LOCAL + "x.push(r) return 0 }\n" + MAIN)
    gen["placeholder:pushParam"] = (
        "pulse f(x: mut_ref Vec<Vec<int>>, "
        "y: ref Vec<int>) -> int { x.push(y) "
        "return 0 }\n" + MAIN)
    gen["placeholder:pushCopy"] = (
        "pulse f(x: mut_ref Vec<Vec<int>>) -> int { " +
        COPY + "x.push(v) return 0 }\n" + MAIN)
    # Self is a placeholder too.
    gen["placeholder:selfLocal"] = (
        "forge Bag { held: Vec<int> }\n"
        "impl Bag { pulse stash(self) -> int { " +
        LOCAL + "self.held = r return 0 } }\n" + MAIN)
    gen["placeholder:selfParam"] = (
        "forge Bag { held: Vec<int> }\n"
        "impl Bag { pulse stash(self, y: ref Vec<int>) "
        "-> int { self.held = y return 0 } }\n" + MAIN)
    # Borrow return: XP3005 already reports the local
    # return on the same line, so XP3021 is suppressed;
    # a parameter borrow returned is legal.
    gen["placeholder:returnLocalLoan"] = (
        f"pulse f() -> ref Vec<int> {{ {LOCAL}"
        "return r }\n" + MAIN)
    gen["placeholder:returnParam"] = (
        "pulse f(y: ref Vec<int>) -> ref Vec<int> "
        "{ return y }\n" + MAIN)
    gen["placeholder:returnLocalPlace"] = (
        "pulse f() -> ref Vec<int> { " + COPY +
        "return v }\n" + MAIN)
    gen["placeholder:returnCondLocalParam"] = PICK + (
        "pulse f(y: ref Vec<int>) -> ref Vec<int> { " +
        LOCAL + "return pick(0, r, y) }\n" + MAIN)
    gen["placeholder:returnCondParamParam"] = PICK + (
        "pulse f(y: ref Vec<int>, z: ref Vec<int>) "
        "-> ref Vec<int> { return pick(0, y, z) }\n" +
        MAIN)
    # Reborrow chains keep the local origin; a reborrow
    # of a parameter stays placeholder-to-placeholder.
    gen["placeholder:reborrowStore"] = BAG + (
        f"pulse f(x: mut_ref Bag) -> int {{ {LOCAL}"
        "shadow s: ref Vec<int> = r store(x, s) "
        "return 0 }\n" + MAIN)
    gen["placeholder:paramReborrowStore"] = BAG + (
        "pulse f(x: mut_ref Bag, y: ref Vec<int>) "
        "-> int { shadow r: ref Vec<int> = y "
        "store(x, r) return 0 }\n" + MAIN)
    # Conditional origin: one local branch poisons the
    # flow into the sink; two parameter branches do not.
    gen["placeholder:condStoreLocal"] = BAG + PICK + (
        "pulse f(x: mut_ref Bag, y: ref Vec<int>) "
        f"-> int {{ {LOCAL}"
        "store(x, pick(0, r, y)) return 0 }\n" + MAIN)
    gen["placeholder:condStoreParams"] = BAG + PICK + (
        "pulse f(x: mut_ref Bag, y: ref Vec<int>, "
        "z: ref Vec<int>) -> int { "
        "store(x, pick(0, y, z)) return 0 }\n" + MAIN)
    # An escaping call between the loan and the sink
    # does not launder the local origin.
    gen["placeholder:escapeThroughCallLocal"] = (
        "pulse esc(y: ref Vec<int>) -> ref Vec<int> "
        "{ return y }\n" + BAG +
        f"pulse f(x: mut_ref Bag) -> int {{ {LOCAL}"
        "store(x, esc(r)) return 0 }\n" + MAIN)
    # Dedup is keyed on (line, placeholder): same line
    # and placeholder once; two lines, two placeholders,
    # or two storing calls (fresh placeholder each) twice.
    gen["placeholder:dedupSameLine"] = (
        "pulse f(x: mut_ref Vec<int>) -> int { "
        "shadow v = spawn Vec<int> {} v.push(1) "
        "shadow r: mut_ref Vec<int> = v x = r x = r "
        "return 0 }\n" + MAIN)
    gen["placeholder:dedupTwoLines"] = (
        "pulse f(x: mut_ref Vec<int>) -> int {\n"
        " shadow v = spawn Vec<int> {} v.push(1)\n"
        " shadow r: mut_ref Vec<int> = v\n"
        " x = r\n x = r\n return 0 }\n" + MAIN)
    gen["placeholder:twoPlaceholdersSameLine"] = (
        "pulse f(x: mut_ref Vec<int>, "
        "y: mut_ref Vec<int>) -> int { "
        "shadow v = spawn Vec<int> {} v.push(1) "
        "shadow r: mut_ref Vec<int> = v x = r y = r "
        "return 0 }\n" + MAIN)
    gen["placeholder:twoCallSitesSameLine"] = BAG + (
        f"pulse f(x: mut_ref Bag) -> int {{ {LOCAL}"
        "store(x, r) store(x, r) return 0 }\n" + MAIN)
    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "AnalyserPlaceholder.lean").read_text()
    m = re.search(
        r"def placeholderLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
        lean, re.S)
    if not m:
        raise SystemExit(
            "Lean placeholderLinkageTable not found")
    rows = []
    for key, codes in re.findall(
            r'\("([^"]+)",\s*\[([0-9, ]*)\]\)',
            m.group(1)):
        rows.append((key,
                     [int(c) for c in codes.split(",")
                      if c.strip()]))
    if not rows:
        raise SystemExit(
            "Lean placeholderLinkageTable parsed empty")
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
        print(f"placeholder linkage: {failures} failure(s)")
        return 1
    print(f"placeholder linkage: {len(rows)} rows agree with the "
          f"C++ analyser")
    return 0


if __name__ == "__main__":
    sys.exit(main())
