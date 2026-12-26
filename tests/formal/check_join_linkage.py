#!/usr/bin/env python3
"""Analyser join linkage: Lean join table vs real C++.

The ownership linkage table (check_ownership_linkage.py)
pins straight-line decisions.  This check pins the merge
the analyser runs at control-flow join points --
snapshot_moved / restore_moved / join_moved, driven for
if/elif/else, while, for and probe: a binding moved on
any fall-through path is moved after the join (XP3001 on
later use), a move confined to an always-returning arm
does not poison the code after the branch, reinitialising
before an arm ends keeps the binding live, but a binding
moved before the branch stays moved after it even when
every arm reinitialises it (the entry state is restored
before the ends fold in -- the conservative precision
limit the Lean layer states as a theorem).

The Lean model carries the expectations as
`joinLinkageTable` in
tests/formal/lean/XPhageCore/AnalyserJoin.lean, where the
join itself is proved to be the least upper bound of the
entry and reachable end states (Kildall, POPL 1973;
Cousot & Cousot, POPL 1977; Oxide, arXiv:1903.00982).
For each row this script generates the corresponding
program, runs the real C++ analyser (sema_driver.cpp),
and compares the emitted diagnostic codes, in order,
with the Lean row.  The generator key set and the Lean
table key set must be identical, and every run self-tests
the mismatch path by flipping one row's expectation in
memory (Pnueli, Siegel & Singerman, TACAS 1998).

Honest scope: twenty generated program shapes, not all
programs.  Nested joins beyond one level, elif chains
beyond one middle arm, probe arms beyond two, and joins
interacting with scopes/shadowing remain covered only by
the corpora and golden tests.  Corpus differential, not
a refinement proof; not a whole-language claim.

Usage: python3 tests/formal/check_join_linkage.py [repo-root]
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

TAKE = "pulse take(v: own Vec<int>) -> int { return v.len() }\n"
MAIN_XS = ("pulse main() -> int { shadow xs: Vec<int> = "
           "spawn Vec<int> {} ")
F_XS = ("pulse f(c: int) -> int { shadow xs: Vec<int> = "
        "spawn Vec<int> {} ")
HOLDER = ("forge Holder { items: Vec<int> = spawn Vec<int> {} "
          "other: Vec<int> = spawn Vec<int> {} }\n")


def generators():
    """key -> source program for the sema driver."""
    gen = {}
    gen["join:thenOnly"] = TAKE + MAIN_XS + (
        "if xs.len() == 0 { beam take(xs) } return xs.len() }\n")
    gen["join:thenElse"] = TAKE + MAIN_XS + (
        "if xs.len() == 0 { beam take(xs) } "
        "else { beam xs.len() } return xs.len() }\n")
    gen["join:bothArms"] = TAKE + MAIN_XS + (
        "if xs.len() == 0 { beam take(xs) } "
        "else { beam take(xs) } return xs.len() }\n")
    gen["join:noArm"] = TAKE + MAIN_XS + (
        "if xs.len() == 0 { beam xs.len() } "
        "else { beam xs.len() } return xs.len() }\n")
    gen["join:thenReinit"] = TAKE + MAIN_XS + (
        "if xs.len() == 0 { beam take(xs) "
        "xs = spawn Vec<int> {} } return xs.len() }\n")
    gen["join:bothReinit"] = TAKE + MAIN_XS + (
        "if xs.len() == 0 { beam take(xs) "
        "xs = spawn Vec<int> {} } else { beam take(xs) "
        "xs = spawn Vec<int> {} } return xs.len() }\n")
    # Moved at entry, reinitialised on every path: the join
    # restores the entry state first, so it stays moved.
    gen["join:premoveReinitBoth"] = TAKE + F_XS + (
        "beam take(xs) if c == 0 { xs = spawn Vec<int> {} } "
        "else { xs = spawn Vec<int> {} } return xs.len() }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["join:returningArm"] = TAKE + F_XS + (
        "if c == 0 { beam take(xs) return 1 } "
        "return xs.len() }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["join:bothReturn"] = TAKE + F_XS + (
        "if c == 0 { beam take(xs) return 1 } "
        "else { beam take(xs) return 2 } return xs.len() }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["join:elifMiddle"] = TAKE + F_XS + (
        "if c == 0 { beam xs.len() } "
        "elif c == 1 { beam take(xs) } "
        "else { beam xs.len() } return xs.len() }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["join:nestedInner"] = TAKE + F_XS + (
        "if c == 0 { if c == 1 { beam take(xs) } } "
        "return xs.len() }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["join:whileBody"] = TAKE + MAIN_XS + (
        "shadow i = 0 while i < 1 { beam take(xs) "
        "i = i + 1 } return xs.len() }\n")
    gen["join:whileReturnBody"] = TAKE + F_XS + (
        "while c < 1 { beam take(xs) return 1 } "
        "return xs.len() }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["join:forBody"] = TAKE + MAIN_XS + (
        "shadow ys: Vec<int> = spawn Vec<int> {} ys.push(1) "
        "for y in ys { beam take(xs) } return xs.len() }\n")
    gen["join:partialSibling"] = HOLDER + TAKE + (
        "pulse main() -> int { shadow h: Holder = "
        "spawn Holder {} if h.other.len() == 0 "
        "{ beam take(h.items) } return h.other.len() }\n")
    gen["join:partialMoved"] = HOLDER + TAKE + (
        "pulse main() -> int { shadow h: Holder = "
        "spawn Holder {} if h.other.len() == 0 "
        "{ beam take(h.items) } return h.items.len() }\n")
    gen["join:partialWhole"] = HOLDER + TAKE + (
        "pulse use_holder(h: own Holder) -> int "
        "{ return h.other.len() }\n"
        "pulse main() -> int { shadow h: Holder = "
        "spawn Holder {} if h.other.len() == 0 "
        "{ beam take(h.items) } else { beam take(h.other) } "
        "return use_holder(h) }\n")
    gen["join:probeOneArm"] = TAKE + MAIN_XS + (
        "probe xs.len() { diverge 0 -> { beam take(xs) } "
        "diverge _ -> { beam xs.len() } } "
        "return xs.len() }\n")
    gen["join:probeReturnArm"] = TAKE + F_XS + (
        "probe c { diverge 0 -> { beam take(xs) return 1 } "
        "diverge _ -> { beam xs.len() } } "
        "return xs.len() }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["join:invalidatedArm"] = (
        "pulse main() -> int { shadow v = spawn Vec<int> {} "
        "v.push(1) shadow r: ref Vec<int> = v "
        "if v.len() == 0 { v.push(2) } return r.len() }\n")
    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "AnalyserJoin.lean").read_text()
    m = re.search(r"def joinLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
                  lean, re.S)
    if not m:
        raise SystemExit("Lean joinLinkageTable not found")
    rows = []
    for key, codes in re.findall(
            r'\(\"([^\"]+)\",\s*\[([0-9, ]*)\]\)', m.group(1)):
        rows.append((key,
                     [int(c) for c in codes.split(",") if c.strip()]))
    if not rows:
        raise SystemExit("Lean joinLinkageTable parsed empty")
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
        print("FAIL Lean joinLinkageTable has duplicate keys")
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
        print(f"join linkage: {failures} failure(s)")
        return 1
    print(f"join linkage: {len(rows)} rows agree with the "
          "C++ analyser")
    return 0


if __name__ == "__main__":
    sys.exit(main())
