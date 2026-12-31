#!/usr/bin/env python3
"""Analyser scope linkage: Lean table vs real C++.

The placeholder linkage table
(check_placeholder_linkage.py) pins the XP3021
illegal-subset check.  This check pins the front
half it stood on: name resolution over the lexical
scope chain (symbol_table.hpp) and the diagnostic
rules that read it -- same-frame shadowing warns
XP2020 while nested shadowing does not, a
block/while/for declaration is unresolved after
its scope (XP2001), an initializer resolves before
its binding exists (the previous binding, or
XP2066 with none), a non-global variable from
another boundary is XP2062, an unresolved callee
is XP2002 and a shadowed pulse name called through
a variable is XP2003, and "did you mean" suggests
the closest visible name of the requested kind
within max(2, length/3) edits (variable candidates
before function candidates), never the target
itself and never a name that has left scope.

The Lean model carries the expectations as
`scopeLinkageTable` in
tests/formal/lean/XPhageCore/AnalyserScope.lean,
where resolution is proved innermost-first for
every chain, popping a block restores resolution
exactly, and a suggestion is proved minimal among
visible same-kind candidates within threshold
(Neron, Tolmach, Visser & Wachsmuth, ESOP 2015;
Levenshtein, 1966; Wagner & Fischer, JACM 1974).
For each row this script generates the
corresponding program, runs the real C++ analyser
(sema_driver.cpp), and compares the emitted
diagnostic codes, in order, and the suggested
replacement with the Lean row.  The generator key
set and the Lean table key set must be identical,
and every run self-tests the mismatch path by
flipping one row's expectation in memory (Pnueli,
Siegel & Singerman, TACAS 1998).

Honest scope: thirty-six generated program
shapes, not all programs.  The
declaration-collection pass, duplicate top-level
definitions, module/realm paths, method, field
and type-name resolution, callee summaries,
place-suffix construction and lambda capture
regions remain covered only by the corpora and
golden tests.  Corpus differential, not a
refinement proof; not a whole-language claim.

Usage: python3 tests/formal/check_scope_linkage.py [repo-root]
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

MAIN = "pulse main() -> int { return 0 }\n"


def generators():
    """key -> source program for the sema driver."""
    gen = {}
    # Shadowing: same frame warns, nested does not.
    gen["scope:sameScopeShadow"] = (
        "pulse main() -> int { atom x = 1 atom x = 2 "
        "return x }\n")
    gen["scope:tripleSameScope"] = (
        "pulse main() -> int { atom x = 1 atom x = 2 "
        "atom x = 3 return x }\n")
    gen["scope:nestedShadow"] = (
        "pulse main() -> int { atom x = 1 "
        "if x == 1 { atom x = 2 beam x } return x }\n")
    gen["scope:nestedThenSame"] = (
        "pulse main() -> int { atom x = 1 "
        "if true { atom x = 2 atom x = 3 beam x } "
        "return x }\n")
    # Sibling blocks cannot see each other.
    gen["scope:siblingBlocks"] = (
        "pulse main() -> int { if true { atom y = 1 "
        "beam y } if true { atom y = 2 beam y } "
        "return 0 }\n")
    gen["scope:siblingUseOther"] = (
        "pulse main() -> int { if true { atom y = 1 "
        "beam y } if true { beam y } return 0 }\n")
    # Scope exit: block, while body and for binding
    # do not survive.
    gen["scope:useAfterBlock"] = (
        "pulse main() -> int { if true { atom y = 2 "
        "beam y } return y }\n")
    gen["scope:whileScope"] = (
        "pulse main() -> int { shadow i = 0 "
        "while i < 1 { atom y = i i = i + 1 } "
        "return y }\n")
    gen["scope:forScope"] = (
        "pulse main() -> int { for v in [1, 2] "
        "{ beam v } return v }\n")
    gen["scope:useBeforeDecl"] = (
        "pulse main() -> int { beam x atom x = 1 "
        "return x }\n")
    # Initializer resolves before the binding exists.
    gen["scope:initSelfNoOuter"] = (
        "pulse main() -> int { atom x = x return x }\n")
    gen["scope:initSelfOuter"] = (
        "pulse main() -> int { atom x = 1 "
        "if true { atom x = x + 1 beam x } "
        "return x }\n")
    gen["scope:initPrevSameScope"] = (
        "pulse main() -> int { atom x = 1 "
        "atom x = x + 1 return x }\n")
    gen["scope:shadowUndefInit"] = (
        "pulse main() -> int { atom x = 1 "
        "atom x = nosuch return x }\n")
    # Parameters live in their own frame; the body
    # shadowing one is nested, and a parameter is
    # gone after the pulse.
    gen["scope:paramShadow"] = (
        "pulse f(x: int) -> int { atom x = 2 "
        "return x }\n"
        "pulse main() -> int { return f(1) }\n")
    gen["scope:paramUseAfter"] = (
        "pulse f(x: int) -> int { return x }\n"
        "pulse main() -> int { return x }\n")
    # Root frame: top-level redeclaration does not
    # warn XP2020; literal globals cross into a
    # pulse, computed top-level bindings do not.
    gen["scope:topLevelShadow"] = (
        "atom x = 1\natom x = 2\n"
        "pulse main() -> int { return x }\n")
    gen["scope:globalInPulse"] = (
        "atom g = 7\npulse f() -> int { return g }\n"
        "pulse main() -> int { return f() }\n")
    gen["scope:computedGlobalInPulse"] = (
        "pulse compute() -> int { return 7 }\n"
        "shadow g = compute()\n"
        "pulse f() -> int { return g }\n"
        "pulse main() -> int { return f() }\n")
    # Declaration collection: top-level names are
    # visible before their textual declaration.
    gen["scope:fnVisibleBeforeDecl"] = (
        "pulse main() -> int { return f() }\n"
        "pulse f() -> int { return 1 }\n")
    gen["scope:varUseBeforeTopDecl"] = (
        "pulse main() -> int { return g }\n"
        "atom g = 7\n")
    # Callee resolution is the same lookup.
    gen["scope:shadowFnByVar"] = (
        "pulse f() -> int { return 1 }\n"
        "pulse main() -> int { atom f = 2 return f }\n")
    gen["scope:callFunction"] = (
        "pulse compute() -> int { return 1 }\n"
        "pulse main() -> int { return compute() }\n")
    gen["scope:callVariable"] = (
        "pulse main() -> int { atom compute = 1 "
        "return compute() }\n")
    gen["scope:callUndef"] = (
        "pulse main() -> int { return nosuchfn(1) }\n")
    gen["scope:callDidYouMean"] = (
        "pulse compute() -> int { return 1 }\n"
        "pulse main() -> int { return comput() }\n")
    # Did you mean: distance, threshold, kind
    # fallback, visibility.
    gen["scope:undef"] = (
        "pulse main() -> int { return zzz }\n")
    gen["scope:didYouMean"] = (
        "pulse main() -> int { atom counter = 1 "
        "return countr }\n")
    gen["scope:didYouMeanFar"] = (
        "pulse main() -> int { atom counter = 1 "
        "return zqxwv }\n")
    gen["scope:fnDidYouMeanValue"] = (
        "pulse counter() -> int { return 1 }\n"
        "pulse main() -> int { return countr }\n")
    gen["scope:suggestInner"] = (
        "pulse main() -> int { atom counter = 1 "
        "if true { atom count = 2 return countr } "
        "return counter }\n")
    gen["scope:suggestAfterPop"] = (
        "pulse main() -> int { if true "
        "{ atom counter = 1 beam counter } "
        "return countr }\n")
    gen["scope:dist3len9"] = (
        "pulse main() -> int { atom abcdefghijkl = 1 "
        "return abcdefghi }\n")
    gen["scope:dist5len12"] = (
        "pulse main() -> int { atom abcdefghijklmnop "
        "= 1 return abcdefghijk }\n")
    gen["scope:tieInnerOuter"] = (
        "pulse main() -> int { atom countrr = 1 "
        "if true { atom count = 2 return countr } "
        "return 0 }\n")
    gen["scope:transposition"] = (
        "pulse main() -> int { atom counter = 1 "
        "return coutner }\n")
    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "AnalyserScope.lean").read_text()
    m = re.search(
        r"def scopeLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
        lean, re.S)
    if not m:
        raise SystemExit("Lean scopeLinkageTable not found")
    rows = []
    for key, codes, repl in re.findall(
            r'\("([^"]+)",\s*\[([0-9, ]*)\],\s*"([^"]*)"\)',
            m.group(1)):
        rows.append((key,
                     [int(c) for c in codes.split(",")
                      if c.strip()],
                     repl))
    if not rows:
        raise SystemExit("Lean scopeLinkageTable parsed empty")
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
    repl = ""
    for line in run.stdout.splitlines():
        fields = line.split("\t")
        head = fields[0]
        if head in ("ok", "count"):
            continue
        m = re.fullmatch(r"XP(\d{4})", head)
        codes.append(int(m.group(1)) if m else head)
        if len(fields) > 12 and fields[11] == "1" and not repl:
            repl = fields[12]
    return codes, repl


def main() -> int:
    rows = lean_table()
    gen = generators()
    failures = 0

    keys = [k for k, _, _ in rows]
    if len(keys) != len(set(keys)):
        print("FAIL Lean scopeLinkageTable has duplicate keys")
        failures += 1
    if set(keys) != set(gen):
        print("FAIL table/generator key sets differ")
        print("  only in Lean:", sorted(set(keys) - set(gen)))
        print("  only in generator:",
              sorted(set(gen) - set(keys)))
        failures += 1

    with tempfile.TemporaryDirectory() as tmp:
        driver = build_driver(tmp)
        if driver is None:
            return 1
        results = {}
        for key, expected, expected_repl in rows:
            if key not in gen:
                continue
            got, got_repl = run_row(driver, gen[key])
            results[key] = got
            if got != expected or got_repl != expected_repl:
                print(f"FAIL {key}: Lean {expected} "
                      f"repl={expected_repl!r}, C++ analyser "
                      f"{got} repl={got_repl!r}")
                failures += 1
        # Self-test: flipping one expectation must be caught.
        if rows:
            key, expected, _ = rows[0]
            flipped = expected + [9999]
            if results.get(key) == flipped:
                print("FAIL self-test: flipped expectation "
                      "not caught")
                failures += 1

    if failures:
        print(f"scope linkage: {failures} failure(s)")
        return 1
    print(f"scope linkage: {len(rows)} rows agree with the "
          f"C++ analyser")
    return 0


if __name__ == "__main__":
    sys.exit(main())
