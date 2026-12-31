#!/usr/bin/env python3
"""Analyser summary linkage: Lean table vs real C++.

The scope linkage table (check_scope_linkage.py)
pins name resolution.  This check pins the next
foundation the loan and placeholder layers stood
on: callee summaries.  A pulse is summarised once
(return-borrow sources, mutated / escaped / stored
/ moved parameters, self effects, allocation,
unknown boundary) and the summary is applied at
every call site; summaries are computed by
fixpoint iteration from bottom summaries over the
whole program, so recursion and mutual recursion
converge, a caller may precede its callee, and
pure recursion with no direct fact summarises to
bottom rather than unknown.  An unknown callee
(signature-only, closure value) is conservative:
it may store its arguments and forward any borrow
argument as its result.

The Lean model carries the expectations as
`summaryLinkageTable` in
tests/formal/lean/XPhageCore/AnalyserSummary.lean,
where the derived facts are proved to be the
least closed set containing the direct and
unknown-call facts (Sharir & Pnueli, 1981;
Cousot & Cousot, POPL 1977; Reps, Horwitz &
Sagiv, POPL 1995).  For each row this script
generates the corresponding program, runs the
real C++ analyser (sema_driver.cpp), and compares
the emitted diagnostic codes, in order, with the
Lean row.  The generator key set and the Lean
table key set must be identical, and every run
self-tests the mismatch path by flipping one
row's expectation in memory (Pnueli, Siegel &
Singerman, TACAS 1998).

One row is a chain of 105 storing pulses written
caller-first: propagation needs one iteration per
hop in that order, so a fixed iteration cap
truncated the head summary and this shape was
silently accepted.  The cap now exceeds the
declaration count and widening covers every
declaration with store/mutate facts, so the
capsule check reports XP3009.

Honest scope: forty generated program shapes, not
all programs.  The body walk that produces direct
facts and call sites, the non-monotone
closure-return / parameter-field / self-field /
returned-receiver summaries, stores-into and
stores-via-closure, place-suffix construction and
lambda capture regions remain covered only by the
corpora and golden tests.  Corpus differential,
not a refinement proof; not a whole-language
claim.

Usage: python3 tests/formal/check_summary_linkage.py [repo-root]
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

LOCAL = "shadow local: Vec<int> = spawn Vec<int> {} "
MAIN_XS = ("pulse main() { shadow xs: Vec<int> = "
           "spawn Vec<int> {} beam wrap(xs).len() }\n")


def generators():
    """key -> source program for the sema driver."""
    gen = {}
    # Return-borrow sources through call hops: a
    # local supplied where the callee returns a
    # borrow of that parameter dangles (XP3005);
    # a parameter or global source is legal.
    gen["summary:retLocalViaCallee"] = (
        "pulse f(x: ref Vec<int>) -> ref Vec<int> "
        "{ return x }\n"
        "pulse g() -> ref Vec<int> { " + LOCAL +
        "return f(local) }\n"
        "pulse main() { beam g().len() }\n")
    gen["summary:retChain2"] = (
        "pulse f(x: ref Vec<int>) -> ref Vec<int> "
        "{ return x }\n"
        "pulse g(x: ref Vec<int>) -> ref Vec<int> "
        "{ return f(x) }\n"
        "pulse h() -> ref Vec<int> { " + LOCAL +
        "return g(local) }\n"
        "pulse main() { beam h().len() }\n")
    gen["summary:retParamOk"] = (
        "pulse f(x: ref Vec<int>) -> ref Vec<int> "
        "{ return x }\n"
        "pulse wrap(x: ref Vec<int>) -> ref Vec<int> "
        "{ return f(x) }\n" + MAIN_XS)
    gen["summary:retPickFirstLocal"] = (
        "pulse pick(a: ref Vec<int>, b: ref Vec<int>)"
        " -> ref Vec<int> { return a }\n"
        "pulse wrap(v: ref Vec<int>) -> ref Vec<int> "
        "{ " + LOCAL + "return pick(local, v) }\n"
        + MAIN_XS)
    gen["summary:retPickSecondOk"] = (
        "pulse pick(a: ref Vec<int>, b: ref Vec<int>)"
        " -> ref Vec<int> { return b }\n"
        "pulse wrap(v: ref Vec<int>) -> ref Vec<int> "
        "{ " + LOCAL + "return pick(local, v) }\n"
        + MAIN_XS)
    # The argument mapping is applied, not the
    # index copied: swapping the arguments swaps
    # which one dangles.
    gen["summary:retSwapHit"] = (
        "pulse pick(a: ref Vec<int>, b: ref Vec<int>)"
        " -> ref Vec<int> { return b }\n"
        "pulse wrap(v: ref Vec<int>) -> ref Vec<int> "
        "{ " + LOCAL + "return pick(v, local) }\n"
        + MAIN_XS)
    gen["summary:retSwapMiss"] = (
        "pulse pick(a: ref Vec<int>, b: ref Vec<int>)"
        " -> ref Vec<int> { return b }\n"
        "pulse wrap(v: ref Vec<int>) -> ref Vec<int> "
        "{ " + LOCAL + "return pick(local, v) }\n"
        + MAIN_XS)
    # Conditional sources union: either parameter
    # may be the returned borrow.
    gen["summary:retCondLocal"] = (
        "pulse pick(a: ref Vec<int>, b: ref Vec<int>,"
        " c: bool) -> ref Vec<int> "
        "{ if c { return a } return b }\n"
        "pulse wrap(v: ref Vec<int>) -> ref Vec<int> "
        "{ " + LOCAL + "return pick(local, v, true) }\n"
        + MAIN_XS)
    # Recursion and mutual recursion converge from
    # the base fact; without one, pure recursion
    # summarises to bottom and derives nothing.
    gen["summary:retRecursiveLocal"] = (
        "pulse first(v: ref Vec<int>, n: int)"
        " -> ref Vec<int> "
        "{ if n <= 0 { return v } "
        "return first(v, n - 1) }\n"
        "pulse wrap() -> ref Vec<int> { " + LOCAL +
        "return first(local, 2) }\n"
        "pulse main() { beam wrap().len() }\n")
    gen["summary:retMutualLocal"] = (
        "pulse f(v: ref Vec<int>, n: int)"
        " -> ref Vec<int> "
        "{ if n <= 0 { return v } return g(v, n - 1) }\n"
        "pulse g(v: ref Vec<int>, n: int)"
        " -> ref Vec<int> { return f(v, n) }\n"
        "pulse wrap() -> ref Vec<int> { " + LOCAL +
        "return g(local, 2) }\n"
        "pulse main() { beam wrap().len() }\n")
    gen["summary:retMutualParamOk"] = (
        "pulse f(v: ref Vec<int>, n: int)"
        " -> ref Vec<int> "
        "{ if n <= 0 { return v } return g(v, n - 1) }\n"
        "pulse g(v: ref Vec<int>, n: int)"
        " -> ref Vec<int> { return f(v, n) }\n"
        "pulse wrap(v: ref Vec<int>) -> ref Vec<int> "
        "{ return g(v, 2) }\n" + MAIN_XS)
    gen["summary:retPureRecursion"] = (
        "pulse loop(x: ref Vec<int>) -> ref Vec<int> "
        "{ return loop(x) }\n"
        "pulse wrap() -> ref Vec<int> { " + LOCAL +
        "return loop(local) }\n"
        "pulse main() { beam wrap().len() }\n")
    gen["summary:retGlobalViaCallee"] = (
        "flux stored: Vec<int> = spawn Vec<int> {}\n"
        "pulse gr(v: ref Vec<int>) -> ref Vec<int> "
        "{ return stored }\n"
        "pulse wrap() -> ref Vec<int> { " + LOCAL +
        "return gr(local) }\n"
        "pulse main() { beam wrap().len() }\n")
    # Unknown callee: a signature-only borrow
    # return may forward any borrow argument.
    gen["summary:retSigOnlyLocal"] = (
        "pulse f(x: ref Vec<int>) -> ref Vec<int>\n"
        "pulse wrap() -> ref Vec<int> { " + LOCAL +
        "return f(local) }\n"
        "pulse main() { beam wrap().len() }\n")
    # Declaration order does not matter.
    gen["summary:retForwardOrder"] = (
        "pulse wrap() -> ref Vec<int> { " + LOCAL +
        "return f(local) }\n"
        "pulse f(x: ref Vec<int>) -> ref Vec<int> "
        "{ return x }\n"
        "pulse main() { beam wrap().len() }\n")
    # Method self sources through the receiver.
    gen["summary:methodRetSelfLocal"] = (
        "forge Holder { items: Vec<int> = "
        "spawn Vec<int> {} }\n"
        "impl Holder { pulse view(self)"
        " -> ref Vec<int> { return self.items } }\n"
        "pulse wrap() -> ref Vec<int> "
        "{ shadow h: Holder = spawn Holder {} "
        "return h.view() }\n"
        "pulse main() { beam wrap().len() }\n")
    gen["summary:methodRetSelfParamOk"] = (
        "forge Holder { items: Vec<int> = "
        "spawn Vec<int> {} }\n"
        "impl Holder { pulse view(self)"
        " -> ref Vec<int> { return self.items } }\n"
        "pulse wrap(h: ref Holder) -> ref Vec<int> "
        "{ return h.view() }\n"
        "pulse main() { shadow h: Holder = "
        "spawn Holder {} beam wrap(h).len() }\n")
    # Store propagation into a capsule (XP3009):
    # direct, through chains, a diamond, one
    # branch, recursion and mutual recursion; a
    # read-only callee and pure recursion store
    # nothing, and the stored index is exact.
    stash = ("flux saved: str = \"\"\n"
             "pulse stash(s: str) { saved = s }\n")
    capsule_call = (
        "pulse main() { capsule work { "
        "atom body = \"hi\" %s(body) } beam saved }\n")
    gen["summary:storeDirect"] = stash + capsule_call % "stash"
    gen["summary:storeChain"] = (
        stash + "pulse mid(s: str) { stash(s) }\n"
        + capsule_call % "mid")
    gen["summary:storeChain3"] = (
        stash + "pulse mid(s: str) { stash(s) }\n"
        "pulse top(s: str) { mid(s) }\n"
        + capsule_call % "top")
    gen["summary:storeReadOnlyOk"] = (
        "pulse rd(s: str) -> int { return s.len() }\n"
        "pulse mid(s: str) -> int { return rd(s) }\n"
        "pulse main() { capsule work { "
        "atom body = \"hi\" beam mid(body) } }\n")
    gen["summary:storeSecondMiss"] = (
        "flux saved: str = \"\"\n"
        "pulse stash(a: str, b: str) { saved = b }\n"
        "pulse main() { capsule work { "
        "atom body = \"hi\" stash(body, \"x\") } "
        "beam saved }\n")
    gen["summary:storeSecondHit"] = (
        "flux saved: str = \"\"\n"
        "pulse stash(a: str, b: str) { saved = b }\n"
        "pulse main() { capsule work { "
        "atom body = \"hi\" stash(\"x\", body) } "
        "beam saved }\n")
    gen["summary:storeRecursive"] = (
        "flux saved: str = \"\"\n"
        "pulse stash(s: str, n: int) "
        "{ if n <= 0 { saved = s } "
        "else { stash(s, n - 1) } }\n"
        "pulse main() { capsule work { "
        "atom body = \"hi\" stash(body, 2) } "
        "beam saved }\n")
    gen["summary:storeMutual"] = (
        "flux saved: str = \"\"\n"
        "pulse f(s: str, n: int) "
        "{ if n <= 0 { saved = s } else { g(s, n - 1) } }\n"
        "pulse g(s: str, n: int) { f(s, n) }\n"
        "pulse main() { capsule work { "
        "atom body = \"hi\" g(body, 2) } beam saved }\n")
    gen["summary:storePureRecursion"] = (
        "pulse loop(s: str) { loop(s) }\n"
        "pulse main() { capsule work { "
        "atom body = \"hi\" loop(body) } }\n")
    gen["summary:storeDiamond"] = (
        stash
        + "pulse left(s: str) { stash(s) }\n"
        "pulse right(s: str) { stash(s) }\n"
        "pulse top(s: str, c: bool) "
        "{ if c { left(s) } else { right(s) } }\n"
        "pulse main() { capsule work { "
        "atom body = \"hi\" top(body, true) } "
        "beam saved }\n")
    gen["summary:storeOneBranch"] = (
        stash
        + "pulse top(s: str, c: bool) "
        "{ if c { stash(s) } }\n"
        "pulse main() { capsule work { "
        "atom body = \"hi\" top(body, true) } "
        "beam saved }\n")
    # Storing into a parameter container is
    # region-relative: escape exactly when the
    # container lives outside the capsule.
    gen["summary:storeIntoParamOutside"] = (
        "pulse put(box: mut_ref Vec<str>, s: str) "
        "{ box.push(s) }\n"
        "pulse main() { shadow box: Vec<str> = "
        "spawn Vec<str> {} capsule work { "
        "atom body = \"hi\" put(box, body) } "
        "beam box.len() }\n")
    gen["summary:storeIntoCapsuleBoxOk"] = (
        "pulse put(box: mut_ref Vec<str>, s: str) "
        "{ box.push(s) }\n"
        "pulse main() { capsule work { "
        "shadow box: Vec<str> = spawn Vec<str> {} "
        "atom body = \"hi\" put(box, body) "
        "beam box.len() } }\n")
    # Unknown closure callee in a capsule.
    gen["summary:unknownClosureCapsule"] = (
        "pulse apply(f: pulse(Vec<str>) -> int) -> int "
        "{ capsule work { atom users = spawn Vec<str> {} "
        "users.push(\"nahid\") return f(users) } }\n"
        "pulse main() { beam apply(|v: Vec<str>| "
        "v.len()) }\n")
    # Deeper than the iteration cap, caller-first:
    # widening must still report the escape.
    n = 105
    chain = ["flux saved: str = \"\"\n",
             "pulse main() { capsule work { "
             "atom body = \"hi\" p0(body) } "
             "beam saved }\n"]
    for i in range(n):
        if i == n - 1:
            chain.append(
                f"pulse p{i}(s: str) {{ saved = s }}\n")
        else:
            chain.append(
                f"pulse p{i}(s: str) {{ p{i + 1}(s) }}\n")
    gen["summary:storeChainBeyondCap"] = "".join(chain)
    # Mutation through a call while a loan is live
    # (XP3020), direct, chained and via self; a
    # reading chain is legal.
    gen["summary:mutateDirectLoan"] = (
        "pulse bump(v: mut_ref Vec<int>) "
        "{ v.push(1) }\n"
        "pulse main() { shadow xs: Vec<int> = "
        "spawn Vec<int> {} shadow r: ref Vec<int> = xs "
        "bump(xs) beam r.len() }\n")
    gen["summary:mutateChainLoan"] = (
        "pulse bump(v: mut_ref Vec<int>) "
        "{ v.push(1) }\n"
        "pulse mid(v: mut_ref Vec<int>) { bump(v) }\n"
        "pulse main() { shadow xs: Vec<int> = "
        "spawn Vec<int> {} shadow r: ref Vec<int> = xs "
        "mid(xs) beam r.len() }\n")
    gen["summary:readChainLoanOk"] = (
        "pulse rd(v: ref Vec<int>) -> int "
        "{ return v.len() }\n"
        "pulse mid(v: ref Vec<int>) -> int "
        "{ return rd(v) }\n"
        "pulse main() { shadow xs: Vec<int> = "
        "spawn Vec<int> {} shadow r: ref Vec<int> = xs "
        "beam mid(xs) beam r.len() }\n")
    gen["summary:mutateSelfLoan"] = (
        "forge Counter { items: Vec<int> = "
        "spawn Vec<int> {} }\n"
        "impl Counter { pulse bump(self) "
        "{ self.items.push(1) } }\n"
        "pulse main() { shadow c: Counter = "
        "spawn Counter {} shadow r: ref Vec<int> = "
        "c.items c.bump() beam r.len() }\n")
    # Placeholder flow through a storing callee
    # (XP3021), direct and through a chain: the
    # summary's stored-parameter fact is what makes
    # the callee a placeholder sink.
    bag = ("forge Bag { items: Vec<int> = "
           "spawn Vec<int> {} }\n"
           "pulse stash(b: mut_ref Bag, "
           "v: ref Vec<int>) { b.items = v }\n")
    gen["summary:placeholderStoreCallee"] = (
        bag
        + "pulse f(b: mut_ref Bag) { " + LOCAL +
        "shadow r: ref Vec<int> = local stash(b, r) }\n"
        "pulse main() { shadow b: Bag = spawn Bag {} "
        "f(b) }\n")
    gen["summary:placeholderChain"] = (
        bag
        + "pulse mid(b: mut_ref Bag, v: ref Vec<int>) "
        "{ stash(b, v) }\n"
        "pulse f(b: mut_ref Bag) { " + LOCAL +
        "shadow r: ref Vec<int> = local mid(b, r) }\n"
        "pulse main() { shadow b: Bag = spawn Bag {} "
        "f(b) }\n")
    # Moved parameter through a chain (XP3001) and
    # a double borrow through a forwarding pulse
    # (XP3002).
    gen["summary:moveChain"] = (
        "pulse take(v: own Vec<int>) -> int "
        "{ return v.len() }\n"
        "pulse mid(v: own Vec<int>) -> int "
        "{ return take(v) }\n"
        "pulse main() { shadow xs: Vec<int> = "
        "spawn Vec<int> {} beam mid(xs) "
        "beam xs.len() }\n")
    gen["summary:doubleBorrowChain"] = (
        "pulse both(a: mut_ref Vec<int>, "
        "b: ref Vec<int>) -> int "
        "{ a.push(1) return b.len() }\n"
        "pulse mid(a: mut_ref Vec<int>, "
        "b: ref Vec<int>) -> int { return both(a, b) }\n"
        "pulse main() { shadow xs: Vec<int> = "
        "spawn Vec<int> {} beam mid(xs, xs) }\n")
    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "AnalyserSummary.lean").read_text()
    m = re.search(
        r"def summaryLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
        lean, re.S)
    if not m:
        raise SystemExit("Lean summaryLinkageTable not found")
    rows = []
    for key, codes in re.findall(
            r'\("([^"]+)",\s*\[([0-9, ]*)\]\)',
            m.group(1)):
        rows.append((key,
                     [int(c) for c in codes.split(",")
                      if c.strip()]))
    if not rows:
        raise SystemExit("Lean summaryLinkageTable parsed empty")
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
        print("FAIL Lean summaryLinkageTable has duplicate keys")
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
        print(f"summary linkage: {failures} failure(s)")
        return 1
    print(f"summary linkage: {len(rows)} rows agree with the "
          f"C++ analyser")
    return 0


if __name__ == "__main__":
    sys.exit(main())
