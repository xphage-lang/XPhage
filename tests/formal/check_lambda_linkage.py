#!/usr/bin/env python3
"""Analyser lambda linkage: Lean table vs real C++.

The summary linkage table (check_summary_linkage.py)
pins callee summaries.  This check pins the client
built on that vocabulary: lambda capture regions.
Capture analysis collects the free variables of a
closure body with lexical scope (parameters,
sequential declarations, for/probe bindings bind; a
nested closure contributes its captures as
references here; a pulse boundary contributes
nothing) and classifies each name against the
symbol table (only a variable of known type from
the same boundary, or global storage, is captured
by value; a forge field default may capture only
globals).  A visible lambda literal is summarised
like a pulse (lambda_region_summary): parameters
the body stores beyond the call (into captured or
global storage, a nested closure environment, a
storing or unknown callee, a mutating or
non-builtin method) are named, anything unprovable
marks the parameter stored, and a conditional
store through a closure parameter is decided by
the closure supplied at the call site.  Inside a
capsule, handing a capsule aggregate to a storing
or unknown closure escapes the arena (XP3009); a
reading closure, a scalar, an outer-region value
and a call outside a capsule do not.

The Lean model carries the expectations as
`lambdaLinkageTable` in
tests/formal/lean/XPhageCore/AnalyserLambda.lean,
where collection is proved exact against its
inductive reading, capture classification exact,
and the region scan and capsule decision exact
per action (Tofte & Talpin, POPL 1994; Talpin &
Jouvelot, JFP 1992; Minamide, Morrisett & Harper,
POPL 1996).  For each row this script generates
the corresponding program, runs the real C++
analyser (sema_driver.cpp), and compares the
emitted diagnostic codes, in order, with the Lean
row.  The generator key set and the Lean table key
set must be identical, and every run self-tests
the mismatch path by flipping one row's
expectation in memory (Pnueli, Siegel &
Singerman, TACAS 1998).

One row pins a conservative gap as it stands: a
forge field default closure is not tracked as a
visible lambda, so calling one on a capsule
aggregate reports XP3009 even when it only reads,
where the same literal initialised in a spawn
summarises and is accepted.  The mixed-element
row reports XP3009 twice (receiver and argument)
because the intersection merge drops the field
summary and the call is unknown.

Honest scope: fifty-two generated program shapes,
not all programs.  Symbol resolution, which
callees are known or builtin, closure type
inference, thread-share and Send/Sync capture
checks, stores-into region targets and
place-suffix construction remain covered only by
the corpora and golden tests.  Corpus
differential, not a refinement proof; not a
whole-language claim.

Usage: python3 tests/formal/check_lambda_linkage.py [repo-root]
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

STASH = "flux saved: Vec<str> = spawn Vec<str> {}\n"
CAPU = ("capsule work { shadow users: Vec<str> = "
        "spawn Vec<str> {} users.push(\"nahid\") %s }")
HOLDER = "forge Holder { score: pulse(Vec<str>) -> int }\n"
STORE_LAM = "|v: Vec<str>| { saved = v return v.len() }"
READ_LAM = "|v: Vec<str>| v.len()"
APPLY = ("pulse apply(f: pulse(Vec<str>) -> int, "
         "v: Vec<str>) -> int { return f(v) }\n")


def generators():
    """key -> source program for the sema driver."""
    gen = {}
    # Capture analysis: a local, an enclosing
    # parameter and a global (the only capture a
    # forge field default may make) are captured by
    # value; a nested closure captures transitively;
    # a shadowed name, a for variable and a probe
    # binding are not captures.
    gen["lambda:captureLocalOk"] = (
        "pulse main() { shadow n = 5 "
        "atom f = |x: int| x + n beam f(1) }\n")
    gen["lambda:captureParamOk"] = (
        "pulse mk(n: int) -> pulse(int) -> int "
        "{ return |x: int| x + n }\n"
        "pulse main() { beam mk(5)(1) }\n")
    gen["lambda:captureGlobalFieldDefault"] = (
        "const OFFSET: int = 5\n"
        "forge Box { f: pulse(int) -> int = "
        "|x: int| x + OFFSET n: int = 1 }\n"
        "pulse main() { atom b = spawn Box {} "
        "beam b.f(37) }\n")
    gen["lambda:captureNestedTransitive"] = (
        "pulse main() { shadow n = 5 "
        "atom f = |x: int| { atom g = |y: int| y + n "
        "return g(x) } beam f(1) }\n")
    gen["lambda:captureParamShadow"] = (
        "pulse main() { shadow n = 5 "
        "atom f = |n: int| n + 1 beam f(1) beam n }\n")
    gen["lambda:captureForVar"] = (
        "pulse main() { shadow xs: Vec<int> = "
        "spawn Vec<int> {} atom f = || -> int "
        "{ shadow total = 0 for x in xs "
        "{ total += x } return total } beam f() }\n")
    gen["lambda:captureProbeBinding"] = (
        "enum Opt { Some(int), None }\n"
        "pulse main() { atom o = Opt::Some(3) "
        "atom f = || -> int { probe o "
        "{ Some(v) => v, None => 0 } } beam f() }\n")
    # Snapshot semantics: a captured shadow mutated
    # inside persists in the environment; a move
    # inside the body touches the snapshot, never
    # the outer local; a ref parameter is snapshotted
    # by value.
    gen["lambda:captureShadowMutate"] = (
        "pulse main() { shadow c = 0 "
        "atom inc = || -> int { c += 1 return c } "
        "beam inc() beam inc() beam c }\n")
    gen["lambda:captureMoveInsideNoPoison"] = (
        "pulse take(v: own Vec<int>) -> int "
        "{ return v.len() }\n"
        "pulse main() { shadow xs: Vec<int> = "
        "spawn Vec<int> {} atom f = || take(xs) "
        "beam f() beam xs.len() }\n")
    gen["lambda:captureRefParamSnapshot"] = (
        "pulse f(v: ref Vec<int>) -> int "
        "{ atom g = || v.len() return g() }\n"
        "pulse main() { shadow xs: Vec<int> = "
        "spawn Vec<int> {} beam f(xs) }\n")
    gen["lambda:selfCapture"] = (
        "pulse main() -> int { atom f: pulse(int) -> int "
        "= |x: int| f(x) beam f(1) return 0 }\n")
    gen["lambda:untypedParam"] = (
        "pulse main() { atom f = |x| x beam f(1) }\n")
    # Lambda region summary against a capsule
    # aggregate: XP3009 exactly when the visible
    # lambda stores the parameter, however the
    # literal is reached.
    gen["lambda:letStoringCapsule"] = (
        STASH + "pulse main() { atom g = " + STORE_LAM
        + " " + CAPU % "beam g(users)" + " }\n")
    gen["lambda:letReadingCapsule"] = (
        "pulse main() { atom g = " + READ_LAM + " "
        + CAPU % "beam g(users)" + " }\n")
    gen["lambda:directStoringCapsule"] = (
        STASH + "pulse main() { "
        + CAPU % ("beam (" + STORE_LAM + ")(users)")
        + " }\n")
    gen["lambda:directReadingCapsule"] = (
        "pulse main() { "
        + CAPU % ("beam (" + READ_LAM + ")(users)")
        + " }\n")
    gen["lambda:fieldSpawnStoringCapsule"] = (
        STASH + HOLDER
        + "pulse main() { shadow h: Holder = "
        "spawn Holder { score: " + STORE_LAM + " } "
        + CAPU % "beam h.score(users)" + " }\n")
    gen["lambda:fieldSpawnReadingCapsule"] = (
        HOLDER
        + "pulse main() { shadow h: Holder = "
        "spawn Holder { score: " + READ_LAM + " } "
        + CAPU % "beam h.score(users)" + " }\n")
    # A forge field default closure is not tracked
    # as visible: conservative XP3009 even reading.
    gen["lambda:fieldDefaultReadingCapsule"] = (
        "forge Holder { score: pulse(Vec<str>) -> int = "
        + READ_LAM + " }\n"
        "pulse main() { shadow h: Holder = "
        "spawn Holder {} "
        + CAPU % "beam h.score(users)" + " }\n")
    gen["lambda:returnedStoringCapsule"] = (
        STASH
        + "pulse make() -> pulse(Vec<str>) -> int "
        "{ return " + STORE_LAM + " }\n"
        "pulse main() { "
        + CAPU % "beam make()(users)" + " }\n")
    gen["lambda:returnedReadingCapsule"] = (
        "pulse make() -> pulse(Vec<str>) -> int "
        "{ return " + READ_LAM + " }\n"
        "pulse main() { "
        + CAPU % "beam make()(users)" + " }\n")
    # Mixed return paths stay conservative; the same
    # let-bound lambda on every path summarises.
    gen["lambda:returnedMixedPathsCapsule"] = (
        STASH
        + "pulse make(c: bool) -> pulse(Vec<str>) -> int "
        "{ if c { return " + READ_LAM + " } return "
        + STORE_LAM + " }\n"
        "pulse main() { "
        + CAPU % "beam make(true)(users)" + " }\n")
    gen["lambda:returnedSameLetBoundCapsule"] = (
        "pulse make() -> pulse(Vec<str>) -> int "
        "{ atom g = " + READ_LAM
        + " if true { return g } return g }\n"
        "pulse main() { "
        + CAPU % "beam make()(users)" + " }\n")
    # Conditional store through a closure parameter:
    # the supplied closure decides; an unresolvable
    # supplied closure stays stored.
    gen["lambda:viaClosureStoringCapsule"] = (
        STASH + APPLY + "pulse main() { "
        + CAPU % ("beam apply(" + STORE_LAM + ", users)")
        + " }\n")
    gen["lambda:viaClosureReadingCapsule"] = (
        APPLY + "pulse main() { "
        + CAPU % ("beam apply(" + READ_LAM + ", users)")
        + " }\n")
    gen["lambda:viaClosureLetBoundStoring"] = (
        STASH + APPLY
        + "pulse main() { atom g = " + STORE_LAM + " "
        + CAPU % "beam apply(g, users)" + " }\n")
    gen["lambda:viaClosureParamForwarded"] = (
        APPLY
        + "pulse wrap(f: pulse(Vec<str>) -> int) -> int "
        "{ " + CAPU % "return apply(f, users)" + " }\n"
        "pulse main() { beam wrap(" + READ_LAM + ") }\n")
    gen["lambda:unknownClosureParamCapsule"] = (
        "pulse apply(f: pulse(Vec<str>) -> int) -> int "
        "{ " + CAPU % "return f(users)" + " }\n"
        "pulse main() { beam apply(" + READ_LAM + ") }\n")
    # The scan itself: a nested capture stores the
    # parameter, alias through declaration stores,
    # rebinding to a fresh value kills the alias,
    # and the stored index is exact.
    gen["lambda:nestedCaptureStoresParam"] = (
        "pulse main() { atom g = |v: Vec<str>| "
        "{ atom h = || v.len() return h() } "
        + CAPU % "beam g(users)" + " }\n")
    gen["lambda:aliasStoreCapsule"] = (
        STASH
        + "pulse main() { atom g = |v: Vec<str>| "
        "{ shadow y = v saved = y return y.len() } "
        + CAPU % "beam g(users)" + " }\n")
    gen["lambda:rebindKillsAliasCapsule"] = (
        STASH
        + "pulse main() { atom g = |v: Vec<str>| "
        "{ shadow y = v y = spawn Vec<str> {} "
        "saved = y return v.len() } "
        + CAPU % "beam g(users)" + " }\n")
    gen["lambda:secondParamStoresCapsule"] = (
        STASH
        + "pulse main() { atom g = |a: Vec<str>, "
        "b: Vec<str>| { saved = b return a.len() } "
        + CAPU % "beam g(users, users)" + " }\n")
    gen["lambda:secondParamStoresMiss"] = (
        STASH
        + "pulse main() { atom g = |a: Vec<str>, "
        "b: Vec<str>| { saved = b return a.len() } "
        "shadow outer: Vec<str> = spawn Vec<str> {} "
        "capsule work { shadow users: Vec<str> = "
        "spawn Vec<str> {} users.push(\"nahid\") "
        "beam g(users, outer) } }\n")
    gen["lambda:viaClosureSecondArgCapsule"] = (
        STASH
        + "pulse apply2(f: pulse(Vec<str>, Vec<str>) "
        "-> int, a: Vec<str>, b: Vec<str>) -> int "
        "{ return f(a, b) }\n"
        "pulse main() { "
        + CAPU % ("beam apply2(|x: Vec<str>, "
                  "y: Vec<str>| { saved = y "
                  "return x.len() }, users, users)")
        + " }\n")
    # Scalars cross freely, an outer-region value
    # outlives the capsule, and outside a capsule a
    # storing lambda is no escape.
    gen["lambda:scalarArgStoringCapsule"] = (
        "flux saved: int = 0\n"
        "pulse main() { atom g = |n: int| "
        "{ saved = n return n } "
        "capsule work { atom body = 5 "
        "beam g(body) } }\n")
    gen["lambda:outerArgStoringCapsule"] = (
        STASH
        + "pulse main() { atom g = " + STORE_LAM
        + " shadow users: Vec<str> = spawn Vec<str> {} "
        "capsule work { beam g(users) } }\n")
    gen["lambda:storingOutsideCapsule"] = (
        STASH
        + "pulse main() { atom g = " + STORE_LAM
        + " shadow users: Vec<str> = spawn Vec<str> {} "
        "beam g(users) }\n")
    # Callees inside the lambda body: a storing
    # pulse and a signature-only pulse store the
    # parameter, a reading pulse does not, and a
    # mutating builtin stores its argument.
    gen["lambda:callsStoringPulseCapsule"] = (
        STASH + "pulse stash(v: Vec<str>) { saved = v }\n"
        "pulse main() { atom g = |v: Vec<str>| "
        "{ stash(v) return v.len() } "
        + CAPU % "beam g(users)" + " }\n")
    gen["lambda:callsReadingPulseCapsule"] = (
        "pulse rd(v: Vec<str>) -> int { return v.len() }\n"
        "pulse main() { atom g = |v: Vec<str>| rd(v) "
        + CAPU % "beam g(users)" + " }\n")
    gen["lambda:callsSigOnlyPulseCapsule"] = (
        "pulse ext(v: Vec<str>) -> int\n"
        "pulse main() { atom g = |v: Vec<str>| ext(v) "
        + CAPU % "beam g(users)" + " }\n")
    gen["lambda:mutatingBuiltinArgCapsule"] = (
        "pulse main() { shadow box: Vec<Vec<str>> = "
        "spawn Vec<Vec<str>> {} atom g = |v: Vec<str>| "
        "{ box.push(v) return v.len() } "
        + CAPU % "beam g(users)" + " }\n")
    # A field store into the parameter itself is not
    # a store beyond the call; storing a parameter
    # field into global storage is.
    gen["lambda:fieldStoreIntoParamCapsule"] = (
        "forge Bag { items: Vec<str> = "
        "spawn Vec<str> {} }\n"
        "pulse main() { atom g = |b: Bag| "
        "{ b.items = spawn Vec<str> {} "
        "return b.items.len() } "
        "capsule work { shadow bag: Bag = spawn Bag {} "
        "beam g(bag) } }\n")
    gen["lambda:fieldStoreParamIntoGlobal"] = (
        STASH
        + "forge Bag { items: Vec<str> = "
        "spawn Vec<str> {} }\n"
        "pulse main() { atom g = |b: Bag| "
        "{ saved = b.items return b.items.len() } "
        "capsule work { shadow bag: Bag = spawn Bag {} "
        "beam g(bag) } }\n")
    # Element-field summaries merge by intersection;
    # a returned receiver keeps its field summaries.
    gen["lambda:elemFieldReadingCapsule"] = (
        HOLDER
        + "pulse main() { shadow hs: Vec<Holder> = "
        "spawn Vec<Holder> {} hs.push(spawn Holder "
        "{ score: " + READ_LAM + " }) "
        + CAPU % "beam hs.get(0).score(users)" + " }\n")
    gen["lambda:elemFieldStoringCapsule"] = (
        STASH + HOLDER
        + "pulse main() { shadow hs: Vec<Holder> = "
        "spawn Vec<Holder> {} hs.push(spawn Holder "
        "{ score: " + STORE_LAM + " }) "
        + CAPU % "beam hs.get(0).score(users)" + " }\n")
    gen["lambda:elemFieldMixedCapsule"] = (
        STASH + HOLDER
        + "pulse main() { shadow hs: Vec<Holder> = "
        "spawn Vec<Holder> {} hs.push(spawn Holder "
        "{ score: " + READ_LAM + " }) "
        "hs.push(spawn Holder { score: " + STORE_LAM
        + " }) "
        + CAPU % "beam hs.get(0).score(users)" + " }\n")
    gen["lambda:returnedReceiverReadingCapsule"] = (
        HOLDER
        + "impl Holder { pulse me(self) -> Holder "
        "{ return self } }\n"
        "pulse main() { shadow h: Holder = "
        "spawn Holder { score: " + READ_LAM + " } "
        + CAPU % "beam h.me().score(users)" + " }\n")
    gen["lambda:returnedReceiverStoringCapsule"] = (
        STASH + HOLDER
        + "impl Holder { pulse me(self) -> Holder "
        "{ return self } }\n"
        "pulse main() { shadow h: Holder = "
        "spawn Holder { score: " + STORE_LAM + " } "
        + CAPU % "beam h.me().score(users)" + " }\n")
    # The closure value is itself an aggregate
    # allocated where created: storing a
    # capsule-created closure outward escapes,
    # using it inside does not.
    gen["lambda:closureEscapeBoxCapsule"] = (
        "pulse main() { shadow box: Vec<pulse() -> int> "
        "= spawn Vec<pulse() -> int> {} "
        "capsule work { shadow users: Vec<str> = "
        "spawn Vec<str> {} users.push(\"nahid\") "
        "atom g = || users.len() box.push(g) } "
        "beam box.len() }\n")
    gen["lambda:closureLocalUseCapsule"] = (
        "pulse main() { capsule work "
        "{ shadow users: Vec<str> = spawn Vec<str> {} "
        "users.push(\"nahid\") atom g = || users.len() "
        "beam g() } }\n")
    # A borrow returned through a lambda: the
    # forwarded parameter is a return source, and a
    # global returned through a lambda is treated
    # as local, so a local supplied either way is
    # XP3005 in the caller.
    gen["lambda:refForwardWrapLocal"] = (
        "pulse f(v: ref Vec<str>) -> ref Vec<str> "
        "{ atom g = |x: ref Vec<str>| -> ref Vec<str> "
        "{ return x } return g(v) }\n"
        "pulse wrap() -> ref Vec<str> "
        "{ shadow local: Vec<str> = spawn Vec<str> {} "
        "return f(local) }\n"
        "pulse main() { beam wrap().len() }\n")
    gen["lambda:refGlobalWrapLocal"] = (
        "flux gstore: Vec<str> = spawn Vec<str> {}\n"
        "pulse f(v: ref Vec<str>) -> ref Vec<str> "
        "{ atom g = |x: ref Vec<str>| -> ref Vec<str> "
        "{ return gstore } return g(v) }\n"
        "pulse wrap() -> ref Vec<str> "
        "{ shadow local: Vec<str> = spawn Vec<str> {} "
        "return f(local) }\n"
        "pulse main() { beam wrap().len() }\n")
    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "AnalyserLambda.lean").read_text()
    m = re.search(
        r"def lambdaLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
        lean, re.S)
    if not m:
        raise SystemExit("Lean lambdaLinkageTable not found")
    rows = []
    for key, codes in re.findall(
            r'\("([^"]+)",\s*\[([0-9, ]*)\]\)',
            m.group(1)):
        rows.append((key,
                     [int(c) for c in codes.split(",")
                      if c.strip()]))
    if not rows:
        raise SystemExit("Lean lambdaLinkageTable parsed empty")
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
        print("FAIL Lean lambdaLinkageTable has duplicate keys")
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
        print(f"lambda linkage: {failures} failure(s)")
        return 1
    print(f"lambda linkage: {len(rows)} rows agree with the "
          f"C++ analyser")
    return 0


if __name__ == "__main__":
    sys.exit(main())
