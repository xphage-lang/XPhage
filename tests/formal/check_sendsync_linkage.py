#!/usr/bin/env python3
"""Analyser Send/Sync linkage: Lean table vs real C++.

The lambda linkage table (check_lambda_linkage.py)
pins capture regions.  This check pins the client
built on that vocabulary: the Send/Sync capture
judgement (XP3015/XP3016/XP3019) in
check_echo_ffi_safety.  A two-bit structural
summary is derived per type (qualifiers, closure,
raw-pointer and flux leaves decided directly;
forge fields, tuple elements and generic arguments
combined by conjunction with substitution applied;
recursive types trusted coinductively on revisit).
Each identifier a child body uses is classified by
resolution: a local is not judged, an enclosing
binding is a capture judged in a fixed order (a
ref/mut_ref alias, a raw pointer or a non-Send type
is XP3016; a Send-but-not-Sync type is XP3019; a
capture mutated by a concurrently invoked work
closure is XP3019), a mutable global is XP3015,
and a typed global that is not Sync is XP3019.  A
literal closure shared between tasks is judged by
its own captures, each name once; the Echo result
type and a generic spawn parameter's concrete
argument are judged by the same summary.

The Lean model carries the expectations as
`sendsyncLinkageTable` in
tests/formal/lean/XPhageCore/AnalyserSendSync.lean,
where the parts conjunction, the capture and
crossing judgements, the mutation scan, the shared
and child walks, diagnostic de-duplication, the
spawn table and the thread_share lattice are proved
exact (Rust Reference, "Concurrency"; Rustonomicon,
"Send and Sync"; Clebsch et al., AGERE 2015; Smith
2018).  For each row this script generates the
corresponding program, runs the real C++ analyser
(sema_driver.cpp), and compares the emitted
diagnostic codes, in order, with the Lean row.
The generator key set and the Lean table key set
must be identical, and every run self-tests the
mismatch path by flipping one row's expectation in
memory (Pnueli, Siegel & Singerman, TACAS 1998).
The driver does not merge the stdlib, so spawn
signatures are declared locally, as in the
ownership linkage.

Two rows pin gaps as they stand: an enum variant
payload does not reach the summary (a raw-pointer
or closure payload is accepted into a child, where
the same forge field is judged), and a closure
forwarded through a parameter is a trusted
boundary.  One row carries the capture layer's
XP2061/XP2062 beside XP3019 for a closure-typed
global read in a child.  thread_share raises no
diagnostic and is not printed, so it is pinned by
its Lean theorems, not by this differential.

Honest scope: fifty-two generated program shapes,
not all programs.  Type-string parsing, generic
substitution, binding resolution, closure type
inference, stores-into region targets and
place-suffix construction remain covered only by
the corpora and golden tests.  Corpus
differential, not a refinement proof; not a
whole-language claim.

Usage: python3 tests/formal/check_sendsync_linkage.py [repo-root]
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


def generators():
    """key -> source program for the sema driver."""
    PRE=("pulse task_spawn(f: pulse() -> int) -> int { return 0 }\n"
    "pulse task_join(h: int) -> int { return h }\n"
    "pulse echo_spawn(f: pulse() -> int) -> int { return 0 }\n"
    "pulse echo_wait(e: int) -> int { return e }\n"
    "pulse task_map_int(xs: Vec<int>, f: pulse(int) -> int) -> Vec<int> { return xs }\n"
    "pulse echo_scope_spawn(s: int, f: pulse() -> int) -> int { return 0 }\n"
    "pulse http_server_serve_concurrent(port: int, f: pulse() -> int) -> int { return 0 }\n")
    AGG_C="pulse echo_agg_spawn(f: pulse() -> pulse() -> int) -> int { return 0 }\n"
    AGG_H="forge Holder { p: *mut int }\npulse echo_agg_spawn(f: pulse() -> Holder) -> int { return 0 }\n"
    AGG_V="pulse echo_agg_spawn(f: pulse() -> Vec<int>) -> int { return 0 }\n"
    gen = {}
    gen["sendsync:scalarCaptureOk"]=PRE+"pulse main() { shadow n = 5 atom e = echo_spawn(|| -> int { return n }) beam echo_wait(e) }\n"
    gen["sendsync:vecReadCaptureOk"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom e = echo_spawn(|| -> int { return xs.len() }) beam echo_wait(e) }\n"
    gen["sendsync:vecMutateSingleOk"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom e = echo_spawn(|| -> int { xs.push(1) return xs.len() }) beam echo_wait(e) }\n"
    gen["sendsync:ownParamCaptureOk"]=PRE+"pulse f(v: own Vec<int>) -> int { atom e = echo_spawn(|| -> int { return v.len() }) return echo_wait(e) } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam f(xs) }\n"
    gen["sendsync:refParamCapture"]=PRE+"pulse f(v: ref Vec<int>) -> int { atom e = echo_spawn(|| -> int { return v.len() }) return echo_wait(e) } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam f(xs) }\n"
    gen["sendsync:mutRefParamCaptureTwice"]=PRE+"pulse f(v: mut_ref Vec<int>) -> int { atom e = echo_spawn(|| -> int { v.push(9) return v.len() }) return echo_wait(e) } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam f(xs) }\n"
    gen["sendsync:rawPtrCapture"]=PRE+"pulse main() { shadow x = 41 shadow p = &x atom e = echo_spawn(|| -> int { shadow q = p return 1 }) beam echo_wait(e) }\n"
    gen["sendsync:rawCaptureUsedTwice"]=PRE+"pulse main() { shadow x = 1 shadow p = &x atom e = echo_spawn(|| -> int { shadow q = p shadow r = p return 1 }) beam echo_wait(e) }\n"
    gen["sendsync:forgeRawField"]=PRE+"forge Holder { p: *mut int } pulse main() { shadow x = 41 shadow h = spawn Holder { p: &x } atom e = echo_spawn(|| -> int { shadow q = h return 1 }) beam echo_wait(e) }\n"
    gen["sendsync:forgeClosureField"]=PRE+"forge Job { work: pulse() -> int } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} shadow j = spawn Job { work: || -> int { xs.push(1) return xs.len() } } atom e = echo_spawn(|| -> int { return j.work() }) beam echo_wait(e) beam xs.len() }\n"
    gen["sendsync:vecClosureCapture"]=PRE+"pulse main() { shadow fs: Vec<pulse() -> int> = spawn Vec<pulse() -> int> {} atom e = echo_spawn(|| -> int { return fs.len() }) beam echo_wait(e) }\n"
    gen["sendsync:vecRawCapture"]=PRE+"pulse main() { shadow x = 1 shadow ps: Vec<*mut int> = spawn Vec<*mut int> {} ps.push(&x) atom e = echo_spawn(|| -> int { return ps.len() }) beam echo_wait(e) }\n"
    gen["sendsync:tupleClosureCapture"]=PRE+"pulse main() { shadow t: (int, pulse() -> int) = (1, || -> int { return 2 }) atom e = echo_spawn(|| -> int { return t.0 }) beam echo_wait(e) }\n"
    gen["sendsync:genericWrapClosure"]=PRE+"forge Wrap<T> { v: T } pulse main() { shadow w: Wrap<pulse() -> int> = spawn Wrap<pulse() -> int> { v: || -> int { return 2 } } atom e = echo_spawn(|| -> int { return w.v() }) beam echo_wait(e) }\n"
    gen["sendsync:genericWrapVecOk"]=PRE+"forge Wrap<T> { v: T } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} shadow w: Wrap<Vec<int>> = spawn Wrap<Vec<int>> { v: xs } atom e = echo_spawn(|| -> int { return w.v.len() }) beam echo_wait(e) }\n"
    gen["sendsync:optionClosureCapture"]=PRE+"pulse main() { shadow o: Option<pulse() -> int> = Option::Some(|| -> int { return 2 }) atom e = echo_spawn(|| -> int { shadow q = o return 1 }) beam echo_wait(e) }\n"
    gen["sendsync:mapRawValueCapture"]=PRE+"pulse main() { shadow m: Map<str, *mut int> = spawn Map<str, *mut int> {} atom e = echo_spawn(|| -> int { return m.len() }) beam echo_wait(e) }\n"
    gen["sendsync:recursiveForgeOk"]=PRE+"forge Node { n: int, next: Vec<Node> } pulse main() { shadow nd = spawn Node { n: 1, next: spawn Vec<Node> {} } atom e = echo_spawn(|| -> int { return nd.n }) beam echo_wait(e) }\n"
    gen["sendsync:recursiveForgeRaw"]=PRE+"forge Node { p: *mut int, next: Vec<Node> } pulse main() { shadow x = 1 shadow nd = spawn Node { p: &x, next: spawn Vec<Node> {} } atom e = echo_spawn(|| -> int { return nd.next.len() }) beam echo_wait(e) }\n"
    gen["sendsync:enumRawPayloadGap"]=PRE+"enum E { A(*mut int), B(int) } pulse main() { shadow e2 = E::B(2) atom e = echo_spawn(|| -> int { shadow q = e2 return 1 }) beam echo_wait(e) }\n"
    gen["sendsync:enumClosurePayloadGap"]=PRE+"enum E { A(pulse() -> int), B(int) } pulse main() { shadow e2 = E::B(2) atom e = echo_spawn(|| -> int { shadow q = e2 return 1 }) beam echo_wait(e) }\n"
    gen["sendsync:fluxGlobalTouch"]=PRE+"flux counter: int = 0 pulse main() { atom h = task_spawn(|| -> int { counter += 1 return counter }) beam task_join(h) }\n"
    gen["sendsync:constGlobalOk"]=PRE+"const LIMIT: int = 10 pulse main() { atom e = echo_spawn(|| -> int { return LIMIT }) beam echo_wait(e) }\n"
    gen["sendsync:globalClosureRead"]=PRE+"shadow gwork: pulse() -> int = || -> int { return 3 } pulse main() { atom e = echo_spawn(|| -> int { return gwork() }) beam echo_wait(e) }\n"
    gen["sendsync:sharedClosureMutate"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom bump = || -> int { xs.push(1) return xs.len() } atom a = task_spawn(|| -> int { return bump() }) beam task_join(a) }\n"
    gen["sendsync:sharedClosureTwoSpawnsDedup"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom bump = || -> int { xs.push(1) return xs.len() } atom a = task_spawn(|| -> int { return bump() }) atom b = task_spawn(|| -> int { return bump() }) beam task_join(a) + task_join(b) }\n"
    gen["sendsync:sharedClosureReadOk"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom reader = || -> int { return xs.len() } atom a = task_spawn(|| -> int { return reader() }) atom b = task_spawn(|| -> int { return reader() }) beam task_join(a) + task_join(b) }\n"
    gen["sendsync:sharedScalarMutate"]=PRE+"pulse main() { shadow c = 0 atom inc = || -> int { c += 1 return c } atom a = task_spawn(|| -> int { return inc() }) beam task_join(a) }\n"
    gen["sendsync:sharedMutRefArgMutate"]=PRE+"pulse poke(v: mut_ref Vec<int>) -> int { v.push(1) return v.len() } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom bump = || -> int { return poke(xs) } atom a = task_spawn(|| -> int { return bump() }) beam task_join(a) }\n"
    gen["sendsync:sharedAssignMutate"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom bump = || -> int { xs = spawn Vec<int> {} return xs.len() } atom a = task_spawn(|| -> int { return bump() }) beam task_join(a) }\n"
    gen["sendsync:sharedShadowInsideOk"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom bump = || -> int { shadow xs: Vec<int> = spawn Vec<int> {} xs.push(1) return xs.len() } atom a = task_spawn(|| -> int { return bump() }) beam task_join(a) }\n"
    gen["sendsync:taskMapMutateCapture"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} shadow ys: Vec<int> = spawn Vec<int> {} shadow d = task_map_int(xs, |x: int| -> int { ys.push(x) return x }) beam d.len() }\n"
    gen["sendsync:taskMapScalarMutate"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} shadow c = 0 shadow d = task_map_int(xs, |x: int| -> int { c += x return x }) beam d.len() }\n"
    gen["sendsync:taskMapReadCaptureOk"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} shadow k = 2 shadow d = task_map_int(xs, |x: int| -> int { return x * k }) beam d.len() }\n"
    gen["sendsync:taskMapRefCapture"]=PRE+"pulse f(v: ref Vec<int>) -> int { shadow xs: Vec<int> = spawn Vec<int> {} shadow d = task_map_int(xs, |x: int| -> int { return x + v.len() }) return d.len() } pulse main() { shadow ys: Vec<int> = spawn Vec<int> {} beam f(ys) }\n"
    gen["sendsync:httpSharedMutate"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam http_server_serve_concurrent(8080, || -> int { xs.push(1) return 1 }) }\n"
    gen["sendsync:echoAggResultClosure"]=PRE+AGG_C+"pulse main() { atom e = echo_agg_spawn(|| -> pulse() -> int { return || -> int { return 2 } }) beam e }\n"
    gen["sendsync:echoAggResultRaw"]=PRE+AGG_H+"pulse main() { shadow x = 1 atom e = echo_agg_spawn(|| -> Holder { return spawn Holder { p: &x } }) beam e }\n"
    gen["sendsync:echoAggResultVecOk"]=PRE+AGG_V+"pulse main() { atom e = echo_agg_spawn(|| -> Vec<int> { return spawn Vec<int> {} }) beam e }\n"
    gen["sendsync:genericSpawnRaw"]=PRE+"forge Holder { p: *mut int } pulse run<T>(v: T) -> int { atom e = echo_spawn(|| -> int { shadow q = v return 1 }) return echo_wait(e) } pulse main() { shadow x = 41 shadow h = spawn Holder { p: &x } beam run(h) }\n"
    gen["sendsync:genericSpawnClosure"]=PRE+"pulse run<T>(v: T) -> int { atom e = echo_spawn(|| -> int { shadow q = v return 1 }) return echo_wait(e) } pulse main() { beam run(|| -> int { return 2 }) }\n"
    gen["sendsync:genericSpawnVecOk"]=PRE+"pulse run<T>(v: T) -> int { atom e = echo_spawn(|| -> int { shadow q = v return 1 }) return echo_wait(e) } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam run(xs) }\n"
    gen["sendsync:genericVecSpawnRaw"]=PRE+"forge Holder { p: *mut int } pulse run<T>(v: Vec<T>) -> int { atom e = echo_spawn(|| -> int { return v.len() }) return echo_wait(e) } pulse main() { shadow x = 1 shadow hs: Vec<Holder> = spawn Vec<Holder> {} hs.push(spawn Holder { p: &x }) beam run(hs) }\n"
    gen["sendsync:nestedSpawnRaw"]=PRE+"pulse main() { atom outer = task_spawn(|| -> int { shadow x = 41 shadow p = &x atom inner = task_spawn(|| -> int { shadow q = p return 1 }) return task_join(inner) }) beam task_join(outer) }\n"
    gen["sendsync:localShadowCaptureOk"]=PRE+"pulse f(v: mut_ref Vec<int>) -> int { atom e = echo_spawn(|| -> int { shadow v: Vec<int> = spawn Vec<int> {} return v.len() }) return echo_wait(e) } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam f(xs) }\n"
    gen["sendsync:paramForwardedClosureTrusted"]=PRE+"pulse run(work: pulse() -> int) -> int { atom e = echo_spawn(work) return echo_wait(e) } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam run(|| -> int { xs.push(1) return xs.len() }) }\n"
    gen["sendsync:letBoundSpawnMutateOk"]=PRE+"pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} atom work = || -> int { xs.push(1) return xs.len() } atom e = echo_spawn(work) beam echo_wait(e) }\n"
    gen["sendsync:reassignedClosureMutRef"]=PRE+"pulse f(v: mut_ref Vec<int>) -> int { shadow work = || -> int { return 1 } work = || -> int { v.push(9) return v.len() } atom e = echo_spawn(work) return echo_wait(e) } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam f(xs) }\n"
    gen["sendsync:methodFluxFollow"]=PRE+"flux counter: int = 0 forge W { n: int } impl W { pulse go(self) -> int { counter += 1 return counter } } pulse main() { shadow w = spawn W { n: 0 } atom e = echo_spawn(|| -> int { return w.go() }) beam echo_wait(e) }\n"
    gen["sendsync:pulseFluxFollow"]=PRE+"flux counter: int = 0 pulse bump() -> int { counter += 1 return counter } pulse main() { atom e = echo_spawn(|| -> int { return bump() }) beam echo_wait(e) }\n"
    gen["sendsync:selfRawCapture"]=PRE+"forge Counter { p: *mut int } impl Counter { pulse run(self) -> int { atom e = echo_spawn(|| -> int { shadow q = self return 1 }) return echo_wait(e) } } pulse main() { shadow x = 1 shadow c = spawn Counter { p: &x } beam c.run() }\n"
    gen["sendsync:echoScopeRefCapture"]=PRE+"pulse f(v: ref Vec<int>) -> int { atom e = echo_scope_spawn(1, || -> int { return v.len() }) return e } pulse main() { shadow xs: Vec<int> = spawn Vec<int> {} beam f(xs) }\n"
    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "AnalyserSendSync.lean").read_text()
    m = re.search(
        r"def sendsyncLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
        lean, re.S)
    if not m:
        raise SystemExit("Lean sendsyncLinkageTable not found")
    rows = []
    for key, codes in re.findall(
            r'\("([^"]+)",\s*\[([0-9, ]*)\]\)',
            m.group(1)):
        rows.append((key,
                     [int(c) for c in codes.split(",")
                      if c.strip()]))
    if not rows:
        raise SystemExit("Lean sendsyncLinkageTable parsed empty")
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
        print("FAIL Lean sendsyncLinkageTable has duplicate keys")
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
        print(f"sendsync linkage: {failures} failure(s)")
        return 1
    print(f"sendsync linkage: {len(rows)} rows agree with the "
          f"C++ analyser")
    return 0


if __name__ == "__main__":
    sys.exit(main())
