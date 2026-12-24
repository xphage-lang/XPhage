#!/usr/bin/env python3
"""Behavioural refinement check: ownership XP3009-XP3021 rest.

The first ownership corpus pinned XP3001-XP3008.  This check pins
the rest of the sema-emitted ownership block: XP3009 capsule
escape, XP3015 mutable global in a task/Echo child, XP3016
non-Send (mut_ref) capture, XP3017 malformed FFI contract,
XP3018 pointer extern with no contract (warning, analysis ok),
XP3019 non-Sync shared closure, XP3020 loan invalidated while
live, XP3021 local loan into a storing callee's placeholder,
plus partial moves (moved place reused, whole value used after
a field move) and a reborrow chain invalidated through the
subset edge -- full emission row each (code, span, severity,
underline, help, secondary span/label, replacement, message) --
and five clean programs (scalar out of a capsule, contracted
extern, snapshot capture, loan used before the mutation,
partial move leaving the other field usable).  Same driver
(sema_driver.cpp), same corpus pinned in Lean as
ownershipRestCorpusSources / ownershipRestCorpusExpected /
ownershipRestCorpusOk.  The driver does not merge the stdlib,
so the Echo shapes declare the spawn/wait signatures locally;
the analyser keys spawn sites by name, which is the behaviour
pinned here, not the stdlib bodies.  Trust-zone codes
XP3010-XP3014 are emitted by the interface zone analysis, not
the sema driver, and are pinned separately.

Honest scope: corpus differential, one shape per code (two
rows where one shape touches the global/capture twice); not a
proof over all inputs.

Usage: python3 tests/formal/check_ownership_rest_behaviour.py [repo-root]
Exit: 0 when every corpus emission agrees, 1 on any mismatch.
"""

import glob
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

CORPUS = [('pulse main() -> int {\n  shadow out = ""\n  capsule request {\n    atom body = "hello"\n    out = body\n  }\n  return out.len()\n}\n', [('XP3009', 5, 11, 'error', 7, 1, 0, 0, 0, '', 0, '', 'storing an aggregate value into `out`, which is declared outside the capsule escapes capsule `request`: aggregates allocated inside a capsule are released in bulk when the capsule ends')], 0), ('pulse task_spawn(f: pulse() -> int) -> int { return 0 }\npulse task_join(h: int) -> int { return h }\npulse echo_spawn(f: pulse() -> int) -> int { return 0 }\npulse echo_wait(e: int) -> int { return e }\nflux counter: int = 0\npulse main() -> int {\n  atom h = task_spawn(|| -> int { counter += 1 return counter })\n  return task_join(h)\n}\n', [('XP3015', 7, 35, 'error', 7, 1, 0, 0, 0, '', 0, '', 'task/Echo child touches mutable global `counter`: the parent may write it concurrently (data race)'), ('XP3015', 7, 55, 'error', 7, 1, 0, 0, 0, '', 0, '', 'task/Echo child touches mutable global `counter`: the parent may write it concurrently (data race)')], 0), ('pulse task_spawn(f: pulse() -> int) -> int { return 0 }\npulse task_join(h: int) -> int { return h }\npulse echo_spawn(f: pulse() -> int) -> int { return 0 }\npulse echo_wait(e: int) -> int { return e }\npulse f(v: mut_ref Vec<int>) -> int {\n  atom e = echo_spawn(|| -> int { v.push(9) return v.len() })\n  return echo_wait(e)\n}\npulse main() -> int { shadow xs: Vec<int> = spawn Vec<int> {} return f(xs) }\n', [('XP3016', 6, 35, 'error', 1, 1, 0, 0, 0, '', 0, '', 'task/Echo child captures `v` of type `mut_ref Vec<int>`: a `mut_ref` alias into parent storage cannot cross into a child task (the child may outlive the borrowed frame)'), ('XP3016', 6, 52, 'error', 1, 1, 0, 0, 0, '', 0, '', 'task/Echo child captures `v` of type `mut_ref Vec<int>`: a `mut_ref` alias into parent storage cannot cross into a child task (the child may outlive the borrowed frame)')], 0), ('extern "C" pulse xp_demo_read(p: *mut u8, n: int) -> int contract { nonnull(q) length(p, n) owner(nobody) }\npulse main() -> int { return 0 }\n', [('XP3017', 1, 0, 'error', 12, 1, 0, 0, 0, '', 0, '', 'FFI contract of extern pulse `xp_demo_read`: `nonnull` must name one parameter'), ('XP3017', 1, 0, 'error', 12, 1, 0, 0, 0, '', 0, '', 'FFI contract of extern pulse `xp_demo_read`: `owner` must be caller, callee or shared')], 0), ('extern "C" pulse xp_demo_read(p: *mut u8, n: int) -> int\npulse main() -> int { return 0 }\n', [('XP3018', 1, 0, 'warning', 12, 1, 0, 0, 0, '', 0, '', 'extern pulse `xp_demo_read` crosses a pointer or callback with no FFI contract')], 1), ('pulse task_spawn(f: pulse() -> int) -> int { return 0 }\npulse task_join(h: int) -> int { return h }\npulse echo_spawn(f: pulse() -> int) -> int { return 0 }\npulse echo_wait(e: int) -> int { return e }\npulse main() -> int {\n  shadow xs: Vec<int> = spawn Vec<int> {}\n  atom bump = || -> int { xs.push(1) return xs.len() }\n  atom a = task_spawn(|| -> int { return bump() })\n  atom b = task_spawn(|| -> int { return bump() })\n  return task_join(a) + task_join(b)\n}\n', [('XP3019', 7, 27, 'error', 2, 1, 0, 0, 0, '', 0, '', 'concurrently invoked work closure mutates captured `xs` of type `Vec<int>`: its environment is shared between tasks and is not Sync')], 0), ('pulse main() -> int {\n  shadow v = spawn Vec<int> {}\n  v.push(1)\n  shadow r: ref Vec<int> = v\n  v.push(2)\n  return r.len()\n}\n', [('XP3020', 5, 5, 'error', 1, 1, 1, 4, 0, 'loan `r` issued here', 0, '', 'mutating `v` while loan `r` of `v` is still live: the loan would observe stale storage')], 0), ('forge Bag { held: Vec<int> }\npulse store(x: mut_ref Bag, y: ref Vec<int>) { x.held = y }\npulse f(x: mut_ref Bag) -> int {\n  shadow v = spawn Vec<int> {}\n  v.push(1)\n  shadow r: ref Vec<int> = v\n  store(x, r)\n  return 0\n}\npulse main() -> int { return 0 }\n', [('XP3021', 7, 9, 'error', 7, 1, 0, 0, 0, '', 0, '', 'local loan of `v` flows into placeholder origin `stored parameter of `store`` (call): the borrow would outlive `v`, which is destroyed when this pulse returns')], 0), ('forge Holder { items: Vec<int> = spawn Vec<int> {} other: Vec<int> = spawn Vec<int> {} }\npulse take(v: own Vec<int>) -> int { return v.len() }\npulse main() -> int {\n  shadow h: Holder = spawn Holder {}\n  beam take(h.items)\n  return h.items.len()\n}\n', [('XP3001', 6, 12, 'error', 7, 1, 1, 5, 15, '`h.items` moved here', 0, '', 'use of moved value `h.items`')], 0), ('forge Holder { items: Vec<int> = spawn Vec<int> {} other: Vec<int> = spawn Vec<int> {} }\npulse take(v: own Vec<int>) -> int { return v.len() }\npulse use_holder(h: own Holder) -> int { return h.other.len() }\npulse main() -> int {\n  shadow h: Holder = spawn Holder {}\n  beam take(h.items)\n  return use_holder(h)\n}\n', [('XP3001', 7, 21, 'error', 1, 1, 1, 6, 15, '`h.items` moved here', 0, '', 'use of partially moved value `h`')], 0), ('pulse main() -> int {\n  shadow v = spawn Vec<int> {}\n  v.push(1)\n  shadow r: ref Vec<int> = v\n  shadow s: ref Vec<int> = r\n  v.push(2)\n  return s.len()\n}\n', [('XP3020', 6, 5, 'error', 1, 1, 1, 5, 0, 'loan `s` issued here', 0, '', 'mutating `v` while loan `s` of `v` is still live: the loan would observe stale storage')], 0), ('pulse main() -> int {\n  shadow total = 0\n  capsule request {\n    atom body = "hello"\n    total = body.len()\n  }\n  return total\n}\n', [], 1), ('extern "C" pulse xp_demo_read(p: *mut u8, n: int) -> int contract { nonnull(p) length(p, n) owner(caller) free(none) thread(safe) callback(none) }\npulse main() -> int { return 0 }\n', [], 1), ('pulse task_spawn(f: pulse() -> int) -> int { return 0 }\npulse task_join(h: int) -> int { return h }\npulse echo_spawn(f: pulse() -> int) -> int { return 0 }\npulse echo_wait(e: int) -> int { return e }\npulse main() -> int {\n  shadow n = 41\n  atom h = task_spawn(|| -> int { return n + 1 })\n  return task_join(h)\n}\n', [], 1), ('pulse main() -> int {\n  shadow v = spawn Vec<int> {}\n  v.push(1)\n  shadow r: ref Vec<int> = v\n  shadow n = r.len()\n  v.push(2)\n  return n + v.len()\n}\n', [], 1), ('forge Holder { items: Vec<int> = spawn Vec<int> {} other: Vec<int> = spawn Vec<int> {} }\npulse take(v: own Vec<int>) -> int { return v.len() }\npulse main() -> int {\n  shadow h: Holder = spawn Holder {}\n  h.other.push(2)\n  beam take(h.items)\n  return h.other.len()\n}\n', [], 1)]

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
                            int(p[5]), int(p[6]), int(p[7]),
                            int(p[8]), int(p[9]), p[10],
                            int(p[11]), p[12], p[3]))
            if got == [tuple(r) for r in expected] and got_ok == want_ok:
                print(f"ok   ownership-rest corpus {source[:40]!r}")
            else:
                failures += 1
                print(f"FAIL ownership-rest corpus {source[:40]!r}")
                print(f"  expected {expected} ok={want_ok}")
                print(f"  got      {got} ok={got_ok}")
        if failures:
            print(f"\nOWNERSHIP-REST BEHAVIOUR CHECK FAILED: {failures} corpus inputs")
            return 1
        print(
            f"\nownership-rest behaviour check: C++ ownership diagnostics "
            f"agree with the modelled corpus on {len(CORPUS)} inputs"
        )
        return 0


if __name__ == "__main__":
    sys.exit(main())
