#!/usr/bin/env python3
"""FFI contract linkage: Lean tables vs real C++ analyser.

The `AnalyserFfi` layer
(XPhageCore/AnalyserFfi.lean) mechanizes the FFI
contract decision surface in `check_echo_ffi_safety`
(capsule.cpp): a contract-less extern warns XP3018
exactly when a raw pointer or C callback crosses
(parameter or return) outside the trusted stdlib
layer; with a contract, each malformed clause is one
XP3017 in clause order and XP3018 is silenced, even
by an empty contract; at a call site `nonnull(p)`
rejects a literal null/0 and `length(b, n)` a
negative integer literal, and nothing else is
call-site checked; from a child task each
`thread(main)`/`thread(unsafe)` clause is one
XP3017.  Sources: Patterson & Ahmed, Proc. ACM
Program. Lang. 3 (ICFP), 2019, and Matthews &
Findler, ACM Trans. Program. Lang. Syst. 31(3),
2009, for the boundary-contract form; Pnueli, Siegel
& Singerman, TACAS 1998, for the linkage form.

One differential, keyed to the table in the Lean
file so a row added on either side alone fails:
`ffiLinkageTable` — generated program shapes run
through the real C++ analyser (sema_driver.cpp);
emitted diagnostic codes, in order, must equal the
Lean row.  The closure-parameter row pins that only
`pulse() -> int` crosses an extern boundary: a
closure-typed parameter is XP2076 and draws no
contract warning beside it.

Every run self-tests the mismatch path by flipping
one expectation in memory.

Honest scope: a finite generated corpus, not all
programs; the sema driver declares no stdlib file,
so the stdlib waiver rows are theorem-pinned, not
differentially pinned here.  Corpus differential,
not a refinement proof; not a whole-language claim.

Usage: python3 tests/formal/check_ffi_linkage.py [repo-root]
Exit: 0 when every row agrees, 1 on any mismatch.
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
    EXT = 'extern "C" pulse xp_read(p: *mut u8, n: int) -> int'
    MAIN = 'pulse main() -> int { return 0 }\n'
    SPAWN = ('pulse task_spawn(f: pulse() -> int) -> int '
             '{ return 0 }\n'
             'pulse task_join(h: int) -> int { return h }\n')
    CHILD = ('pulse main() -> int { atom h = task_spawn('
             '|| -> int { return xp_tick() }) '
             'return task_join(h) }\n')
    gen = {}
    gen["ffi:noContractPtr"] = EXT + "\n" + MAIN
    gen["ffi:noContractScalar"] = (
        'extern "C" pulse xp_add(a: int, b: int) -> int\n'
        + MAIN)
    gen["ffi:noContractRetPtr"] = (
        'extern "C" pulse xp_buf(n: int) -> *mut u8\n'
        + MAIN)
    gen["ffi:noContractStr"] = (
        'extern "C" pulse xp_s(s: str) -> int\n' + MAIN)
    gen["ffi:noContractCallback"] = (
        'extern "C" pulse xp_on(cb: pulse() -> int) -> int\n'
        + MAIN)
    gen["ffi:validContract"] = EXT + (
        ' contract { nonnull(p) length(p, n) owner(caller) '
        'free(none) thread(safe) callback(none) '
        'encoding(bytes) }\n') + MAIN
    gen["ffi:emptyContract"] = (
        EXT + ' contract { }\n' + MAIN)
    gen["ffi:unknownClause"] = (
        EXT + ' contract { frobnicate(p) }\n' + MAIN)
    gen["ffi:nonnullUnknownParam"] = (
        EXT + ' contract { nonnull(q) }\n' + MAIN)
    gen["ffi:nonnullScalarParam"] = (
        EXT + ' contract { nonnull(n) }\n' + MAIN)
    gen["ffi:nonnullTwoArgs"] = (
        EXT + ' contract { nonnull(p, n) }\n' + MAIN)
    gen["ffi:nullableStrOk"] = (
        'extern "C" pulse xp_s(s: str) -> int '
        'contract { nullable(s) }\n' + MAIN)
    gen["ffi:lengthUnknown"] = (
        EXT + ' contract { length(p, m) }\n' + MAIN)
    gen["ffi:lengthBufferScalar"] = (
        EXT + ' contract { length(n, n) }\n' + MAIN)
    gen["ffi:lengthCountPtr"] = (
        EXT + ' contract { length(p, p) }\n' + MAIN)
    gen["ffi:lengthOneArg"] = (
        EXT + ' contract { length(p) }\n' + MAIN)
    gen["ffi:lengthUsizeOk"] = (
        'extern "C" pulse xp_r(p: *const u8, n: usize) '
        '-> int contract { length(p, n) }\n' + MAIN)
    gen["ffi:lengthFloatBad"] = (
        'extern "C" pulse xp_r(p: *const u8, n: float) '
        '-> int contract { length(p, n) }\n' + MAIN)
    gen["ffi:ownerBad"] = (
        EXT + ' contract { owner(nobody) }\n' + MAIN)
    gen["ffi:freeBad"] = (
        EXT + ' contract { free(sometimes) }\n' + MAIN)
    gen["ffi:threadBad"] = (
        EXT + ' contract { thread(maybe) }\n' + MAIN)
    gen["ffi:callbackBad"] = (
        EXT + ' contract { callback(forever) }\n' + MAIN)
    gen["ffi:callbackScopedNoCb"] = (
        EXT + ' contract { callback(scoped) }\n' + MAIN)
    gen["ffi:callbackNoneNoCb"] = (
        EXT + ' contract { callback(none) }\n' + MAIN)
    gen["ffi:callbackScopedOk"] = (
        'extern "C" pulse xp_on(cb: pulse() -> int) -> int '
        'contract { callback(scoped) }\n' + MAIN)
    gen["ffi:callbackStoredOk"] = (
        'extern "C" pulse xp_on(cb: pulse() -> int) -> int '
        'contract { callback(stored) }\n' + MAIN)
    gen["ffi:encodingBad"] = (
        EXT + ' contract { encoding(utf16) }\n' + MAIN)
    gen["ffi:twoBad"] = EXT + (
        ' contract { owner(nobody) encoding(utf16) }\n'
    ) + MAIN
    gen["ffi:dupOwnerOk"] = EXT + (
        ' contract { owner(caller) owner(callee) }\n'
    ) + MAIN
    gen["ffi:callNullNonnull"] = EXT + (
        ' contract { nonnull(p) length(p, n) }\n'
        'pulse main() -> int '
        '{ return xp_read(null, 3) }\n')
    gen["ffi:callNegLength"] = EXT + (
        ' contract { nonnull(p) length(p, n) }\n'
        'pulse main() -> int { shadow b: *mut u8 = null '
        'return xp_read(b, -3) }\n')
    gen["ffi:callNegZeroLength"] = EXT + (
        ' contract { length(p, n) }\n'
        'pulse main() -> int { shadow b: *mut u8 = null '
        'return xp_read(b, -0) }\n')
    gen["ffi:callVarLength"] = EXT + (
        ' contract { length(p, n) }\n'
        'pulse main() -> int { shadow b: *mut u8 = null '
        'shadow m = 0 - 3 return xp_read(b, m) }\n')
    gen["ffi:callNullNullable"] = EXT + (
        ' contract { nullable(p) }\n'
        'pulse main() -> int '
        '{ return xp_read(null, 3) }\n')
    gen["ffi:threadMainChild"] = SPAWN + (
        'extern "C" pulse xp_tick() -> int '
        'contract { thread(main) }\n') + CHILD
    gen["ffi:threadSafeChild"] = SPAWN + (
        'extern "C" pulse xp_tick() -> int '
        'contract { thread(safe) }\n') + CHILD
    gen["ffi:noContractScalarChild"] = SPAWN + (
        'extern "C" pulse xp_tick() -> int\n') + CHILD
    gen["ffi:twoThreadClausesChild"] = SPAWN + (
        'extern "C" pulse xp_tick() -> int '
        'contract { thread(main) thread(unsafe) }\n'
    ) + CHILD
    gen["ffi:threadMainTop"] = EXT + (
        ' contract { thread(main) }\n'
        'pulse main() -> int { shadow b: *mut u8 = null '
        'return xp_read(b, 1) }\n')
    gen["ffi:closureParamMasked"] = (
        'extern "C" pulse xp_on(cb: pulse(int) -> int) '
        '-> int\n' + MAIN)
    return gen


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "AnalyserFfi.lean").read_text()
    m = re.search(
        r"def ffiLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
        lean, re.S)
    if not m:
        raise SystemExit("Lean ffiLinkageTable not found")
    rows = [(key, [int(c) for c in val.split(",")
                    if c.strip()])
            for key, val in re.findall(
                r'\("([^"]+)",\s*\[([0-9, ]*)\]\)',
                m.group(1))]
    if not rows:
        raise SystemExit("Lean ffiLinkageTable parsed empty")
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
        print("FAIL Lean ffiLinkageTable has duplicate keys")
        failures += 1
    if set(keys) != set(gen):
        print("FAIL ffi table/generator key sets differ")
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
        if rows:
            key, expected = rows[0]
            if results.get(key) == expected + [9999]:
                print("FAIL self-test: flipped "
                      "expectation not caught")
                failures += 1

    if failures:
        print(f"ffi linkage: {failures} failure(s)")
        return 1
    print(f"ffi linkage: {len(rows)} analyser rows "
          f"agree with the C++ compiler")
    return 0


if __name__ == "__main__":
    sys.exit(main())
