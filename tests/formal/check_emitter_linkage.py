#!/usr/bin/env python3
"""C++ emitter linkage: Lean lowering model vs real emitter.

The abstract backend layers mechanize stack-slot and heap
machines; this check is the mechanical link to what the
transpiler actually emits for `forge`, `enum` and `Vec<T>`.
The Lean model (`BackendEmitterLink.lean`) carries the
lowering as proved ∀-theorems over the modelled shapes —
type lowering preserves field/variant names, order and
payload arity; spawn is default-construct plus assignments
in written order (later wins, other fields untouched);
`make_<Variant>` keeps tag and `std::variant` index in
agreement, the probe chain is first-match with a stopping
wildcard, and a guarded `std::get<idx>` reads back exactly
the constructed payload; Vec push/get/set/pop/len are the
bounds-checked value semantics, out-of-range exactly the
panic — plus `emitterLinkageTable`, one row per lowering
decision keyed to the exact emitted-C++ fragment that
decision produces.

For the corpus program below (forge with scalar, Vec and
nested-forge fields; enum with one-, two- and zero-payload
variants and a Vec payload; probe over both; Vec and
Vec<Vec<int>> operations) this script:

  1. requires the Lean table's key set to equal the key set
     pinned here, so a row added on either side alone
     fails;
  2. runs the real emitter (`--emit=cpp`) and requires
     every fragment present verbatim in the generated C++;
  3. builds and runs the corpus on the transpiler backend
     and requires the pinned stdout, so the fragments are
     not merely present but mean what the model says;
  4. self-tests the mismatch path: one fragment is flipped
     in memory and the comparison must report it missing,
     so the failure mode itself is exercised.

Honest scope: a finite corpus and fragment table in the
translation-validation spirit (Pnueli, Siegel &
Singerman, TACAS 1998), not a proof that the emitter
refines the model on every program (that is CompCert's
standard, Leroy, CACM 2009, and it is not met here).
Float/char/closure fields, generics, impl methods, hash
emission, Map/Set and the other backends' emitters are
outside; the limitations section stays.

Usage: python3 tests/formal/check_emitter_linkage.py [repo-root]
Needs build/std/xphage (make check-formal builds it first).
Exit: 0 when every row agrees, 1 on any mismatch,
2 when the compiler binary is missing.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

EXPECTED_KEYS = {
    "forge:struct", "forge:field", "forge:eq",
    "forge:spawn-assign", "forge:vec-field",
    "forge:nested-field",
    "enum:tag", "enum:payload", "enum:make-tag",
    "enum:make-payload", "enum:make-unit", "enum:idx",
    "enum:eq", "enum:vec-payload",
    "probe:guard", "probe:get-tuple", "probe:get-single",
    "vec:type", "vec:nested-type", "vec:push",
    "vec:get-panic", "vec:set-panic", "vec:pop-panic",
    "vec:len",
}

CORPUS = """\
forge Point { x: int  y: int }
forge Bag { items: Vec<int> }
forge Outer { inner: Point }
enum Shape { Circle(int)  Rect(int, int)  Quit }
enum Nest { Has(Vec<int>)  None }
pulse area(s: Shape) -> int {
    shadow r = 0
    probe s {
        diverge Shape.Circle(rad) -> { r = rad * rad }
        diverge Shape.Rect(w, h) -> { r = w * h }
        diverge Shape.Quit -> { r = 0 }
    }
    return r
}
pulse main() -> int {
    shadow p = spawn Point { x: 3, y: 4 }
    shadow b = spawn Bag { items: spawn Vec<int> {} }
    b.items.push(10)
    b.items.push(20)
    shadow o = spawn Outer { inner: p }
    shadow xs: Vec<int> = spawn Vec<int> {}
    xs.push(1)
    xs.push(2)
    xs.push(3)
    xs.set(1, 20)
    shadow rows: Vec<Vec<int>> = spawn Vec<Vec<int>> {}
    rows.push(xs)
    shadow first = rows.get(0)
    shadow n = Nest.Has(xs)
    probe n {
        diverge Nest.Has(v) -> { beam v.len() }
        diverge Nest.None -> { beam 0 }
    }
    beam p.x + p.y
    beam o.inner.x
    beam b.items.get(1)
    beam xs.get(1)
    beam xs.len()
    beam first.get(2)
    beam area(Shape.Rect(3, 5))
    beam area(Shape.Circle(4))
    beam area(Shape.Quit)
    shadow last = xs.pop()
    beam last
    beam xs.len()
    return 0
}
"""

EXPECTED_STDOUT = "3\n7\n3\n20\n20\n3\n3\n15\n16\n0\n3\n2\n"


def lean_table():
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "BackendEmitterLink.lean").read_text()
    m = re.search(r"def emitterLinkageTable\b.*?:=\s*\[(.*?)\n\]\n",
                  lean, re.S)
    if not m:
        raise SystemExit("Lean emitterLinkageTable not found")
    rows = []
    for key, frag in re.findall(
            r'\(\"([^\"]+)\",\s*\"((?:[^\"\\]|\\.)*)\"\)',
            m.group(1)):
        rows.append((key, frag.replace('\\"', '"')))
    if not rows:
        raise SystemExit("Lean emitterLinkageTable parsed empty")
    return rows


def missing_fragments(rows, cpp):
    return [key for key, frag in rows if frag not in cpp]


def main() -> int:
    xphage = ROOT / "build/std/xphage"
    if not xphage.exists():
        print("emitter linkage check: build/std/xphage missing; "
              "build first (make LLVM=0 all)")
        return 2
    rows = lean_table()
    failures = 0

    keys = [k for k, _ in rows]
    if len(keys) != len(set(keys)):
        print("FAIL Lean emitterLinkageTable has duplicate keys")
        failures += 1
    if set(keys) != EXPECTED_KEYS:
        print("FAIL table/checker key sets differ: "
              f"lean-only={sorted(set(keys) - EXPECTED_KEYS)} "
              f"checker-only={sorted(EXPECTED_KEYS - set(keys))}")
        failures += 1

    env = dict(os.environ, XPHAGE_HOME=str(ROOT))
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "corpus.xp"
        src.write_text(CORPUS)
        out = Path(tmp) / "corpus"
        emit = subprocess.run(
            [str(xphage), "build", "--backend=transpiler",
             "--emit=cpp", "-o", str(out), str(src)],
            capture_output=True, text=True, env=env, cwd=ROOT)
        if emit.returncode != 0:
            print("FAIL emitter corpus --emit=cpp")
            print((emit.stdout + emit.stderr)[-1000:])
            return 1
        cpp_path = Path(str(out) + "_gen.cpp")
        if not cpp_path.exists():
            print(f"FAIL emitted C++ not at {cpp_path}")
            return 1
        cpp = cpp_path.read_text()

        for key in missing_fragments(rows, cpp):
            frag = dict(rows)[key]
            print(f"FAIL emitter linkage {key}: "
                  f"fragment not in emitted C++: {frag!r}")
            failures += 1

        # Self-test: a flipped fragment must be caught.
        flipped = [(k, f + " /*flipped*/" if i == 0 else f)
                   for i, (k, f) in enumerate(rows)]
        if not missing_fragments(flipped, cpp):
            print("FAIL emitter linkage self-test: flipped "
                  "fragment not caught")
            failures += 1

        build = subprocess.run(
            [str(xphage), "build", "--backend=transpiler",
             "-o", str(out), str(src)],
            capture_output=True, text=True, env=env, cwd=ROOT)
        if build.returncode != 0:
            print("FAIL emitter corpus build")
            print((build.stdout + build.stderr)[-1000:])
            failures += 1
        else:
            run = subprocess.run([str(out)], capture_output=True,
                                 text=True)
            if (run.stdout, run.returncode) != (EXPECTED_STDOUT, 0):
                print("FAIL emitter corpus run: expected "
                      f"{(EXPECTED_STDOUT, 0)!r} got "
                      f"{(run.stdout, run.returncode)!r}")
                failures += 1

    if failures:
        print(f"\nEMITTER LINKAGE CHECK FAILED: {failures}")
        return 1
    print(f"emitter linkage check: {len(rows)} lowering rows "
          "agree with the real C++ emitter, corpus output exact")
    return 0


if __name__ == "__main__":
    sys.exit(main())
