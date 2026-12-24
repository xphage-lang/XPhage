#!/usr/bin/env python3
"""Behavioural refinement check: LLVM backend vs model.

The backend check pins the transpiler, XIL and Lysogen native
backends.  This check pins the LLVM backend on a seven-program
corpus (the backend five plus a Vec aggregate and a string
concatenation), expected observable behaviour (stdout, exit
code) pinned in Lean as llvmCorpusSources / llvmCorpusExpected,
and cross-checks the sibling backends on the same corpus when
the standard build is present.

Honest scope: corpus differential, not a proof over all
programs.  When no LLVM build exists the check prints a loud
SKIP and exits 0, like the Lean toolchain check in the
Makefile; it never silently passes.

Usage: python3 tests/formal/check_llvm_behaviour.py [repo-root]
Exit: 0 when LLVM (and siblings present) agree or LLVM build
absent (loud skip), 1 on any mismatch.
"""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]

CORPUS = [('pulse main() -> int {\n  shadow x = 1 + 2 * 3;\n  beam x;\n  return 0;\n}\n', '7\n', 0), ('pulse main() -> int {\n  shadow i = 0;\n  shadow s = 0;\n  while i < 5 {\n    i = i + 1;\n    s = s + i;\n  }\n  beam s;\n  return 0;\n}\n', '15\n', 0), ('pulse f(a: int) -> int {\n  if a > 0 {\n    return a;\n  } else {\n    return 0 - a;\n  }\n}\npulse main() -> int {\n  beam f(0 - 3);\n  return 0;\n}\n', '3\n', 0), ('pulse fib(n: int) -> int {\n  if n < 2 {\n    return n;\n  }\n  return fib(n - 1) + fib(n - 2);\n}\npulse main() -> int {\n  beam fib(10);\n  return 0;\n}\n', '55\n', 0), ('pulse main() -> int {\n  beam "hi";\n  return 3;\n}\n', 'hi\n', 3), ('pulse main() -> int {\n  shadow xs: Vec<int> = spawn Vec<int> {}\n  xs.push(10)\n  xs.push(32)\n  beam xs[0] + xs[1]\n  return 0\n}\n', '42\n', 0), ('pulse main() -> int {\n  shadow s = "ab"\n  beam s + "cd"\n  return 0\n}\n', 'abcd\n', 0)]


def run_backend(xphage, backend, tmp, idx, source, want_out, want_code):
    path = Path(tmp) / f"p{idx}.xp"
    path.write_text(source)
    out = Path(tmp) / f"p{idx}_{backend}"
    env = dict(os.environ, XPHAGE_HOME=str(ROOT))
    build = subprocess.run(
        [str(xphage), "build", f"--backend={backend}",
         "-o", str(out), str(path)],
        capture_output=True, text=True, env=env, cwd=ROOT,
    )
    if build.returncode != 0:
        print(f"FAIL llvm corpus {idx} {backend}: build")
        print((build.stdout + build.stderr)[-1000:])
        return 1
    run = subprocess.run([str(out)], capture_output=True, text=True)
    if (run.stdout, run.returncode) == (want_out, want_code):
        print(f"ok   llvm corpus {idx} {backend}")
        return 0
    print(f"FAIL llvm corpus {idx} {backend}: "
          f"expected {(want_out, want_code)!r} "
          f"got {(run.stdout, run.returncode)!r}")
    return 1


def main() -> int:
    llvm = ROOT / "build/llvm/xphage"
    if not llvm.exists():
        print("llvm behaviour check SKIPPED "
              "(no build/llvm/xphage; LLVM backend not checked)")
        return 0
    failures = 0
    backends = [(llvm, "llvm")]
    std = ROOT / "build/std/xphage"
    if std.exists():
        backends += [(std, b) for b in
                     ("transpiler", "xil", "lysogen")]
    else:
        print("note: build/std/xphage missing; "
              "sibling backends not cross-checked")
    with tempfile.TemporaryDirectory() as tmp:
        for idx, (source, want_out, want_code) in enumerate(CORPUS):
            for xphage, backend in backends:
                failures += run_backend(
                    xphage, backend, tmp, idx,
                    source, want_out, want_code)
    if failures:
        print(f"\nLLVM BEHAVIOUR CHECK FAILED: {failures} runs")
        return 1
    print(
        f"\nllvm behaviour check: {len(backends)} backends agree "
        f"with the modelled corpus on {len(CORPUS)} programs"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
