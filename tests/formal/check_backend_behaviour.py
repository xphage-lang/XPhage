#!/usr/bin/env python3
"""Behavioural refinement check: C++ backends vs Lean model.

The front-end checks pin lexer, parser, analyser and
diagnostic emission.  This check pins the back end: a fixed
five-program corpus with expected observable behaviour
(stdout, exit code) pinned in Lean as backendCorpusSources /
backendCorpusExpected, compiled and run on every backend the
built compiler offers — transpiler, XIL and Lysogen native —
and required to agree with the pin and with each other.

Corpus: precedence arithmetic, while-loop sum, if/else
function, recursive fib(10), string beam with non-zero exit.

Honest scope: a corpus differential, not a proof over all
programs.  The LLVM backend is not exercised here (it needs
the LLVM build); aggregates, ownership-heavy and concurrent
programs are covered by the golden suite and core_spec's
random differential, not by this pin.

Usage: python3 tests/formal/check_backend_behaviour.py [repo-root]
Needs build/std/xphage (make check-formal builds it first).
Exit: 0 when every backend agrees, 1 on any mismatch,
2 when the compiler binary is missing.
"""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]
BACKENDS = ["transpiler", "xil", "lysogen"]

CORPUS = [('pulse main() -> int {\n  shadow x = 1 + 2 * 3;\n  beam x;\n  return 0;\n}\n', '7\n', 0), ('pulse main() -> int {\n  shadow i = 0;\n  shadow s = 0;\n  while i < 5 {\n    i = i + 1;\n    s = s + i;\n  }\n  beam s;\n  return 0;\n}\n', '15\n', 0), ('pulse f(a: int) -> int {\n  if a > 0 {\n    return a;\n  } else {\n    return 0 - a;\n  }\n}\npulse main() -> int {\n  beam f(0 - 3);\n  return 0;\n}\n', '3\n', 0), ('pulse fib(n: int) -> int {\n  if n < 2 {\n    return n;\n  }\n  return fib(n - 1) + fib(n - 2);\n}\npulse main() -> int {\n  beam fib(10);\n  return 0;\n}\n', '55\n', 0), ('pulse main() -> int {\n  beam "hi";\n  return 3;\n}\n', 'hi\n', 3)]


def main() -> int:
    xphage = ROOT / "build/std/xphage"
    if not xphage.exists():
        print("backend behaviour check: build/std/xphage missing; "
              "build first (make LLVM=0 all)")
        return 2
    env = dict(os.environ, XPHAGE_HOME=str(ROOT))
    failures = 0
    with tempfile.TemporaryDirectory() as tmp:
        for idx, (source, want_out, want_code) in enumerate(CORPUS):
            path = Path(tmp) / f"p{idx}.xp"
            path.write_text(source)
            for backend in BACKENDS:
                out = Path(tmp) / f"p{idx}_{backend}"
                build = subprocess.run(
                    [str(xphage), "build", f"--backend={backend}",
                     "-o", str(out), str(path)],
                    capture_output=True, text=True,
                    env=env, cwd=ROOT,
                )
                if build.returncode != 0:
                    failures += 1
                    print(f"FAIL backend corpus {idx} {backend}: build")
                    print((build.stdout + build.stderr)[-1000:])
                    continue
                run = subprocess.run(
                    [str(out)], capture_output=True, text=True)
                if (run.stdout, run.returncode) == (want_out, want_code):
                    print(f"ok   backend corpus {idx} {backend}")
                else:
                    failures += 1
                    print(f"FAIL backend corpus {idx} {backend}: "
                          f"expected {(want_out, want_code)!r} "
                          f"got {(run.stdout, run.returncode)!r}")
    if failures:
        print(f"\nBACKEND BEHAVIOUR CHECK FAILED: {failures} runs")
        return 1
    print(
        f"\nbackend behaviour check: {len(BACKENDS)} backends agree "
        f"with the modelled corpus on {len(CORPUS)} programs"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
