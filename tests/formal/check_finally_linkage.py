#!/usr/bin/env python3
"""Finally linkage: Lean tables vs real C++ compiler.

The `finally` layer (XPhageCore/Finally.lean)
mechanizes the vortex/catch/finally completion
semantics — the finally block runs on fallthrough,
return, break, continue, `?` propagation and yield,
not on panic; a normally-completing finally block
preserves the pending exit and its already-computed
value; names resolve in the enclosing scope; nested
blocks run innermost first — and the XP2079 escape
scan (return/`?`/yield always escape a finally
block, break/continue only outside a loop nested in
it, a lambda/pulse/absorb boundary shields, a nested
finally block is its own check).  Sources: Java
Language Specification section 14.20.2 and ECMA-262
section 14.15 (abrupt completion; an abrupt finally
replaces the pending exit there, which XP2079 makes
unreachable here), SEI CERT ERR04-J, Pnueli, Siegel
& Singerman, TACAS 1998, for the linkage form.

Two differentials, both keyed to tables in the Lean
file so a row added on either side alone fails:

1. `finallyLinkageTable` — generated program shapes
   run through the real C++ analyser
   (sema_driver.cpp); emitted diagnostic codes, in
   order, must equal the Lean row.  The `?` rows
   carry the driver's no-stdlib codes beside XP2079
   (the driver does not merge the stdlib, so
   `Option`/`Result` are unresolved there); the
   XP2079 presence/absence is the pinned decision.
2. `finallyRunTable` — generated programs built and
   run with the real compiler (transpiler backend);
   stdout lines must equal the Lean row exactly, so
   the exit-path order the model proves is the order
   the compiler produces.

Every run self-tests the mismatch path by flipping
one expectation in memory.

Honest scope: a finite generated corpus, not all
programs; the transpiler backend only for the run
rows (XIL/Lysogen/LLVM finally lowering is
golden-tested, not differentially pinned here);
catch entry (the thrown completion) is not
exercised at runtime.  Corpus differential, not a
refinement proof; not a whole-language claim.

Usage: python3 tests/formal/check_finally_linkage.py [repo-root]
Needs build/std/xphage for the run rows
(make check-formal builds it first).
Exit: 0 when every row agrees, 1 on any mismatch,
2 when the compiler binary is missing.
"""

import glob
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2]


def sema_generators():
    """key -> source program for the sema driver."""
    MAY = ("pulse may() -> Option<int> "
           "{ return Option.Some(1) }\n")
    gen = {}
    gen["finally:plainOk"] = (
        'pulse main() { vortex { beam "t" } '
        'finally { beam "c" } }\n')
    gen["finally:bareVortexOk"] = (
        'pulse main() { vortex { beam "t" } }\n')
    gen["finally:retInTryOk"] = (
        'pulse f() -> int { vortex { return 1 } '
        'finally { beam "c" } return 0 } '
        'pulse main() { beam f() }\n')
    gen["finally:retAfterOk"] = (
        'pulse f() -> int { vortex { beam "t" } '
        'finally { beam "c" } return 3 } '
        'pulse main() { beam f() }\n')
    gen["finally:retEscapes"] = (
        'pulse main() { vortex { beam "t" } '
        'finally { return } }\n')
    gen["finally:breakEscapes"] = (
        'pulse main() { shadow i = 0 while i < 3 '
        '{ i = i + 1 vortex { beam "t" } '
        'finally { break } } }\n')
    gen["finally:continueEscapes"] = (
        'pulse main() { shadow i = 0 while i < 3 '
        '{ i = i + 1 vortex { beam "t" } '
        'finally { continue } } }\n')
    gen["finally:breakNoLoopEscapes"] = (
        'pulse main() { vortex { beam "t" } '
        'finally { break } }\n')
    gen["finally:propEscapes"] = MAY + (
        'pulse f() -> Option<int> { vortex { beam "t" } '
        'finally { atom v = may()? beam v } '
        'return Option.Some(0) } '
        'pulse main() { atom a = f() beam "done" }\n')
    gen["finally:propInTryOk"] = MAY + (
        'pulse f() -> Option<int> { '
        'vortex { atom v = may()? beam v } '
        'finally { beam "c" } return Option.Some(0) } '
        'pulse main() { atom a = f() beam "done" }\n')
    gen["finally:yieldEscapes"] = (
        'pulse main() { vortex { beam "t" } '
        'finally { yield 1 } }\n')
    gen["finally:yieldInTryOk"] = (
        'pulse main() { vortex { yield 1 } '
        'finally { beam "c" } }\n')
    gen["finally:breakInLoopInFinallyOk"] = (
        'pulse main() { vortex { beam "t" } finally '
        '{ shadow i = 0 while i < 3 { i = i + 1 '
        'if i == 2 { break } beam i } } }\n')
    gen["finally:continueInLoopInFinallyOk"] = (
        'pulse main() { vortex { beam "t" } finally '
        '{ shadow i = 0 while i < 3 { i = i + 1 '
        'if i == 2 { continue } beam i } } }\n')
    gen["finally:forBreakInFinallyOk"] = (
        'pulse main() { vortex { beam "t" } finally '
        '{ for i in 0..3 { if i == 1 { break } '
        'beam i } } }\n')
    gen["finally:retInLoopInFinallyEscapes"] = (
        'pulse f() -> int { vortex { beam "t" } finally '
        '{ shadow i = 0 while i < 3 { i = i + 1 '
        'return 1 } } return 0 } '
        'pulse main() { beam f() }\n')
    gen["finally:propInLoopInFinallyEscapes"] = MAY + (
        'pulse f() -> Option<int> { vortex { beam "t" } '
        'finally { shadow i = 0 while i < 3 '
        '{ i = i + 1 atom v = may()? beam v } } '
        'return Option.Some(0) } '
        'pulse main() { atom a = f() beam "done" }\n')
    gen["finally:retInLambdaInFinallyOk"] = (
        'pulse main() { vortex { beam "t" } finally '
        '{ atom f = || -> int { return 7 } '
        'beam f() } }\n')
    gen["finally:nestedFinallyRetOnce"] = (
        'pulse main() { vortex { beam "t" } finally '
        '{ vortex { beam "u" } finally { return } } }\n')
    gen["finally:nestedTryInFinallyRetEscapes"] = (
        'pulse f() -> int { vortex { beam "t" } finally '
        '{ vortex { return 1 } finally { beam "i" } } '
        'return 0 } pulse main() { beam f() }\n')
    gen["finally:nestedCatchInFinallyRetEscapes"] = (
        'pulse main() { vortex { beam "t" } finally '
        '{ vortex { beam "u" } catch (e) { return } } }\n')
    gen["finally:twoEscapes"] = (
        'pulse main() { vortex { beam "t" } '
        'finally { return } vortex { beam "u" } '
        'finally { return } }\n')
    gen["finally:tryLocalInvisible"] = (
        'pulse main() { vortex { shadow y = 5 beam y } '
        'finally { beam y } }\n')
    gen["finally:catchVarInvisible"] = (
        'pulse main() { vortex { beam "t" } '
        'catch (e) { beam e } finally { beam e } }\n')
    gen["finally:shadowEnclosingOk"] = (
        'pulse main() { shadow x = 1 '
        'vortex { shadow x = 2 beam x } '
        'finally { beam x } }\n')
    gen["finally:catchFinallyOk"] = (
        'pulse main() { vortex { beam "t" } '
        'catch (e) { beam e } finally { beam "c" } }\n')
    gen["finally:catchRetFinallyOk"] = (
        'pulse f() -> int { vortex { beam "t" } '
        'catch (e) { return 2 } finally { beam "c" } '
        'return 0 } pulse main() { beam f() }\n')
    gen["finally:breakInTryInLoopOk"] = (
        'pulse main() { shadow i = 0 while i < 3 '
        '{ i = i + 1 vortex { if i == 2 { break } '
        'beam i } finally { beam "c" } } }\n')
    return gen


def run_generators():
    """key -> source program built and run."""
    gen = {}
    gen["finallyRun:fallthrough"] = (
        'pulse main() { vortex { beam "try" } '
        'finally { beam "fin" } beam "after" }\n')
    gen["finallyRun:returnValueBeforeFinally"] = (
        'pulse early(n: int) -> int { shadow x = n '
        'vortex { if n > 0 { return x + 1 } '
        'beam "try-fall" } finally { x = 99 '
        'beam f"fin x={x}" } return x }\n'
        'pulse main() { beam f"early1={early(1)}" '
        'beam f"early0={early(0)}" }\n')
    gen["finallyRun:breakContinue"] = (
        'pulse main() { shadow i = 0 while i < 4 '
        '{ i = i + 1 vortex { '
        'if i == 2 { continue } '
        'if i == 4 { break } beam f"body {i}" } '
        'finally { beam f"cleanup {i}" } } '
        'beam "done" }\n')
    gen["finallyRun:propagate"] = (
        '~link "core"\n'
        'pulse may(n: int) -> Result<int, str> '
        '{ if n < 0 { return Result.Err("neg") } '
        'return Result.Ok(n * 2) }\n'
        'pulse run(n: int) -> Result<int, str> '
        '{ vortex { atom v = may(n)? '
        'beam f"ok {v}" } finally { beam "fin" } '
        'return Result.Ok(0) }\n'
        'pulse main() { atom a = run(3) '
        'atom b = run(-1) beam "done" }\n')
    gen["finallyRun:nestedReturnInnermostFirst"] = (
        'pulse f() -> int { vortex { vortex '
        '{ return 7 } finally { beam "inner" } } '
        'finally { beam "outer" } return 0 }\n'
        'pulse main() { beam f() }\n')
    gen["finallyRun:nestedFallthrough"] = (
        'pulse main() { vortex { vortex '
        '{ beam "inner try" } finally '
        '{ beam "inner fin" } beam "outer try" } '
        'finally { beam "outer fin" } }\n')
    gen["finallyRun:finallyOutsideLoopBreakOnce"] = (
        'pulse main() { shadow i = 0 vortex '
        '{ while i < 5 { i = i + 1 '
        'if i == 2 { break } beam f"body {i}" } '
        'beam "after-loop" } finally { beam "fin" } '
        'beam "done" }\n')
    gen["finallyRun:mutationPersists"] = (
        'pulse main() { shadow x = 1 '
        'vortex { beam f"try {x}" } '
        'finally { x = 42 } beam f"after {x}" }\n')
    gen["finallyRun:shadowEnclosingScope"] = (
        'pulse main() { shadow x = 1 '
        'vortex { shadow x = 2 beam f"try {x}" } '
        'finally { beam f"fin {x}" } }\n')
    gen["finallyRun:catchFinallyFallthrough"] = (
        'pulse main() { vortex { beam "try" } '
        'catch (e) { beam "catch" } '
        'finally { beam "fin" } beam "after" }\n')
    gen["finallyRun:loopInsideFinally"] = (
        'pulse main() { vortex { beam "try" } finally '
        '{ shadow i = 0 while i < 3 { i = i + 1 '
        'if i == 2 { continue } beam f"fin {i}" } } '
        'beam "after" }\n')
    return gen


def lean_table(name, row_re):
    lean = (ROOT / "tests/formal/lean/XPhageCore"
            / "Finally.lean").read_text()
    m = re.search(
        r"def " + name + r"\b.*?:=\s*\[(.*?)\n\]\n",
        lean, re.S)
    if not m:
        raise SystemExit(f"Lean {name} not found")
    rows = [(key, val) for key, val in
            re.findall(row_re, m.group(1))]
    if not rows:
        raise SystemExit(f"Lean {name} parsed empty")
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


def check_keys(label, rows, gen):
    failures = 0
    keys = [k for k, _ in rows]
    if len(keys) != len(set(keys)):
        print(f"FAIL Lean {label} has duplicate keys")
        failures += 1
    if set(keys) != set(gen):
        print(f"FAIL {label} table/generator key sets differ")
        print("  only in Lean:", sorted(set(keys) - set(gen)))
        print("  only in generator:",
              sorted(set(gen) - set(keys)))
        failures += 1
    return failures


def main() -> int:
    sema_rows = [(k, [int(c) for c in v.split(",")
                      if c.strip()])
                 for k, v in lean_table(
                     "finallyLinkageTable",
                     r'\("([^"]+)",\s*\[([0-9, ]*)\]\)')]
    run_rows = [(k, re.findall(r'"([^"]*)"', v))
                for k, v in lean_table(
                    "finallyRunTable",
                    r'\("([^"]+)",\s*\[((?:"[^"]*"(?:,\s*)?)*)\]\)')]
    sema_gen = sema_generators()
    run_gen = run_generators()
    failures = 0
    failures += check_keys("finallyLinkageTable",
                           sema_rows, sema_gen)
    failures += check_keys("finallyRunTable",
                           run_rows, run_gen)

    xphage = ROOT / "build/std/xphage"
    if not xphage.exists():
        print("finally linkage check: build/std/xphage "
              "missing; build first (make LLVM=0 all)")
        return 2

    with tempfile.TemporaryDirectory() as tmp:
        driver = build_driver(tmp)
        if driver is None:
            return 1
        results = {}
        for key, expected in sema_rows:
            if key not in sema_gen:
                continue
            got = run_row(driver, sema_gen[key])
            results[key] = got
            if got != expected:
                print(f"FAIL {key}: Lean {expected}, "
                      f"C++ analyser {got}")
                failures += 1
        if sema_rows:
            key, expected = sema_rows[0]
            if results.get(key) == expected + [9999]:
                print("FAIL self-test: flipped sema "
                      "expectation not caught")
                failures += 1

        env = dict(os.environ, XPHAGE_HOME=str(ROOT))
        run_results = {}
        for key, expected in run_rows:
            if key not in run_gen:
                continue
            src = Path(tmp) / "case.xp"
            src.write_text(run_gen[key])
            out = Path(tmp) / "case"
            build = subprocess.run(
                [str(xphage), "build",
                 "--backend=transpiler",
                 "-o", str(out), str(src)],
                capture_output=True, text=True,
                env=env, cwd=ROOT)
            if build.returncode != 0:
                print(f"FAIL {key}: compiler build")
                print((build.stdout + build.stderr)[-1000:])
                failures += 1
                continue
            run = subprocess.run([str(out)],
                                 capture_output=True,
                                 text=True)
            got = run.stdout.splitlines()
            run_results[key] = got
            if got != expected or run.returncode != 0:
                print(f"FAIL {key}: Lean {expected}, "
                      f"compiler run {got} "
                      f"(exit {run.returncode})")
                failures += 1
        if run_rows:
            key, expected = run_rows[0]
            if run_results.get(key) == expected + ["flipped"]:
                print("FAIL self-test: flipped run "
                      "expectation not caught")
                failures += 1

    if failures:
        print(f"finally linkage: {failures} failure(s)")
        return 1
    print(f"finally linkage: {len(sema_rows)} analyser "
          f"rows and {len(run_rows)} run rows agree "
          f"with the C++ compiler")
    return 0


if __name__ == "__main__":
    sys.exit(main())
