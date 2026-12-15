#!/usr/bin/env python3
"""Frontend fuzz campaign (Lysogen Phase 7).

Mutates seed programs from tests/golden/ and feeds them to an
ASan/UBSan-built compiler (built by run_fuzz.sh). The compiler
must never crash, hang, or trip a sanitizer on malformed input:
a clean diagnostic (any non-zero exit) is a pass; a signal, a
timeout, or sanitizer output is a failure and the mutated input
is saved under tests/fuzz/crashes/ for reproduction.

This is a mutation fuzzer in the spirit of libFuzzer's
structure-aware mutators, kept dependency-free (Python stdlib)
so it runs anywhere the compiler builds. It is not
coverage-guided; the seed corpus (the whole golden suite) is
what gives it reach into lexer/parser/sema/codegen paths.

Modes rotate per iteration so different compiler stages are
exercised: AST dump (lexer/parser), IR emit (sema + lowering),
C++ emit (transpiler), the Lysogen reports (ownership/layout
analysis), and a full Lysogen native build (codegen + linker).
"""

import argparse
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))

KEYWORDS = [
    "pulse", "shadow", "probe", "diverge", "capsule", "spawn",
    "own", "ref", "mut_ref", "forge", "nexus", "realm", "echo",
    "extern", "unsafe", "while", "if", "else", "return", "beam",
    "Vec<int>", "Map<str, int>", "->", "=>", "{", "}", "(", ")",
    "[", "]", ";", ",", ".", ":", "=", "==", "!=", "&&", "||",
    "+", "-", "*", "/", "%", "<", ">", "0", "1", "-1",
    "9223372036854775807", '"str"', "'c'", "true", "false", "_",
    "main", "len", "push", "get", "reserve",
]

MODES = [
    ["--emit=ast"],
    ["--emit=ir"],
    ["--emit=cpp"],
    ["--layout-report"],
    ["--allocation-report"],
    ["--unsafe-report"],
    ["build", "--backend=lysogen"],
    ["build", "--backend=xil", "--emit=ir"],
]


def load_seeds():
    seeds = []
    golden = os.path.join(ROOT, "tests", "golden")
    for dirpath, _dirs, files in os.walk(golden):
        for name in sorted(files):
            if not name.endswith(".xp"):
                continue
            path = os.path.join(dirpath, name)
            try:
                with open(path, "rb") as fh:
                    data = fh.read()
            except OSError:
                continue
            if 0 < len(data) <= 16384:
                seeds.append((path, data))
    return seeds


def mutate(rng, data):
    """One to four stacked mutations; returns bytes."""
    text = data.decode("utf-8", "replace")
    for _ in range(rng.randint(1, 4)):
        if not text:
            text = rng.choice(KEYWORDS)
            continue
        kind = rng.randrange(8)
        pos = rng.randrange(len(text) + 1)
        if kind == 0:  # insert keyword/token
            text = text[:pos] + " " + rng.choice(KEYWORDS) + " " + text[pos:]
        elif kind == 1:  # delete a span
            end = min(len(text), pos + rng.randint(1, 40))
            text = text[:pos] + text[end:]
        elif kind == 2:  # duplicate a span elsewhere
            end = min(len(text), pos + rng.randint(1, 80))
            at = rng.randrange(len(text) + 1)
            text = text[:at] + text[pos:end] + text[at:]
        elif kind == 3:  # truncate
            text = text[:pos]
        elif kind == 4:  # flip a byte
            if pos < len(text):
                ch = chr(rng.randrange(32, 127))
                text = text[:pos] + ch + text[pos + 1:]
        elif kind == 5:  # swap two spans
            if len(text) > 4:
                a = rng.randrange(len(text) - 2)
                b = rng.randrange(len(text) - 2)
                la = rng.randint(1, min(30, len(text) - a))
                lb = rng.randint(1, min(30, len(text) - b))
                text = (text[:a] + text[b:b + lb] + text[a + la:b]
                        + text[a:a + la] + text[b + lb:]) if a < b else text
        elif kind == 6:  # repeat a line many times (nesting/depth)
            lines = text.split("\n")
            if lines:
                line = rng.choice(lines)
                at = rng.randrange(len(lines) + 1)
                lines[at:at] = [line] * rng.randint(2, 30)
                text = "\n".join(lines)
        else:  # deep nesting injection
            depth = rng.randint(5, 200)
            opener = rng.choice(["(", "{", "[", "capsule { ", "if true { "])
            text = text[:pos] + opener * depth + text[pos:]
    return text.encode("utf-8", "replace")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--iterations", type=int, default=300)
    ap.add_argument("--seed", type=int, default=20261216)
    ap.add_argument("--compiler", default=os.path.join(
        ROOT, "build", "fuzz", "xphage"))
    ap.add_argument("--timeout", type=float, default=10.0)
    args = ap.parse_args()

    if not os.path.isfile(args.compiler):
        print(f"fuzz: compiler not found: {args.compiler} "
              "(run via tests/fuzz/run_fuzz.sh)", file=sys.stderr)
        return 2
    seeds = load_seeds()
    if not seeds:
        print("fuzz: no seed programs under tests/golden/", file=sys.stderr)
        return 2

    rng = random.Random(args.seed)
    env = dict(os.environ)
    env["XPHAGE_HOME"] = ROOT
    # LeakSanitizer off: this campaign hunts crashes/UB in the
    # frontend, and the compiler's arena-style allocations are
    # intentionally not all freed at exit. ASan memory errors
    # and UBSan reports still fail the run.
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=1"
    env["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1"

    crash_dir = os.path.join(ROOT, "tests", "fuzz", "crashes")
    failures = 0
    with tempfile.TemporaryDirectory(prefix="xphage-fuzz-") as td:
        src = os.path.join(td, "fuzz.xp")
        out = os.path.join(td, "fuzz_out")
        for i in range(args.iterations):
            seed_path, seed_data = seeds[rng.randrange(len(seeds))]
            data = mutate(rng, seed_data)
            with open(src, "wb") as fh:
                fh.write(data)
            mode = MODES[i % len(MODES)]
            cmd = [args.compiler] + mode
            if mode[0] == "build":
                cmd += ["-o", out]
            cmd.append(src)
            try:
                proc = subprocess.run(
                    cmd, capture_output=True, timeout=args.timeout,
                    env=env, cwd=td)
            except subprocess.TimeoutExpired:
                proc = None
            problem = None
            if proc is None:
                problem = f"timeout after {args.timeout}s"
            elif proc.returncode < 0:
                problem = f"killed by signal {-proc.returncode}"
            else:
                blob = (proc.stdout + proc.stderr).decode(
                    "utf-8", "replace")
                for marker in ("AddressSanitizer", "runtime error:",
                               "UndefinedBehaviorSanitizer",
                               "SEGV on unknown", "bus error"):
                    if marker in blob:
                        problem = f"sanitizer report ({marker})"
                        break
            if problem:
                failures += 1
                os.makedirs(crash_dir, exist_ok=True)
                repro = os.path.join(
                    crash_dir, f"crash-{args.seed}-{i}.xp")
                with open(repro, "wb") as fh:
                    fh.write(data)
                print(f"fuzz FAILURE iter {i}: {problem}; "
                      f"mode={' '.join(mode)} seed={seed_path} "
                      f"repro={repro}", file=sys.stderr)
                if proc is not None:
                    tail = (proc.stdout + proc.stderr).decode(
                        "utf-8", "replace")[-2000:]
                    print(tail, file=sys.stderr)
    if failures:
        print(f"fuzz: {failures}/{args.iterations} FAILURES "
              f"(seed {args.seed})")
        return 1
    print(f"fuzz: {args.iterations} mutated programs, "
          f"{len(seeds)} seeds, no crash/timeout/sanitizer report "
          f"(seed {args.seed})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
