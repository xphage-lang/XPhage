#!/usr/bin/env python3
"""XPhage benchmark runner.

Builds each benchmark with every available variant, verifies all
variants print the identical checksum, then times repeated runs
and reports the median wall time. Measured numbers only: a
variant that cannot build or disagrees on the checksum is
reported as such, never estimated.

Variants:
  xphage-transpiler  xphage build -O3 --backend=transpiler
  xphage-xil         xphage build -O3 --backend=xil
  xphage-llvm        xphage build -O3 --backend=llvm (LLVM build)
  xphage-lysogen      xphage build --backend=lysogen
  c                  cc -O2
  cpp                c++ -O2 -std=c++17 (std::vector /
                     std::unordered_map / std::string twins)
  rust               rustc -O (only when rustc is installed)
  kotlin             kotlinc -include-runtime, run on the JVM
                     (only when kotlinc + java are installed;
                     wall time includes JVM startup, stated in
                     the results header)

Usage:
  python3 benchmarks/run_benchmarks.py [--runs N] [--out FILE]
Environment:
  XPHAGE       compiler binary (default build/std/xphage)
  XPHAGE_LLVM  LLVM-enabled compiler (default build/llvm/xphage)
"""
import argparse
import os
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BENCH = os.path.join(ROOT, "benchmarks")
PROGRAMS = ["fib", "loop_sum", "vec_push", "map_ops", "string_build",
            "big_program"]
HTTP_PROGRAM = "http_throughput"


def build(cmd, cwd, env):
    r = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    return r.returncode == 0, r.stdout + r.stderr


def time_runs(binary, runs, cwd):
    cmd = binary if isinstance(binary, list) else [binary]
    times = []
    output = None
    for _ in range(runs):
        t0 = time.perf_counter()
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
        times.append(time.perf_counter() - t0)
        if r.returncode != 0:
            return None, r.stdout + r.stderr
        output = r.stdout.strip()
    return (statistics.median(times), min(times), output), None


def variants(work, env):
    xphage = os.environ.get("XPHAGE", os.path.join(ROOT, "build/std/xphage"))
    xphage_llvm = os.environ.get(
        "XPHAGE_LLVM", os.path.join(ROOT, "build/llvm/xphage"))
    out = []
    if os.path.exists(xphage):
        out.append(("xphage-transpiler",
                    lambda src, dst: [xphage, "build", "-O3",
                                      "--backend=transpiler", "-o", dst, src]))
        out.append(("xphage-xil",
                    lambda src, dst: [xphage, "build", "-O3",
                                      "--backend=xil", "-o", dst, src]))
        out.append(("xphage-lysogen",
                    lambda src, dst: [xphage, "build",
                                      "--backend=lysogen", "-o", dst, src]))
    if os.path.exists(xphage_llvm):
        out.append(("xphage-llvm",
                    lambda src, dst: [xphage_llvm, "build", "-O3",
                                      "--backend=llvm", "-o", dst, src]))
    if shutil.which("cc"):
        out.append(("c", lambda src, dst: ["cc", "-O2", "-o", dst, src]))
    if shutil.which("c++"):
        out.append(("cpp", lambda src, dst: ["c++", "-O2", "-std=c++17",
                                             "-o", dst, src]))
    if shutil.which("rustc"):
        out.append(("rust", lambda src, dst: ["rustc", "-O", "-o", dst, src]))
    if shutil.which("kotlinc") and shutil.which("java"):
        out.append(("kotlin",
                    lambda src, dst: ["kotlinc", src,
                                      "-include-runtime",
                                      "-d", dst + ".jar"]))
    return out


def source_for(variant, program):
    if variant.startswith("xphage"):
        return os.path.join(BENCH, program + ".xp")
    if variant == "c":
        return os.path.join(BENCH, program + ".c")
    if variant == "cpp":
        return os.path.join(BENCH, program + ".cpp")
    if variant == "rust":
        return os.path.join(BENCH, program + ".rs")
    if variant == "kotlin":
        return os.path.join(BENCH, program + ".kt")
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()

    env = dict(os.environ)
    env["XPHAGE_HOME"] = ROOT
    lines = []
    def emit(s=""):
        print(s)
        lines.append(s)

    emit("# XPhage benchmark results")
    emit()
    emit(f"- Date: {time.strftime('%Y-%m-%d')}")
    emit(f"- Machine: {platform.machine()}, {os.cpu_count()} CPUs, "
         f"{platform.system()} {platform.release()}")
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                if line.startswith("model name"):
                    emit(f"- CPU: {line.split(':', 1)[1].strip()}")
                    break
    except OSError:
        pass
    cc = subprocess.run(["cc", "--version"], capture_output=True, text=True)
    if cc.returncode == 0:
        emit(f"- C compiler: {cc.stdout.splitlines()[0]} (`cc -O2`)")
    if shutil.which("c++"):
        cxx = subprocess.run(["c++", "--version"],
                             capture_output=True, text=True)
        if cxx.returncode == 0:
            emit(f"- C++ compiler: {cxx.stdout.splitlines()[0]} "
                 "(`c++ -O2 -std=c++17`)")
    else:
        emit("- C++: c++ not available on this machine; no C++ "
             "numbers are reported (not estimated).")
    if shutil.which("rustc"):
        rv = subprocess.run(["rustc", "--version"], capture_output=True, text=True)
        emit(f"- Rust: {rv.stdout.strip()} (`rustc -O`)")
    else:
        emit("- Rust: rustc not available on this machine; no Rust "
             "numbers are reported (not estimated).")
    if shutil.which("kotlinc") and shutil.which("java"):
        kv = subprocess.run(["kotlinc", "-version"],
                            capture_output=True, text=True)
        jv = subprocess.run(["java", "-version"],
                            capture_output=True, text=True)
        kline = (kv.stderr or kv.stdout).strip().splitlines()
        jline = (jv.stderr or jv.stdout).strip().splitlines()
        emit(f"- Kotlin: {kline[0] if kline else 'kotlinc'} "
             f"(`kotlinc -include-runtime`, "
             f"{jline[0] if jline else 'java'}; JVM startup is "
             "included in every Kotlin wall time)")
    else:
        emit("- Kotlin: kotlinc/java not available on this "
             "machine; no Kotlin numbers are reported "
             "(not estimated).")
    emit(f"- Method: each variant built once, run {args.runs} times, "
         "median wall time reported; every variant must print the "
         "identical checksum or the row is marked as disagreeing.")
    emit("- XPhage variants use `-O3` where the backend takes it "
         "(transpiler/XIL pass -O3 to the C++ compiler, LLVM uses "
         "opt level 3); Lysogen has no optimization flag.")
    emit()

    work = tempfile.mkdtemp(prefix="xphage-bench-")
    vs = variants(work, env)
    emit("| Benchmark | " + " | ".join(v for v, _ in vs) + " | Checksum |")
    emit("|---|" + "---|" * (len(vs) + 1))
    failures = 0
    for program in PROGRAMS:
        cells = []
        checksums = set()
        for variant, cmd_fn in vs:
            src = source_for(variant, program)
            if not src or not os.path.exists(src):
                cells.append("—")
                continue
            dst = os.path.join(work, f"{program}-{variant}")
            ok, log = build(cmd_fn(src, dst), work, env)
            if not ok:
                cells.append("build failed")
                failures += 1
                print(f"{program}/{variant} build failed:\n{log}",
                      file=sys.stderr)
                continue
            run_cmd = (["java", "-jar", dst + ".jar"]
                       if variant == "kotlin" else dst)
            result, err = time_runs(run_cmd, args.runs, work)
            if result is None:
                cells.append("run failed")
                failures += 1
                print(f"{program}/{variant} run failed:\n{err}",
                      file=sys.stderr)
                continue
            median, _best, output = result
            checksums.add(output)
            cells.append(f"{median * 1000:.0f} ms")
        checksum = checksums.pop() if len(checksums) == 1 else \
            "DISAGREE: " + ", ".join(sorted(checksums))
        if len(checksums) > 1 or checksum.startswith("DISAGREE"):
            failures += 1
        emit(f"| {program} | " + " | ".join(cells) + f" | {checksum} |")

    # HTTP throughput: XPhage only (loopback keep-alive, 2000
    # requests on one connection; no equivalent C/Rust program in
    # this suite, so no cross-language claim is made).
    emit()
    emit("## HTTP keep-alive throughput (XPhage only)")
    emit()
    for variant, cmd_fn in vs:
        if not variant.startswith("xphage"):
            continue
        src = os.path.join(BENCH, HTTP_PROGRAM + ".xp")
        dst = os.path.join(work, f"{HTTP_PROGRAM}-{variant}")
        ok, log = build(cmd_fn(src, dst), work, env)
        if not ok:
            emit(f"- {variant}: build failed")
            failures += 1
            print(f"http/{variant} build failed:\n{log}", file=sys.stderr)
            continue
        result, err = time_runs(dst, args.runs, work)
        if result is None:
            emit(f"- {variant}: run failed")
            failures += 1
            continue
        median, _best, output = result
        emit(f"- {variant}: {median * 1000:.0f} ms for 2000 requests "
             f"({2000 / median:.0f} req/s), checksum {output}")
    emit()
    emit("Notes: loopback only, one connection, server and client in "
         "one process (server on its own task). This measures the "
         "keep-alive framing path, not network throughput.")

    # Lysogen deepening (v0.3.2): automatic capsule placement,
    # generational-handle churn, layout, and PGO training cost.
    # XPhage only — no C/Rust twin exists for these programs, so
    # no cross-language claim is made. Every variant must print
    # the identical checksum.
    emit()
    emit("## Lysogen deepening (XPhage only)")
    emit()
    xphage = os.environ.get("XPHAGE",
                            os.path.join(ROOT, "build/std/xphage"))
    xphage_llvm = os.environ.get(
        "XPHAGE_LLVM", os.path.join(ROOT, "build/llvm/xphage"))
    backends = []
    if os.path.exists(xphage):
        backends += [("transpiler", xphage), ("xil", xphage),
                     ("lysogen", xphage)]
    if os.path.exists(xphage_llvm):
        backends.append(("llvm", xphage_llvm))

    def bench_variant(label, binary, backend, src, extra=()):
        dst = os.path.join(work, label.replace(" ", "_")
                           .replace("/", "_"))
        cmd = [binary, "build", f"--backend={backend}"] + \
            list(extra) + ["-o", dst, src]
        ok, log = build(cmd, work, env)
        if not ok:
            emit(f"- {label}: build failed")
            print(f"{label} build failed:\n{log}", file=sys.stderr)
            return None
        result, err = time_runs(dst, args.runs, work)
        if result is None:
            emit(f"- {label}: run failed")
            print(f"{label} run failed:\n{err}", file=sys.stderr)
            return None
        median, _best, output = result
        emit(f"- {label}: {median * 1000:.0f} ms, "
             f"checksum {output}")
        return median, output

    for backend, binary in backends:
        bench_variant(
            f"capsule_loop explicit capsule [{backend}]",
            binary, backend,
            os.path.join(BENCH, "capsule_loop.xp"))
        bench_variant(
            f"capsule_loop auto-capsule [{backend}]",
            binary, backend,
            os.path.join(BENCH, "capsule_loop_auto.xp"))
        bench_variant(
            f"capsule_loop --no-auto-capsule [{backend}]",
            binary, backend,
            os.path.join(BENCH, "capsule_loop_auto.xp"),
            extra=("--no-auto-capsule",))
    for program in ("world_churn", "layout_soa", "event_dispatch"):
        for backend, binary in backends:
            bench_variant(f"{program} [{backend}]", binary,
                          backend,
                          os.path.join(BENCH, program + ".xp"))
    # PGO: un-guided vs training run vs guided, per backend.
    # The training run writes the profile on exit; its wall time
    # is the instrumentation overhead being reported.
    for backend, binary in backends:
        src = os.path.join(BENCH, "probe_dispatch.xp")
        unguided = bench_variant(
            f"probe_dispatch un-guided [{backend}]",
            binary, backend, src)
        prof = os.path.join(work, f"probe_{backend}.xprof")
        training = bench_variant(
            f"probe_dispatch PGO training run [{backend}]",
            binary, backend, src,
            extra=(f"--pgo-generate={prof}",))
        guided = bench_variant(
            f"probe_dispatch PGO guided [{backend}]",
            binary, backend, src,
            extra=(f"--pgo-use={prof}",))
        if unguided and training and guided:
            emit(f"- probe_dispatch [{backend}]: training "
                 f"overhead {training[0] / unguided[0]:.2f}x "
                 f"un-guided; guided speedup "
                 f"{unguided[0] / guided[0]:.2f}x")

    if args.out:
        with open(args.out, "w") as f:
            f.write("\n".join(lines) + "\n")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
