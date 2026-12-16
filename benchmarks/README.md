# XPhage benchmarks

Measured performance of the XPhage backends against equivalent
C, C++, Rust and Kotlin (JVM) programs. Numbers live in
[RESULTS.md](RESULTS.md) and are regenerated, never edited by
hand; the committed results include the Rust column, measured
with the `rustc` version recorded in that file:

```
make && make LLVM=1 LLVM_ROOT=/path/to/llvm   # both compilers
python3 benchmarks/run_benchmarks.py --runs 5 --out benchmarks/RESULTS.md
```

## Suite

| Program | What it measures |
|---|---|
| `fib` | Recursive function calls, `fib(32)` |
| `loop_sum` | 100M-iteration integer loop with modulo |
| `vec_push` | 20 rounds of 1M `Vec` pushes + indexed sum |
| `map_ops` | 10 rounds of 100k `Map` inserts + lookups |
| `string_build` | 200 rounds of building a 10k string by append |
| `big_program` | Log analytics over 300k generated records: forge records in a Vec, per-category Map aggregation, word-frequency counting, sorted-key report building (XPhage + C++ + Kotlin twins) |
| `http_throughput` | 2000 keep-alive requests on one loopback connection (XPhage only) |
| `probe_dispatch` | 20M probe dispatches hitting the last of 16 literal arms; the PGO benchmark (`--pgo-generate`/`--pgo-use` sorts the hot arm first) |
| `capsule_loop` | 2000 rounds of a 200-element `Vec<str>` inside an explicit `capsule` (arena bulk release per round) |
| `capsule_loop_auto` | Same workload with no explicit capsule: automatic capsule placement (bounded region inference) vs `--no-auto-capsule` heap baseline |
| `world_churn` | Generational-handle world slot table churn (add/get/remove over a large entity set) |
| `layout_soa` | Struct-of-arrays layout / bounds-check-elimination workload |
| `event_dispatch` | 2M synchronous `emit` dispatches to one `absorb` handler incrementing a flux counter |

The Lysogen-deepening programs (`capsule_loop*`, `world_churn`,
`layout_soa`, `probe_dispatch` PGO legs) are XPhage-only: no
C/Rust twin exists, so RESULTS.md reports them per backend
without a cross-language claim. The PGO section reports the
training run's wall time as instrumentation overhead next to
the un-guided and guided times.

Each program prints a checksum; the runner refuses to report a
row where variants disagree. Kotlin variants (`.kt`) build with
`kotlinc -include-runtime` and run on the JVM when both are
installed; their wall times include JVM startup, which the
results header states. The Kotlin programs use `Long` (XPhage
`int` is 64-bit), `ArrayList`/`HashMap`, and the direct
`s = s + "x"` string equivalent. The C, C++ and Rust programs are
the direct equivalents (the C Map baseline is a small
open-addressing hash table, since C has no standard hash map;
the C++ baseline uses `std::vector` / `std::unordered_map` /
`std::string`, and the Rust baseline uses `HashMap`; the C
string baseline appends with amortized realloc, C++
`s += "x"` appends in place when capacity allows (the direct
equivalent of XPhage's capacity-reusing `s = s + "x"`), and
Rust `s = s + "x"` moves and appends in place).

## Reading the numbers honestly

- On scalar code (`fib`, `loop_sum`) the optimized XPhage
  backends are in the same range as C and Rust. The transpiler
  and XIL backends generate C++ and pass `-O3` to the C++
  compiler, so that is expected; where a backend is not close,
  that is a codegen gap worth fixing, and RESULTS.md is the
  evidence.
- XPhage `Map` preserves insertion order for enumeration on
  every backend; the Rust `HashMap`, C++ `std::unordered_map`
  and the C hand-written hash table do not, so `map_ops` is not
  an apples-to-apples hash-table comparison — it measures what
  each language's default map costs, insertion-order bookkeeping
  included on the XPhage side.
- `vec_push`: the C++ `std::vector` twin is dominated by
  allocator/page-fault cost as the vector grows to 8 MiB and is
  freed each round (measured: most of its wall time is kernel
  time; `reserve()` would be a different program and is not
  used). The XPhage/C/Rust vectors reuse or realloc-grow their
  storage without that cost on this machine.
- `string_build`: XPhage string append is amortized (capacity
  reuse on `s = s + "x"`), like C/C++/Rust; the remaining gap in
  RESULTS.md is per-append overhead, not quadratic copying.
- Lysogen has no optimization flag; since v0.3.2 it does have
  linear-scan register allocation (callee-saved write-through
  cache), proof-based bounds-check elimination with summary
  survival and counted-loop propagation, and automatic capsule
  placement. Its numbers are the native backend as shipped,
  not an `-O` level.
- Rust numbers appear only when `rustc` was actually present
  for the run, with its version recorded in RESULTS.md.
  Absence is stated, never estimated.
