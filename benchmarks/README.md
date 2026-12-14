# XPhage benchmarks

Measured performance of the XPhage backends against equivalent
C, Rust and Kotlin (JVM) programs. Numbers live in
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
| `big_program` | Log analytics over 300k generated records: forge records in a Vec, per-category Map aggregation, word-frequency counting, sorted-key report building (XPhage + Kotlin twins) |
| `http_throughput` | 2000 keep-alive requests on one loopback connection (XPhage only) |

Each program prints a checksum; the runner refuses to report a
row where variants disagree. Kotlin variants (`.kt`) build with
`kotlinc -include-runtime` and run on the JVM when both are
installed; their wall times include JVM startup, which the
results header states. The Kotlin programs use `Long` (XPhage
`int` is 64-bit), `ArrayList`/`HashMap`, and the direct
`s = s + "x"` string equivalent. The C and Rust programs are the
direct equivalents (the C Map baseline is a small
open-addressing hash table, since C has no standard hash map,
and the Rust baseline uses `HashMap`; the C string baseline
appends with amortized realloc and Rust `s = s + "x"` moves
and appends in place — XPhage `s = s + "x"` copies the whole
string each time, and the gap shows).

## Reading the numbers honestly

- On scalar code (`fib`, `loop_sum`) the optimized XPhage
  backends are in the same range as C and Rust. The transpiler
  and XIL backends generate C++ and pass `-O3` to the C++
  compiler, so that is expected; where a backend is not close,
  that is a codegen gap worth fixing, and RESULTS.md is the
  evidence.
- `Map` on the C++ backends is an ordered map (iteration and
  ordering semantics are sorted), while the Rust baseline is a
  `HashMap` and the C baseline is a hand-written hash table, so
  `map_ops` is not an apples-to-apples hash-table comparison
  there — it measures what each language's default map costs.
- `string_build` is the largest gap: XPhage string append
  copies, so building by repeated `s = s + "x"` is quadratic,
  while C and Rust append amortized. That is a real,
  documented gap, not a benchmark artifact.
- xil-native has no optimization pass yet; its numbers are the
  unoptimized baseline.
- Rust numbers appear only when `rustc` was actually present
  for the run, with its version recorded in RESULTS.md.
  Absence is stated, never estimated.
