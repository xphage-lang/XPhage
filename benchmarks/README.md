# XPhage benchmarks

Measured performance of the XPhage backends against equivalent
C (and Rust, when `rustc` is available). Numbers live in
[RESULTS.md](RESULTS.md) and are regenerated, never edited by
hand:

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
| `http_throughput` | 2000 keep-alive requests on one loopback connection (XPhage only) |

Each program prints a checksum; the runner refuses to report a
row where variants disagree. The C programs are the direct
equivalents (the Map baseline is a small open-addressing hash
table, since C has no standard hash map; the string baseline
appends with amortized realloc, which is what a C programmer
would write — XPhage `s = s + "x"` copies, and the gap shows).

## Reading the numbers honestly

- The transpiler and XIL backends generate C++ and pass `-O3`
  to the C++ compiler, so they are expected to be close to C on
  scalar code; where they are not, that is a codegen gap worth
  fixing, and RESULTS.md is the evidence.
- `Map` on the C++ backends is an ordered map (iteration and
  ordering semantics are sorted), so `map_ops` is not an
  apples-to-apples hash-table comparison there.
- xil-native has no optimization pass yet; its numbers are the
  unoptimized baseline.
- Rust numbers appear only when `rustc` was actually present
  for the run. Absence is stated, never estimated.
