# XPhage benchmark results

- Date: 2026-12-16
- Machine: x86_64, 4 CPUs, Linux 7.0.0-57-generic
- CPU: AMD EPYC 9D25 126-Core Processor
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0 (`cc -O2`)
- C++ compiler: c++ (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0 (`c++ -O2 -std=c++17`)
- Rust: rustc 1.100.1 (20ddd0171 2026-11-25) (`rustc -O`)
- Kotlin: kotlinc/java not available on this machine; no Kotlin numbers are reported (not estimated).
- Method: each variant built once, run 5 times, median wall time reported; every variant must print the identical checksum or the row is marked as disagreeing.
- XPhage variants use `-O3` where the backend takes it (transpiler/XIL pass -O3 to the C++ compiler, LLVM uses opt level 3); Lysogen has no optimization flag.

| Benchmark | xphage-transpiler | xphage-xil | xphage-lysogen | xphage-llvm | c | cpp | rust | Checksum |
|---|---|---|---|---|---|---|---|---|
| fib | 7 ms | 7 ms | 25 ms | 11 ms | 7 ms | 6 ms | 12 ms | 2178309 |
| loop_sum | 148 ms | 156 ms | 202 ms | 163 ms | 148 ms | 148 ms | 156 ms | 299999995 |
| vec_push | 55 ms | 49 ms | 249 ms | 60 ms | 50 ms | 241 ms | 53 ms | 119999880 |
| map_ops | 116 ms | 64 ms | 133 ms | 127 ms | 40 ms | 74 ms | 89 ms | 4999970 |
| string_build | 11 ms | 11 ms | 15 ms | 14 ms | 2 ms | 10 ms | 4 ms | 2000000 |
| big_program | 77 ms | 89 ms | 283 ms | 169 ms | — | 70 ms | — | records=300000 grand=150092422 report_len=656 checksum=-5320308492902866180 |

## Region polymorphism helper loop (2026-12-17, unreleased)

`benchmarks/capsule_loop_helper.xp`: same 2000x200 Vec<str>
churn as capsule_loop, with fill/score in helper pulses.
Median of 7 runs, checksum 430000 on every variant. Before
region summaries the loop got no auto-capsule (the
`--no-auto-capsule` column); after, it does.

- helper loop auto-capsule [transpiler]: 33 ms; --no-auto-capsule: 31 ms
- helper loop auto-capsule [xil]: 18 ms; --no-auto-capsule: 19 ms
- helper loop auto-capsule [lysogen]: 18 ms; --no-auto-capsule: 31 ms
- helper loop auto-capsule [llvm]: 7 ms; --no-auto-capsule: 19 ms

## Region deepening: mutually recursive builder (2026-12-17, unreleased)

`benchmarks/recursive_builder.xp`: same 2000x200 Vec<str>
churn, aggregate built through mutually recursive
build/build2. Median of 7 runs, checksum 430000 on every
variant. Before region deepening the mutually recursive
signature converged to `Vec<str>@caller+unknown`; after
(bottom-seeded fixpoint, alias tracking, widening at the
bound) it is `Vec<str>@caller`. Runtime is unchanged
within noise — this is signature precision, not codegen:
helper loop transpiler 31.9 -> 32.1 ms, xil 18.0 -> 18.0,
lysogen 17.1 -> 17.0, llvm 6.7 -> 6.5; recursive builder
transpiler 31.7 -> 31.3 ms, xil 36.9 -> 36.8, lysogen
31.3 -> 31.5, llvm 6.8 -> 6.8.

## HTTP keep-alive throughput (XPhage only)

- xphage-transpiler: 297 ms for 2000 requests (6727 req/s), checksum 22000
- xphage-xil: 158 ms for 2000 requests (12677 req/s), checksum 22000
- xphage-lysogen: 349 ms for 2000 requests (5730 req/s), checksum 22000
- xphage-llvm: 422 ms for 2000 requests (4744 req/s), checksum 22000

Notes: loopback only, one connection, server and client in one process (server on its own task). This measures the keep-alive framing path, not network throughput.

## Lysogen deepening (XPhage only)

- capsule_loop explicit capsule [transpiler]: 32 ms, checksum 430000
- capsule_loop auto-capsule [transpiler]: 31 ms, checksum 430000
- capsule_loop --no-auto-capsule [transpiler]: 31 ms, checksum 430000
- capsule_loop explicit capsule [xil]: 19 ms, checksum 430000
- capsule_loop auto-capsule [xil]: 18 ms, checksum 430000
- capsule_loop --no-auto-capsule [xil]: 19 ms, checksum 430000
- capsule_loop explicit capsule [lysogen]: 18 ms, checksum 430000
- capsule_loop auto-capsule [lysogen]: 18 ms, checksum 430000
- capsule_loop --no-auto-capsule [lysogen]: 32 ms, checksum 430000
- capsule_loop explicit capsule [llvm]: 7 ms, checksum 430000
- capsule_loop auto-capsule [llvm]: 7 ms, checksum 430000
- capsule_loop --no-auto-capsule [llvm]: 19 ms, checksum 430000
- world_churn [transpiler]: 616 ms, checksum 160004800000
0
- world_churn [xil]: 661 ms, checksum 160004800000
0
- world_churn [lysogen]: 995 ms, checksum 160004800000
0
- world_churn [llvm]: 241 ms, checksum 160004800000
0
- layout_soa [transpiler]: 138 ms, checksum 50039
50039
- layout_soa [xil]: 125 ms, checksum 50039
50039
- layout_soa [lysogen]: 415 ms, checksum 50039
50039
- layout_soa [llvm]: 282 ms, checksum 50039
50039
- probe_dispatch un-guided [transpiler]: 143 ms, checksum 2300000000
- probe_dispatch PGO training run [transpiler]: 227 ms, checksum 2300000000
- probe_dispatch PGO guided [transpiler]: 56 ms, checksum 2300000000
- probe_dispatch [transpiler]: training overhead 1.58x un-guided; guided speedup 2.56x
- probe_dispatch un-guided [xil]: 288 ms, checksum 2300000000
- probe_dispatch PGO training run [xil]: 337 ms, checksum 2300000000
- probe_dispatch PGO guided [xil]: 166 ms, checksum 2300000000
- probe_dispatch [xil]: training overhead 1.17x un-guided; guided speedup 1.73x
- probe_dispatch un-guided [lysogen]: 188 ms, checksum 2300000000
- probe_dispatch PGO training run [lysogen]: 300 ms, checksum 2300000000
- probe_dispatch PGO guided [lysogen]: 97 ms, checksum 2300000000
- probe_dispatch [lysogen]: training overhead 1.59x un-guided; guided speedup 1.94x
- probe_dispatch un-guided [llvm]: 132 ms, checksum 2300000000
- probe_dispatch PGO training run [llvm]: 212 ms, checksum 2300000000
- probe_dispatch PGO guided [llvm]: 44 ms, checksum 2300000000
- probe_dispatch [llvm]: training overhead 1.60x un-guided; guided speedup 2.99x
