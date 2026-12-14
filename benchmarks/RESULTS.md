# XPhage benchmark results

- Date: 2026-12-14
- Machine: x86_64, 4 CPUs, Linux 7.0.0-56-generic
- CPU: AMD EPYC 9D25 126-Core Processor
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0 (`cc -O2`)
- Rust: rustc 1.100.1 (20ddd0171 2026-11-25) (`rustc -O`)
- Kotlin: info: kotlinc-jvm 2.2.20 (JRE 17.0.21.1+2) (`kotlinc -include-runtime`, openjdk version "17.0.21.1" 2026-11-17; JVM startup is included in every Kotlin wall time)
- Method: each variant built once, run 5 times, median wall time reported; every variant must print the identical checksum or the row is marked as disagreeing.
- XPhage variants use `-O3` where the backend takes it (transpiler/XIL pass -O3 to the C++ compiler, LLVM uses opt level 3); Lysogen has no optimization flag.

| Benchmark | xphage-transpiler | xphage-xil | xphage-lysogen | xphage-llvm | c | rust | kotlin | Checksum |
|---|---|---|---|---|---|---|---|---|
| fib | 8 ms | 8 ms | 25 ms | 12 ms | 6 ms | 12 ms | 78 ms | 2178309 |
| loop_sum | 149 ms | 149 ms | 271 ms | 160 ms | 148 ms | 152 ms | 322 ms | 299999995 |
| vec_push | 53 ms | 48 ms | 249 ms | 68 ms | 50 ms | 54 ms | 2712 ms | 119999880 |
| map_ops | 113 ms | 124 ms | 155 ms | 151 ms | 41 ms | 98 ms | 401 ms | 4999970 |
| string_build | 12 ms | 11 ms | 16 ms | 14 ms | 2 ms | 4 ms | 1455 ms | 2000000 |
| big_program | 95 ms | 105 ms | 245 ms | 152 ms | — | — | 311 ms | records=300000 grand=150092422 report_len=656 checksum=-5320308492902866180 |

## HTTP keep-alive throughput (XPhage only)

- xphage-transpiler: 311 ms for 2000 requests (6428 req/s), checksum 22000
- xphage-xil: 162 ms for 2000 requests (12311 req/s), checksum 22000
- xphage-lysogen: 336 ms for 2000 requests (5947 req/s), checksum 22000
- xphage-llvm: 427 ms for 2000 requests (4687 req/s), checksum 22000

Notes: loopback only, one connection, server and client in one process (server on its own task). This measures the keep-alive framing path, not network throughput.
