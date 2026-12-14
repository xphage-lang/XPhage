# XPhage benchmark results

- Date: 2026-12-14
- Machine: x86_64, 4 CPUs, Linux 7.0.0-56-generic
- CPU: AMD EPYC 9D25 126-Core Processor
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0 (`cc -O2`)
- Rust: rustc 1.100.1 (20ddd0171 2026-11-25) (`rustc -O`)
- Kotlin: info: kotlinc-jvm 2.2.20 (JRE 21.0.13.1+2-LTS) (`kotlinc -include-runtime`, openjdk version "21.0.13.1" 2026-11-17 LTS; JVM startup is included in every Kotlin wall time)
- Method: each variant built once, run 5 times, median wall time reported; every variant must print the identical checksum or the row is marked as disagreeing.
- XPhage variants use `-O3` where the backend takes it (transpiler/XIL pass -O3 to the C++ compiler, LLVM uses opt level 3); xil-native has no optimization flag.

| Benchmark | xphage-transpiler | xphage-xil | xphage-native | xphage-llvm | c | rust | kotlin | Checksum |
|---|---|---|---|---|---|---|---|---|
| fib | 8 ms | 8 ms | 25 ms | 12 ms | 6 ms | 12 ms | 69 ms | 2178309 |
| loop_sum | 149 ms | 149 ms | 200 ms | 167 ms | 149 ms | 161 ms | 226 ms | 299999995 |
| vec_push | 53 ms | 48 ms | 249 ms | 66 ms | 50 ms | 54 ms | 2314 ms | 119999880 |
| map_ops | 200 ms | 162 ms | 183 ms | 166 ms | 42 ms | 93 ms | 332 ms | 4999970 |
| string_build | 11 ms | 11 ms | 15 ms | 14 ms | 2 ms | 4 ms | 1222 ms | 2000000 |
| big_program | 96 ms | 115 ms | 252 ms | 165 ms | — | — | 290 ms | records=300000 grand=150092422 report_len=656 checksum=-5320308492902866180 |

## HTTP keep-alive throughput (XPhage only)

- xphage-transpiler: 314 ms for 2000 requests (6366 req/s), checksum 22000
- xphage-xil: 166 ms for 2000 requests (12067 req/s), checksum 22000
- xphage-native: 344 ms for 2000 requests (5807 req/s), checksum 22000
- xphage-llvm: 389 ms for 2000 requests (5141 req/s), checksum 22000

Notes: loopback only, one connection, server and client in one process (server on its own task). This measures the keep-alive framing path, not network throughput.
