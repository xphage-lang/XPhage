# XPhage benchmark results

- Date: 2026-12-14
- Machine: x86_64, 4 CPUs, Linux 7.0.0-56-generic
- CPU: AMD EPYC 9D25 126-Core Processor
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0 (`cc -O2`)
- C++ compiler: c++ (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0 (`c++ -O2 -std=c++17`)
- Rust: rustc 1.100.1 (20ddd0171 2026-11-25) (`rustc -O`)
- Kotlin: info: kotlinc-jvm 2.2.20 (JRE 21.0.13.1+2-LTS) (`kotlinc -include-runtime`, openjdk version "21.0.13.1" 2026-11-17 LTS; JVM startup is included in every Kotlin wall time)
- Method: each variant built once, run 5 times, median wall time reported; every variant must print the identical checksum or the row is marked as disagreeing.
- XPhage variants use `-O3` where the backend takes it (transpiler/XIL pass -O3 to the C++ compiler, LLVM uses opt level 3); Lysogen has no optimization flag.

| Benchmark | xphage-transpiler | xphage-xil | xphage-lysogen | xphage-llvm | c | cpp | rust | kotlin | Checksum |
|---|---|---|---|---|---|---|---|---|---|
| fib | 8 ms | 8 ms | 25 ms | 12 ms | 6 ms | 6 ms | 12 ms | 70 ms | 2178309 |
| loop_sum | 148 ms | 150 ms | 200 ms | 157 ms | 147 ms | 147 ms | 160 ms | 219 ms | 299999995 |
| vec_push | 52 ms | 54 ms | 245 ms | 67 ms | 49 ms | 237 ms | 54 ms | 2338 ms | 119999880 |
| map_ops | 86 ms | 64 ms | 154 ms | 137 ms | 41 ms | 70 ms | 91 ms | 357 ms | 4999970 |
| string_build | 11 ms | 11 ms | 16 ms | 17 ms | 2 ms | 10 ms | 4 ms | 1250 ms | 2000000 |
| big_program | 78 ms | 94 ms | 243 ms | 152 ms | — | 71 ms | — | 290 ms | records=300000 grand=150092422 report_len=656 checksum=-5320308492902866180 |

## HTTP keep-alive throughput (XPhage only)

- xphage-transpiler: 305 ms for 2000 requests (6563 req/s), checksum 22000
- xphage-xil: 173 ms for 2000 requests (11543 req/s), checksum 22000
- xphage-lysogen: 366 ms for 2000 requests (5469 req/s), checksum 22000
- xphage-llvm: 378 ms for 2000 requests (5286 req/s), checksum 22000

Notes: loopback only, one connection, server and client in one process (server on its own task). This measures the keep-alive framing path, not network throughput.
