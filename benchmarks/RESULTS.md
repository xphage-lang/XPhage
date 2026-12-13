# XPhage benchmark results

- Date: 2026-12-13
- Machine: x86_64, 4 CPUs, Linux 7.0.0-56-generic
- CPU: AMD EPYC 9D25 126-Core Processor
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0 (`cc -O2`)
- Rust: rustc 1.100.1 (20ddd0171 2026-11-25) (`rustc -O`)
- Method: each variant built once, run 5 times, median wall time reported; every variant must print the identical checksum or the row is marked as disagreeing.
- XPhage variants use `-O3` where the backend takes it (transpiler/XIL pass -O3 to the C++ compiler, LLVM uses opt level 3); xil-native has no optimization flag.

| Benchmark | xphage-transpiler | xphage-xil | xphage-native | xphage-llvm | c | rust | Checksum |
|---|---|---|---|---|---|---|---|
| fib | 8 ms | 7 ms | 25 ms | 11 ms | 6 ms | 12 ms | 2178309 |
| loop_sum | 149 ms | 150 ms | 203 ms | 31 ms | 148 ms | 166 ms | 299999995 |
| vec_push | 55 ms | 50 ms | 251 ms | 46 ms | 55 ms | 55 ms | 119999880 |
| map_ops | 162 ms | 167 ms | 186 ms | 170 ms | 43 ms | 91 ms | 4999970 |
| string_build | 12 ms | 11 ms | 15 ms | 16 ms | 2 ms | 4 ms | 2000000 |

## HTTP keep-alive throughput (XPhage only)

- xphage-transpiler: 296 ms for 2000 requests (6746 req/s), checksum 22000
- xphage-xil: 174 ms for 2000 requests (11511 req/s), checksum 22000
- xphage-native: 617 ms for 2000 requests (3241 req/s), checksum 22000
- xphage-llvm: 586 ms for 2000 requests (3411 req/s), checksum 22000

Notes: loopback only, one connection, server and client in one process (server on its own task). This measures the keep-alive framing path, not network throughput.
