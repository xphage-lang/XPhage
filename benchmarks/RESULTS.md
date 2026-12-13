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
| fib | 10 ms | 9 ms | 45 ms | 12 ms | 6 ms | 12 ms | 2178309 |
| loop_sum | 147 ms | 155 ms | 409 ms | 150 ms | 146 ms | 163 ms | 299999995 |
| vec_push | 296 ms | 71 ms | 556 ms | 229 ms | 50 ms | 54 ms | 119999880 |
| map_ops | 269 ms | 272 ms | 330 ms | 262 ms | 41 ms | 135 ms | 4999970 |
| string_build | 400 ms | 967 ms | 911 ms | 1286 ms | 2 ms | 4 ms | 2000000 |

## HTTP keep-alive throughput (XPhage only)

- xphage-transpiler: 317 ms for 2000 requests (6315 req/s), checksum 22000
- xphage-xil: 178 ms for 2000 requests (11206 req/s), checksum 22000
- xphage-native: 448 ms for 2000 requests (4468 req/s), checksum 22000
- xphage-llvm: 514 ms for 2000 requests (3891 req/s), checksum 22000

Notes: loopback only, one connection, server and client in one process (server on its own task). This measures the keep-alive framing path, not network throughput.
