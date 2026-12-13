# XPhage benchmark results

- Date: 2026-12-13
- Machine: x86_64, 4 CPUs, Linux 7.0.0-56-generic
- CPU: AMD EPYC 9D25 126-Core Processor
- C compiler: cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0 (`cc -O2`)
- Rust: rustc not available on this machine; no Rust numbers are reported (not estimated).
- Method: each variant built once, run 5 times, median wall time reported; every variant must print the identical checksum or the row is marked as disagreeing.
- XPhage variants use `-O3` where the backend takes it (transpiler/XIL pass -O3 to the C++ compiler, LLVM uses opt level 3); xil-native has no optimization flag.

| Benchmark | xphage-transpiler | xphage-xil | xphage-native | xphage-llvm | c | Checksum |
|---|---|---|---|---|---|---|
| fib | 8 ms | 8 ms | 44 ms | 11 ms | 6 ms | 2178309 |
| loop_sum | 148 ms | 150 ms | 383 ms | 164 ms | 150 ms | 299999995 |
| vec_push | 246 ms | 66 ms | 368 ms | 148 ms | 50 ms | 119999880 |
| map_ops | 270 ms | 272 ms | 320 ms | 268 ms | 40 ms | 4999970 |
| string_build | 323 ms | 571 ms | 656 ms | 635 ms | 2 ms | 2000000 |

## HTTP keep-alive throughput (XPhage only)

- xphage-transpiler: 309 ms for 2000 requests (6468 req/s), checksum 22000
- xphage-xil: 179 ms for 2000 requests (11193 req/s), checksum 22000
- xphage-native: 447 ms for 2000 requests (4473 req/s), checksum 22000
- xphage-llvm: 519 ms for 2000 requests (3856 req/s), checksum 22000

Notes: loopback only, one connection, server and client in one process (server on its own task). This measures the keep-alive framing path, not network throughput.
