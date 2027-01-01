# XPhage examples

Small, runnable programs against the current compiler. Every
file here is verified by `scripts/check_examples.sh`; if an
example stops compiling, that check fails.

Run one from the repository root:

```sh
xphage examples/01_hello.xp
```

| File | Shows |
| --- | --- |
| `01_hello.xp` | `beam`, implicit main, a first `pulse` |
| `02_basics.xp` | `atom` / `shadow`, recursion, loops, f-strings |
| `03_forge_enums.xp` | `forge` + `spawn`, enums, `probe` / `diverge`, `Result` |
| `04_collections.xp` | `Vec` / `Map` / `Set`, `algo_sort` |
| `05_tasks.xp` | Echo tasks: `task_spawn` / `task_join`, parallel map |
| `06_crypt.xp` | SHA-256 / SHA3, AES-GCM with AAD, password hashing |
| `07_agent.xp` | Capability tokens, schema-typed tools, budget, trace |
| `08_json.xp` | JSON parse, navigate, build, stringify |
| `09_toml_semver.xp` | TOML manifest parse, SemVer constraint check |
| `10_numeric_types.xp` | decimal exact base-10, bigint, SIMD lane vectors |

Larger, multi-file programs live in [`../samples/`](../samples/).
