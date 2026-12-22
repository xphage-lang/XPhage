# Compiler structure

The compiler is thirteen modules under `compiler/`, in the
rustc shape: a shared foundation, a hub, and backends that
consume the hub's IR without reaching around it.

```
xphage_foundation   include/xphage/*.hpp — AST, IR, fn_type,
                    runtime, version, enum_shape (shared types)
xphage_ast          AST builder
xphage_lexer        tokens
xphage_parse        parser            -> lexer
xphage_sema         resolve / typecheck / trait / ownership /
                    summaries / capsule / loan liveness
xphage_generics     monomorphization
xphage_middle       THE HUB: typed IR (xphage/ir.hpp) +
                    IRBuilder session state + AST->IR lowering
                    + bounds-check elimination
xphage_codegen_transpiler  AST->C++ and IR->C++ (XIL emitter)
xphage_codegen_llvm        AST->LLVM IR
xphage_codegen_lysogen     IR->x86_64 / AArch64 machine code
xphage_lysogen      XCU object + linker pieces
xphage_linker       final link
xphage_interface    pipeline driver (compile, PGO, multi-file)
xphage_driver       CLI
```

## Boundaries are enforced, not conventional

- No global `include_directories` in CMake. Every module
  exposes only its own `include/` and links exactly the
  modules it uses (`PRIVATE` unless its public headers expose
  the dependency). `xphage_foundation` is the one hub header
  set every module may use.
- No relative `../` includes anywhere under `compiler/`; a
  cross-module header is reached by plain name through the
  declared dependency.
- `scripts/check_module_boundaries.sh` runs in CI and fails
  on a relative include, an undeclared cross-module include,
  or any compiler file over 3,000 lines.

Each module's internal shared state lives in a
`<module>_detail.hpp` (not installed, not public API):
`sema_detail.hpp`, `transpiler_detail.hpp`, `xil_detail.hpp`,
`lysogen_detail.hpp`, `llvm_detail.hpp`, `middle_detail.hpp`,
`interface_detail.hpp`.

## The hub

`xphage_middle` is the `rustc_middle` analogue: the typed IR
and the `IRBuilder` session/context live there, the front end
lowers into it, and the three backends consume it. A query /
incremental-compilation layer is future work; the hub shape
is fixed now so self-hosting ports module by module instead
of copying a monolith into XPhage.

## Standard library layout

The stdlib already follows the Rust layout — one directory
per module under `library/` (`core`, `io`, `math`, `string`,
`collections`, `json`, `net`, `os`, `crypt`, `task`, `gfx`,
`csv`, `regex`, `datetime`, `world`, `ffi`, `ai`, `solver`),
each declaring its public signatures in `library/<name>/<name>.xh`,
resolved by `~link "<name>"`. That structure stays as it is;
it does not need a Rust-repo-style rework. The one pressure
point is `library/net/net.xh` (~2,700 lines): when it grows
past ~3,000, split it into submodules — that needs the
`~link` resolver to accept a module directory with several
`.xh` files, a small compiler change to make at that point,
not a stdlib restructure.
