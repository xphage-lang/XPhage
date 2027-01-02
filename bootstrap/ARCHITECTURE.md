# xpcompiler architecture

xpcompiler mirrors the file structure of `rustc` — the
`compiler/rustc_*` crate layout documented in the
rustc-dev-guide — with XPhage names and XPhage's own
implementation. Structure is cloned; code is not.

## Pipeline

```
source
  -> xpcompiler_lexer        tokens
  -> xpcompiler_parse        AST            (xpcompiler_ast)
  -> xpcompiler_resolve      resolved names
  -> xpcompiler_ast_lowering HIR            (xpcompiler_hir)
  -> xpcompiler_hir_typeck   typed HIR      (xpcompiler_middle::ty,
                                             xpcompiler_infer,
                                             xpcompiler_trait_selection)
  -> xpcompiler_borrowck     ownership + capsule/zone/task/FFI/loans (XP3001-XP3021)
  -> xpcompiler_lint         warnings
  -> xpcompiler_mir_build    MIR CFG (xpcompiler_mir)
  -> xpcompiler_mir_dataflow reachability + liveness
  -> xpcompiler_monomorphize generics + nexus/impl ->
                             concrete specializations
  -> xpcompiler_codegen_xil  MIR -> goto C++ (--emit=xil)
  -> xpcompiler_codegen_llvm concrete AST -> LLVM IR text (--emit=llvm)
  -> xpcompiler_codegen_lysogen concrete AST -> x86_64 ELF object (--emit=obj)
                             or XCU object (--emit=xcu)
  -> xpcompiler_linker       XCU/ELF objects + archives -> ELF
                             executable (link; Linux Lysogen
                             build links through it, no cc)
```

`xpcompiler_interface` orchestrates the pipeline;
`xpcompiler_driver` is only the binary shell, exactly as
`rustc_driver` delegates to `rustc_interface`.

## Module map (rustc analogue)

| xpcompiler | rustc | State |
| --- | --- | --- |
| `xpcompiler_span` | `rustc_span` | implemented |
| `xpcompiler_errors` | `rustc_errors` | implemented |
| `xpcompiler_data_structures` | `rustc_data_structures` | interner, fingerprint |
| `xpcompiler_lexer` | `rustc_lexer` | implemented |
| `xpcompiler_ast` | `rustc_ast` | arena AST |
| `xpcompiler_parse` | `rustc_parse` | recursive descent, core grammar |
| `xpcompiler_resolve` | `rustc_resolve` | scopes, realm flattening to qualified names, XP2001 |
| `xpcompiler_hir` | `rustc_hir` | implemented |
| `xpcompiler_ast_lowering` | `rustc_ast_lowering` | desugaring |
| `xpcompiler_middle` | `rustc_middle` | structured types, declaration registry |
| `xpcompiler_infer` | `rustc_infer` | unification, instantiation |
| `xpcompiler_trait_selection` | `rustc_trait_selection` | obligations, method selection |
| `xpcompiler_hir_typeck` | `rustc_hir_typeck` | inference-driving checker |
| `xpcompiler_lint` | `rustc_lint` | unused-binding lint |
| `xpcompiler_borrowck` | `rustc_borrowck` | ownership, XP3001-XP3021 |
| `xpcompiler_mir` | `rustc_middle::mir` | blocks, terminators, locals |
| `xpcompiler_mir_build` | `rustc_mir_build` | structured flow -> CFG |
| `xpcompiler_mir_dataflow` | `rustc_mir_dataflow` | reachability, liveness |
| `xpcompiler_monomorphize` | `rustc_monomorphize` | demand-driven generic specialization, nexus/impl method desugaring |
| `xpcompiler_codegen_xil` | `rustc_codegen_*` | MIR -> goto C++, scalar + forge/enum/probe/generic subset |
| `xpcompiler_codegen_llvm` | `rustc_codegen_llvm` | LLVM IR text, scalar/forge/enum/container/closure/`?` subset, loud outside it |
| `xpcompiler_codegen_lysogen` | `rustc_codegen_*` (own backend) | x86_64 machine code -> ELF64/XCU object, same subset |
| `xpcompiler_linker` | `rustc_codegen_ssa` linker glue (own linker) | XCU/ELF64 relocatable + `ar` archives -> ET_EXEC ELF; Linux glibc/musl, Android, FreeBSD, NetBSD, OpenBSD; archive pulling, weak/common, copy/GOT/TLS relocations, synthesized `_start` |
| `xpcompiler_const_eval` | `rustc_const_eval` | integer folding |
| `xpcompiler_query_system` | `rustc_query_system` | dep graph, query cache |
| `xpcompiler_incremental` | `rustc_incremental` | result cache, replay on hit |
| `xpcompiler_metadata` | `rustc_metadata` | module summary format |
| `xpcompiler_target` | `rustc_target` | target specs |
| `xpcompiler_abi` | `rustc_abi` | type layout |
| `xpcompiler_session` | `rustc_session` | configuration |
| `xpcompiler_interface` | `rustc_interface` | pipeline |
| `xpcompiler_driver` | `rustc_driver` + `rustc` binary | entry point |

Planned, in rustc order, each added only with a real
implementation: `xpcompiler_expand` (macros),
`xpcompiler_hir_analysis`, `xpcompiler_pattern_analysis`,
`xpcompiler_mir_transform`,
`xpcompiler_codegen_ssa`, `xpcompiler_query_impl`,
`xpcompiler_passes`, `xpcompiler_lint_defs`.

## Query system and incremental compilation

Like rustc, compilation is demand-driven: phases ask
`xpcompiler_query_system` for results by key, dependencies are
recorded in the dep graph, and `xpcompiler_incremental`
persists check results under a fingerprint of source + path +
linked names + compiler version, replaying diagnostics and
the summary on a hit (`.xpcompiler-cache/`, `--no-incremental`
to bypass; measured 0.400s -> 0.009s rechecking
`library/string/string.xh`). Providers move behind queries
phase by phase.

## Bootstrap stages

Stage 0 (current C++ compiler) builds xpcompiler; stage 1 is
xpcompiler built by stage 0; stage 2 is xpcompiler built by
stage 1 — the self-hosting proof, as in rustc's bootstrap.

## References

- Rust Compiler Development Guide — compiler overview and
  crate structure: https://rustc-dev-guide.rust-lang.org/overview.html
- nightly-rustc crate index (crate names/layout):
  https://doc.rust-lang.org/1.101.0/nightly-rustc/index.html
- Rust Compiler Development Guide — type inference and trait
  solving: https://rustc-dev-guide.rust-lang.org/type-inference.html
  and https://rustc-dev-guide.rust-lang.org/traits/resolution.html
  (see INFERENCE.md for the design record)
