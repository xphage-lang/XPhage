# xpcompiler parity plan

Goal: xpcompiler does everything the current (C++) compiler
does, at production grade, so stage 2 can replace it. This file
is the honest scoreboard: what is verified today, what is next,
in dependency order. A row moves to "done" only when a test
proves it -- never on a claim.

## Verified today (stage 0 builds xpcompiler, xpcompiler checks)

- Front-end test suite (`bootstrap/tests/front_end_test.xp0`)
  passes under the stage-0 compiler.
- xpcompiler checks all 9 shipped examples clean.
- xpcompiler checks every stdlib module (`library/*/*.xh`,
  28 modules) clean.
- xpcompiler checks its own source (all `bootstrap/compiler/**`
  modules, driver and tests, as one multi-file program) clean.
  That is front-end self-hosting evidence, not stage 2: it does
  not yet emit code for itself.

Grammar covered: pulses (generic, declared-only, extern),
forges/enums (generic), nexus/impl, implicit-main top-level
statements, atom/shadow/flux, if/elif/else, while, for/range
(`..`, `..=`), probe/diverge (bindings, break/continue/return
arms), closures, spawn literals (struct/Vec/Map/Set, nested
generics `Vec<Vec<int>>`), tuple literals, index, field, `::`
paths, generic calls, `?` try, bitwise/shift, numeric suffixes
(`0u8`), f-strings, `~link` with real stdlib name loading
(transitive), multi-file programs.

Diagnostics: XP1002/XP1003/XP1005/XP1006 parse, XP2001
unresolved, XP3001-XP3006 type/immutability, XP4001 unused
binding (warning, never fails the build).

## Next phases, in order

1. **Ownership checking** (`xpcompiler_borrowck`): move/borrow
   rules without lifetime syntax, matching stage-0 diagnostics.
   Gate: compile-fail corpus agrees with stage 0.
2. **Full type inference** (`xpcompiler_infer`,
   `xpcompiler_trait_selection`): generic instantiation,
   nexus resolution, method calls. Gate: stdlib checks with
   inferred types, not just names.
3. **MIR building + dataflow** (`xpcompiler_mir_build`,
   `xpcompiler_mir_dataflow`): real CFG per pulse, not counts.
4. **Codegen** (`xpcompiler_codegen_lysogen` first -- own
   backend, no LLVM dependency -- then LLVM): emit object code
   for the checked program. Gate: examples compile to binaries
   that run with the same output as stage 0.
5. **Driver parity**: `build`, `--backend=`, `--target=`,
   `--emit=`, `fmt`, `doc`, `lsp`, `repl`, `split`, `--explain`,
   `--libs`, `--version` -- same flags, same output shape.
6. **Stage 2**: xpcompiler compiles xpcompiler; the stage-2
   binary passes the same front-end tests and checks the same
   corpus. Only then does it replace the C++ compiler.

## Stdlib feedback loop

Building xpcompiler exercises the stdlib like a real compiler.
Gaps are fixed in the stdlib, not worked around here:
`str_line_at`/`str_col_at`/`str_line_text`, `hash_combine`/
`int_hash`, `vec_truncate_to`/`vec_fill_to`, and identifier
scanning (`str_take_ident`/`str_ident_end`/
`str_is_ident_start_byte`/`str_is_ident_byte`) for the `~link`
loader.
