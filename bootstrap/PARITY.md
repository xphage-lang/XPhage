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
  30 modules) clean, with inferred types, not just names.
- xpcompiler checks its own source (all `bootstrap/compiler/**`
  modules, driver and tests, as one multi-file program) clean.
  That is front-end self-hosting evidence, not stage 2: it does
  not yet emit code for itself.
- MIR is a real CFG (`xpcompiler_mir` blocks/terminators/locals,
  `xpcompiler_mir_build` structured-flow lowering,
  `xpcompiler_mir_dataflow` reachability + liveness): dead code
  after `return` is proven unreachable and never emitted.
- Codegen (`xpcompiler_codegen_xil`, `--emit=xil`): MIR blocks
  become goto labels exactly as stage 0's XIL emitter walks its
  IR. Scalar/str/bool/float subset -- pulses, locals, globals,
  implicit main, if/while/for-range, calls, beam, f-strings,
  field access, `len()` -- plus non-generic forges (spawn
  literals with named fields, field defaults, field assignment,
  structural equality/ordering, definitions emitted in
  dependency order), non-generic enums (stage 0's tagged-union
  shape: `XpTag` + `std::variant` payload + `make_<Variant>`
  constructors, multi-field payloads as `std::tuple`) and
  probe/diverge (scrutinee evaluated once into a MIR temp,
  enum/literal/wildcard arm tests, payload bindings; MIR
  `probe`/`bind` statements, arm-test branch terminators) and
  Vec<T> containers (spawn, push/get/at/set/pop/first/last/
  remove_at/len/size/is_empty/clear/reserve, bounds-checked
  indexing and index assignment, for-in iteration over an
  iterable/index temp pair in MIR, Vec forge fields, enum
  payloads, `ref`/`mut_ref`/value parameters and returns,
  nested Vecs, copy semantics; stage 0's bounds/empty panic
  messages and exit 101 exactly, receiver evaluated once).
  F-string interpolations are parsed and emitted through the
  same expression emitter, so method calls interpolate
  correctly. Gate met for that subset: examples 01/02 and
  forge/enum/probe/Vec programs (nested forge/enum embedding,
  later-declared types, probe return/break/continue arms,
  `ref`/`mut_ref` parameters, implicit main, Vec panic paths)
  emitted, compiled with a C++ compiler and run, output,
  stderr and exit code byte-identical to stage 0.
  Unsupported constructs (generic forge/enum/pulse, nexus/impl
  declarations, `~link`, closures, Map/Set containers,
  tuple/list spawn, enum discriminants, recursive forge/enum
  definitions, other methods, unsupported types at any use
  site) fail loudly by name. Example 03 still stops at its
  `~link "core"` line (Result/Option are generic stdlib
  enums), so it is not yet a codegen gate.
- Incremental check is wired in the driver (default on,
  `--no-incremental` to bypass): results cache under a
  fingerprint of source + path + linked names + compiler
  version in `.xpcompiler-cache/` and replay diagnostics +
  summary on a hit. Measured on `library/string/string.xh`:
  0.400s cold, 0.009s cached.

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
unresolved, XP2030 atom assignment, XP2065 type mismatch,
XP4001 unused binding (warning, never fails the build).

Type inference (`xpcompiler_infer`, `xpcompiler_trait_selection`,
structured types and the declaration registry in
`xpcompiler_middle`; design record in INFERENCE.md) is in the
pipeline inside type checking: Hindley-Milner unification with
occurs check and literal-variable defaulting, generic
instantiation from explicit type arguments, the expected
return type and the arguments, expected-type propagation into
initialisers/returns/spawn fields/probe arms/closures, nexus
bound obligations (parameter bound, then impl-header
unification with nested bounds), method and associated-
function selection (inherent impl, nexus impl and defaults,
type-parameter bounds, builtin Vec/Map/Set/str tables), and
impl validation with coherence and the orphan rule. The
compile-fail corpus agrees with stage 0 code for code:
XP2002 unknown function, XP2003 not callable, XP2004 arity,
XP2012 bound not satisfied, XP2013 generic argument mismatch,
XP2015 missing method, XP2016 unknown nexus, XP2017 signature
mismatch, XP2018 extra method, XP2019 no such method/field/
variant, XP2022 duplicate impl, XP2023 orphan impl, XP2042
`?` on a non-Result/Option, XP2050 sized numeric mismatch,
XP2052 unsigned negation, XP2055 char arithmetic, XP2057/
XP2058 str methods, XP2059 indexing, XP2060 closure
parameter, XP2065 mismatched types, XP2078 iterating a
non-Vec. Known limit: declarations come from the module
being checked, so a `~link`-ed stdlib pulse's signature is
not loaded (its call returns unknown, its arguments are
checked only internally) and an obligation against a linked
nexus is deferred unless an impl in the checked module
satisfies it, because the linked module may provide the
impl; a nexus declared in the checked module is checked in
full. Parser now also keeps explicit generic call arguments,
associated (`pulse`-marked) methods, inherent and generic
impls, and char literals as their own node kind.

Ownership checking (`xpcompiler_borrowck`, place + expr +
checker modules) is in the pipeline after type checking:
value copies by default, only `own` sinks move, scalars never
move, partial places, branch/loop/probe state merging,
reassignment re-initialises. The compile-fail corpus in the
front-end tests agrees with stage 0 code for code:
XP3001 use after move, XP3002 double mutable borrow in one
call, XP3003 mutation through a read-only `ref`, XP3004 loop
move, XP3005 return `ref` to a local, XP3006 move borrowed
into `own`, XP3007 stored borrow, XP3008 invalidated borrow
or container iteration. Known limit: callee signatures are
collected from the module being checked, so an `own`
parameter of a `~link`-ed stdlib pulse is not yet a move sink;
capsule (XP3009), zone (XP3010-XP3014), task (XP3015-XP3019)
and loan-liveness (XP3020/XP3021) checks are not ported yet.

## Next phases, in order

1. **Codegen coverage** (`xpcompiler_codegen_xil` widening,
   then `xpcompiler_codegen_lysogen` -- own backend, no LLVM
   dependency -- then LLVM): Map/Set containers and their
   methods (Vec is done), closures, generic forge/enum/pulse
   (monomorphisation), nexus/impl methods, `~link` stdlib
   bodies. Gate per construct: examples using it compile to
   binaries that run with the same output as stage 0.
2. **MIR operand lowering + transforms**: expressions to
   operands/temporaries, move-path dataflow for borrowck
   XP3009-XP3021.
3. **Driver parity**: `build`, `--backend=`, `--target=`,
   `--emit=`, `fmt`, `doc`, `lsp`, `repl`, `split`, `--explain`,
   `--libs`, `--version` -- same flags, same output shape.
4. **Stage 2**: xpcompiler compiles xpcompiler; the stage-2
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
