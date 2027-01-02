# xpcompiler — the XPhage bootstrap compiler

`xpcompiler` is XPhage's self-hosted compiler, written in XPhage
itself. It lives in its own `bootstrap/` folder, separate from the
current C++ compiler, and follows the file structure of `rustc`:
small single-purpose modules under `compiler/xpcompiler_*`, a thin
driver binary, and staged bootstrapping. See
[ARCHITECTURE.md](ARCHITECTURE.md) for the full module map,
pipeline, query system and planned phases.

## Modules

32 modules today: span, errors, data_structures (interner,
fingerprint), lexer, ast, parse, resolve, hir, ast_lowering,
middle (structured types, declaration registry), infer
(unification, generic instantiation), trait_selection
(nexus obligations, method selection, impl validation),
hir_typeck, borrowck (ownership),
lint, mir, mir_build, mir_dataflow, const_eval, query_system
(dep graph, query cache), incremental, monomorphize (demand-driven generic
specialization), codegen_xil, codegen_llvm (LLVM IR text),
codegen_lysogen (x86_64/AArch64 ELF/XCU object), linker (XCU/ELF
objects and archives to an ELF executable, no system
linker), metadata, target, abi,
session, interface, driver. Each maps to its rustc analogue;
later phases (expand) are added only with real implementations.
[INFERENCE.md](INFERENCE.md) is the design record for the
inference phase.

## Bootstrap stages (like rustc)

- **Stage 0** — the current released XPhage compiler (C++). It
  builds xpcompiler from this folder.
- **Stage 1** — xpcompiler built by stage 0; development and
  tests run here.
- **Stage 2** — xpcompiler built by stage 1: the self-hosting
  proof. Stage 2 must compile this same source and pass the same
  tests before xpcompiler can replace the C++ compiler.

## Build and run (stage 0)

From the repository root, with the current compiler as `xphage`,
build the xpcompiler binary from every module file in dependency
order, then the driver. The built binary checks programs
(including multi-file programs and `~link`-ed stdlib modules):

```sh
xphage build bootstrap/compiler/xpcompiler_span/span.xh \
       bootstrap/compiler/xpcompiler_errors/diagnostics.xh \
       bootstrap/compiler/xpcompiler_errors/explain.xh \
       bootstrap/compiler/xpcompiler_data_structures/src/interner.xh \
       bootstrap/compiler/xpcompiler_data_structures/src/fingerprint.xh \
       bootstrap/compiler/xpcompiler_lexer/token.xh \
       bootstrap/compiler/xpcompiler_lexer/lexer.xh \
       bootstrap/compiler/xpcompiler_ast/ast.xh \
       bootstrap/compiler/xpcompiler_parse/parser.xh \
       bootstrap/compiler/xpcompiler_resolve/resolve.xh \
       bootstrap/compiler/xpcompiler_resolve/realm.xh \
       bootstrap/compiler/xpcompiler_resolve/realm_rewrite.xh \
       bootstrap/compiler/xpcompiler_middle/src/ty.xh \
       bootstrap/compiler/xpcompiler_middle/src/defs.xh \
       bootstrap/compiler/xpcompiler_hir/src/hir.xh \
       bootstrap/compiler/xpcompiler_ast_lowering/src/lowering.xh \
       bootstrap/compiler/xpcompiler_infer/src/infer.xh \
       bootstrap/compiler/xpcompiler_infer/src/generics.xh \
       bootstrap/compiler/xpcompiler_trait_selection/src/selection.xh \
       bootstrap/compiler/xpcompiler_trait_selection/src/validate.xh \
       bootstrap/compiler/xpcompiler_hir_typeck/src/typeck.xh \
       bootstrap/compiler/xpcompiler_hir_typeck/src/numeric.xh \
       bootstrap/compiler/xpcompiler_hir_typeck/src/expr.xh \
       bootstrap/compiler/xpcompiler_hir_typeck/src/call.xh \
       bootstrap/compiler/xpcompiler_hir_typeck/src/extern.xh \
       bootstrap/compiler/xpcompiler_hir_typeck/src/propagate.xh \
       bootstrap/compiler/xpcompiler_hir_typeck/src/vortex.xh \
       bootstrap/compiler/xpcompiler_borrowck/src/place.xh \
       bootstrap/compiler/xpcompiler_borrowck/src/expr.xh \
       bootstrap/compiler/xpcompiler_borrowck/src/borrowck.xh \
       bootstrap/compiler/xpcompiler_borrowck/src/ffi.xh \
       bootstrap/compiler/xpcompiler_borrowck/src/task.xh \
       bootstrap/compiler/xpcompiler_borrowck/src/loans.xh \
       bootstrap/compiler/xpcompiler_borrowck/src/capsule.xh \
       bootstrap/compiler/xpcompiler_borrowck/src/zone.xh \
       bootstrap/compiler/xpcompiler_lint/src/unused.xh \
       bootstrap/compiler/xpcompiler_tools/src/fmt.xh \
       bootstrap/compiler/xpcompiler_tools/src/doc.xh \
       bootstrap/compiler/xpcompiler_tools/src/split.xh \
       bootstrap/compiler/xpcompiler_tools/src/lsp.xh bootstrap/compiler/xpcompiler_tools/src/lsp_io.xp0 \
       bootstrap/compiler/xpcompiler_tools/src/reports.xh \
       bootstrap/compiler/xpcompiler_tools/src/pgo.xh \
       bootstrap/compiler/xpcompiler_mir/src/mir.xh \
       bootstrap/compiler/xpcompiler_mir/src/operand.xh \
       bootstrap/compiler/xpcompiler_mir_build/src/build.xh \
       bootstrap/compiler/xpcompiler_mir_build/src/expr.xh \
       bootstrap/compiler/xpcompiler_mir_build/src/xpir.xh \
       bootstrap/compiler/xpcompiler_mir_build/src/xpir_expr.xh \
       bootstrap/compiler/xpcompiler_mir_build/src/xpir_lower.xh \
       bootstrap/compiler/xpcompiler_mir_build/src/xpir_call.xh \
       bootstrap/compiler/xpcompiler_mir_build/src/xpir_stmt.xh \
       bootstrap/compiler/xpcompiler_mir_build/src/xpir_bce.xh \
       bootstrap/compiler/xpcompiler_tools/src/reports_region.xh \
       bootstrap/compiler/xpcompiler_tools/src/reports_alloc.xh \
       bootstrap/compiler/xpcompiler_tools/src/reports_capsule.xh \
       bootstrap/compiler/xpcompiler_tools/src/reports_layout.xh \
       bootstrap/compiler/xpcompiler_mir_dataflow/src/dataflow.xh \
       bootstrap/compiler/xpcompiler_mir_dataflow/src/move_paths.xh \
       bootstrap/compiler/xpcompiler_const_eval/src/eval.xh \
       bootstrap/compiler/xpcompiler_query_system/src/dep_graph.xh \
       bootstrap/compiler/xpcompiler_query_system/src/query_cache.xh \
       bootstrap/compiler/xpcompiler_incremental/src/cache.xh \
       bootstrap/compiler/xpcompiler_monomorphize/src/types.xh \
       bootstrap/compiler/xpcompiler_monomorphize/src/clone.xh \
       bootstrap/compiler/xpcompiler_monomorphize/src/context.xh \
       bootstrap/compiler/xpcompiler_monomorphize/src/methods.xh \
       bootstrap/compiler/xpcompiler_monomorphize/src/reach.xh \
       bootstrap/compiler/xpcompiler_monomorphize/src/infer.xh \
       bootstrap/compiler/xpcompiler_monomorphize/src/fstring.xh \
       bootstrap/compiler/xpcompiler_monomorphize/src/rewrite.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/emit.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/extern.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/closure.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/try.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/vortex.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/recursive.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/cast.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/numeric.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/numeric_bigint.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/numeric_decimal.xh \
       bootstrap/compiler/xpcompiler_codegen_xil/src/numeric_simd.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/types.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/forge.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/enum.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/container.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/container_method.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/numeric.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/closure.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/try.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/vortex.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/expr.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/extern.xh \
       bootstrap/compiler/xpcompiler_codegen_llvm/src/emit.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/bytes.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/literal.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/arm64.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/x86.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/elf.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/xcu.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/forge.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/enum.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/container.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/container_method.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/numeric.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/closure.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/try.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/vortex.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/emit.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/expr.xh \
       bootstrap/compiler/xpcompiler_codegen_lysogen/src/extern.xh \
       bootstrap/compiler/xpcompiler_linker/src/object.xh \
       bootstrap/compiler/xpcompiler_linker/src/elf_reloc.xh \
       bootstrap/compiler/xpcompiler_linker/src/archive.xh \
       bootstrap/compiler/xpcompiler_linker/src/platform.xh \
       bootstrap/compiler/xpcompiler_linker/src/platform_arm.xh \
       bootstrap/compiler/xpcompiler_linker/src/resolve.xh \
       bootstrap/compiler/xpcompiler_linker/src/emit.xh \
       bootstrap/compiler/xpcompiler_linker/src/emit_image.xh \
       bootstrap/compiler/xpcompiler_linker/src/link.xh \
       bootstrap/compiler/xpcompiler_metadata/src/module_metadata.xh \
       bootstrap/compiler/xpcompiler_target/src/spec.xh \
       bootstrap/compiler/xpcompiler_abi/src/layout.xh \
       bootstrap/compiler/xpcompiler_session/session.xh \
       bootstrap/compiler/xpcompiler_session/libs.xh \
       bootstrap/compiler/xpcompiler_interface/src/link.xh \
       bootstrap/compiler/xpcompiler_interface/src/passes.xh \
       bootstrap/compiler/xpcompiler_driver/main.xp0
./a.out examples/02_basics.xp
./a.out library/string/string.xh
```

Flags: `--dump-tokens`, `--dump-ast`, `--dump-mir`,
`--emit=xil` (MIR -> goto C++ on stdout), `--no-incremental`,
`--check` (default). Driver commands mirror stage 0:
`build <files...> [-o <out>]` compiles to a binary
(honouring `$CXX`, linking the xprt runtime object when
the emitted code needs it), `--backend=xil|llvm|lysogen`,
`--target=<triple>` (stage 0's per-backend meaning),
`--emit=xcu`/`--emit=obj` (Lysogen XCU/ELF object, the
extension appended to `-o` as stage 0 does),
`link -o <out> <objs/archives...>` with the own Lysogen
linker (XCU, ELF64 relocatable and `ar` archive inputs;
`--platform=`/`--needed=`/`--interp=`/`--entry=`/`-l`/`-L`
with stage 0's semantics; a Linux `--backend=lysogen`
build links its XCU object with the xprt archive through
the same linker, no system `cc`),
`--allocation-report`/`--unsafe-report`/`--layout-report`,
`--pgo-generate=<file>`/`--pgo-use=<file>`, the `lsp`
language server (hover/completion/definition/symbols/
formatting over stdio), `--version`/`-vV`, `--help`,
`--explain XPxxxx` and `--libs`. Checks are incremental by default: an
unchanged file (source + path + linked names + compiler
version fingerprint) replays its recorded result from
`.xpcompiler-cache/` instead of re-running the pipeline --
measured 0.400s -> 0.009s on `library/string/string.xh`.
Diagnostics go to stderr; exit code 0 means the full pipeline
(lex, parse, resolve, lower, typeck, borrowck, lint, MIR build
+ dataflow) found no errors.

Tests use the same file list with `bootstrap/tests/front_end_test.xp0`
in place of the driver.

## Stdlib feedback loop

Building xpcompiler exercises the standard library the way a
real compiler does. Gaps found are fixed in the stdlib itself,
not worked around here: source-position helpers
(`str_line_at`/`str_col_at`/`str_line_text`), stable hash
combining (`hash_combine`/`int_hash`), scope-stack helpers
(`vec_truncate_to`/`vec_fill_to`) and identifier scanning
(`str_take_ident`/`str_ident_end`) for the `~link` loader were
added this way, on top of the existing
`Interner`/`Arena`/`BitSet`/`StringBuilder`.

## Current scope, honestly

Lexer, parser, name resolution, HIR lowering, type inference
and nexus selection (generic instantiation from arguments,
explicit type arguments and expected types; bound checking,
method and associated-function selection, impl validation,
coherence and the orphan rule -- stage-0 codes XP2002-XP2019,
XP2022, XP2023, XP2050-XP2054, XP2056-XP2060, XP2065, XP2069,
XP2076, XP2077, XP2078),
ownership checking (XP3001-XP3008, stage-0 codes/messages),
lint, a real MIR CFG (blocks, terminators, locals;
reachability + liveness dataflow) and XIL code generation
for the scalar/str/bool/float subset plus
forge/enum/probe, Vec<T>/Map<K, V>/Set<T> containers,
closures and generic forge/enum/pulse declarations
(monomorphised demand-driven into concrete specializations;
unused generics emit nothing) (pulses, locals,
if/while/for-range/for-in, calls, beam, f-strings, spawn
literals, variant construction, probe/diverge bindings,
Vec/Map/Set methods and Vec indexing with stage 0's panic contract,
closure literals with snapshot captures, named pulses as
values and calls through closure values; anything else
fails loudly by name) for the full surface
grammar the
examples and stdlib use: generic/declared-only/extern pulses,
forges/enums, nexus/impl, realm/use/const, implicit main,
`atom`/`shadow`/`flux`,
if/elif/else, while, for/range, probe/diverge,
vortex/catch/finally, closures, spawn
literals, tuples, index, `::` paths, generic calls, `?`,
bitwise/shift, numeric suffixes, f-strings, transitive `~link`
stdlib loading and multi-file programs. Verified: the front-end
tests pass under stage 0, and xpcompiler checks all shipped
examples, every stdlib module and its own source clean.
`~link` stdlib bodies are loaded transitively (dependencies
first, each module once) and merged ahead of the program,
so linked signatures type-check, linked `own` parameters
are move sinks, and linked generic declarations
specialise in codegen; linked declarations the program
never reaches are not emitted. A typo one edit from a
stdlib name and a missing module file are XP2071, as
stage 0; an unresolved package link fails loudly in
codegen by name.

Code generation covers the subset above -- examples 01-10
and forge/enum/probe/Vec/Map/Set/closure/generic/
nexus-method/realm/recursive-type programs (recursion
through Vec/Map/Set or a closure type, Json included; a
by-value cycle fails loudly with the cycle named), with
`cast(x, T)` and Unicode-scalar `char` at stage 0's rules
(block, nested and file-scope realms, `use` aliases,
qualified globals, multi-file package programs emitted as
one merged module), and declared-only extern pulses: the
runtime `xprt_*` signatures the stdlib is written over,
libm, and user `extern "C"` pulses emit stage 0's C-ABI
declaration (an `_xp_extern_` alias bound to the real
symbol by asm label), with `str` crossing as `const char*`,
`pulse() -> int` as a refcounted task box, and a reached
`xprt_*` pulse pulling `xprt_args_init` into main.
Vortex/catch/finally compile with stage 0's semantics:
the finally block runs on every exit path (fallthrough,
catch, return, break, continue, `?`) through an RAII
guard, `panic` skips it, catch catches C++
std::exceptions with the variable bound as a str, and a
transfer escaping finally is XP2079. Decimal (exact
base-10, half-even quantize and 34-digit division),
bigint and the f32x4/f64x2/i32x4/i64x2 lane vectors
compile with stage 0's semantics -- no implicit
conversion once a sized or extended type is involved
(XP2050), flexible literals taking the context type,
sized arithmetic wrapping at its width. The
emitted C++ compiles through `--emit=xil` + a C++ compiler
(linking `xprt/libxprt.a -pthread -ldl` when a runtime
pulse is reached, the same link stage 0 performs) to
binaries whose output, stderr and exit code match stage 0
exactly. xpcompiler is self-hosting: stage 1 compiles
this same source to a stage-2 binary with byte-identical
generated C++. The LLVM (`--backend=llvm`) and Lysogen
(`--backend=lysogen`, own x86_64/AArch64 machine-code emitter) backends
cover the scalar/char/str subset plus forge/enum values
with probe/diverge, Vec/Map/Set containers (full method
sets, indexing, for-in, copy semantics, stage-0 panic
messages), closures (snapshot captures in a shared
environment, named pulses as values, empty-closure
panic), the `?` propagate operator, vortex/catch/finally,
declared-only `extern` pulses (runtime, libm and user
`extern "C"`, with forge-by-value, raw pointers and the
task-closure box), the sized integer types and `f32`,
the `str` builtin methods, binary-safe strings and the
extended numeric types (`decimal`, `bigint` and the
`f32x4`/`f64x2`/`i32x4`/`i64x2` lane vectors as heap
objects over the xprt numeric runtime, with stage 0's
semantics and panic contract),
gated byte-identical against stage 0; `--target=`
follows stage 0 per backend (LLVM stamps the triple
for clang, Lysogen accepts x86_64 and AArch64 triples). The Lysogen
backend also emits stage-0-format XCU objects
(`--emit=xcu`, readable by both linkers) and the own
linker (`xpcompiler_linker`) links XCU/ELF/archive
inputs to ELF executables for Linux glibc/musl (x86_64
and AArch64 inputs), Android, FreeBSD, NetBSD and
OpenBSD (AArch64 inputs), with archive member pulling,
weak/common resolution, copy/GOT/TLS relocations,
init/fini arrays and synthesized startup code -- no
system linker; AArch64 builds link the same way given a
target-architecture xprt archive in `XPHAGE_CROSS_XPRT`.
[PARITY.md](PARITY.md) is the scoreboard and the
phase order to full production parity with the current compiler.

## References

- Rust Compiler Development Guide, compiler overview:
  https://rustc-dev-guide.rust-lang.org/overview.html
- nightly-rustc crate index (crate names/layout):
  https://doc.rust-lang.org/1.101.0/nightly-rustc/index.html
