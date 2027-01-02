# xpcompiler parity plan

Goal: xpcompiler does everything the current (C++) compiler
does, at production grade, so stage 2 can replace it. This file
is the honest scoreboard: what is verified today, what is next,
in dependency order. A row moves to "done" only when a test
proves it -- never on a claim.

## Verified today (stage 0 builds xpcompiler, xpcompiler checks)

- Front-end test suite (`bootstrap/tests/front_end_test.xp0`)
  passes under the stage-0 compiler.
- xpcompiler checks all 10 shipped examples clean.
- xpcompiler checks every stdlib module (`library/*/*.xh`,
  31 modules) clean, with inferred types, not just names.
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
  field access, `len()` -- plus forges (spawn
  literals with named fields, field defaults, field assignment,
  structural equality/ordering, definitions emitted in
  dependency order), enums (stage 0's tagged-union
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
  messages and exit 101 exactly, receiver evaluated once) and
  Map<K, V> / Set<T> containers (spawn, set/get/get_or/has/
  remove/len/size/is_empty/clear/keys/values and add/has/
  remove/len/size/is_empty/clear/to_vec, forge fields, enum
  payloads, `ref`/`mut_ref`/value parameters and returns,
  globals, nested containers such as Map<str, Vec<int>> and
  Vec<Map<..>>, forge/enum keys, copy semantics). The emitted
  representation is a small insertion-ordered container in
  the generated preamble (dense entries, linear lookup), not
  stage 0's hash table over the same dense entries: every
  observable matches -- insertion-ordered keys/values/to_vec
  snapshots, remove-then-re-add moving to the end,
  order-independent equality, sorted-key ordering, `set`
  returning the assigned value with the value evaluated
  before the key, `get_or` evaluating its default only when
  absent, `Map.get` panicking `Map.get: key not present`
  with exit 101, receiver evaluated once -- only lookup cost
  differs. Indexing and for-in over a Map/Set stay stage-0
  errors (XP2059/XP2078, already diagnosed by the front
  end); float/container keys or elements (stage 0 XP2074,
  not yet a front-end diagnostic) fail loudly by name in
  codegen. Closures (`pulse(...) -> ...` types as
  `std::function`, lambda literals with snapshot captures in
  a shared heap environment exactly as stage 0's transpiler
  emits them: mutated captures persist across calls and are
  shared between copies, never touching the outer binding;
  globals/flux stay live; named pulses as values; calls
  through locals, parameters, forge fields, Vec index/get
  results, call results and immediate lambdas, callee
  evaluated once with stage 0's empty-closure panic and
  exit 101; closures passed, returned and stored in Vec/Map
  values, forge fields and enum payloads; untyped parameters
  from the expected type; structured closure bodies with
  if/while/for/probe/beam/break/continue and nested
  closures). Generic forge/enum/pulse declarations are
  monomorphised (`xpcompiler_monomorphize`) demand-driven
  from the roots -- one concrete specialization per set of
  type arguments actually used, unused generics emit
  nothing, expanding recursion is depth-bounded and fails
  loudly -- with type arguments inferred from explicit
  arguments, call arguments and expected types (annotations,
  returns, spawn fields, probe scrutinees, f-string
  interpolations), nested generics and generic containers
  included; local bindings are renamed uniquely so reused
  probe-payload names of different specializations never
  collide. F-string interpolations are parsed and emitted through the
  same expression emitter, so method calls interpolate
  correctly. Gate met for that subset: examples 01/02 and
  forge/enum/probe/Vec/Map/Set programs (nested forge/enum embedding,
  later-declared types, probe return/break/continue arms,
  `ref`/`mut_ref` parameters, implicit main, Vec/Map panic paths)
  emitted, compiled with a C++ compiler and run, output,
  stderr and exit code byte-identical to stage 0; closure
  gate programs (the golden closures_basic/empty/toplevel/
  sized files plus snapshot/nested/compose, Vec/Map/forge/
  enum storage, higher-order map/filter, captured-container
  mutation, void/multi-parameter/immediate lambdas, control
  flow and probe inside closures, live flux, field defaults,
  fall-off-end panic) likewise byte-identical; generic gate
  programs (the golden generics and generic-enum files plus
  nested/explicit/recursive generics, generic containers,
  closures over generic pulses, bound parameters, generic
  calls in f-strings and probe scrutinees) likewise
  byte-identical, including the two golden files that use
  `~link "core"`.
  Nexus/impl methods desugar in `xpcompiler_monomorphize`
  to pulses with an explicit receiver -- `mut_ref self`
  when the body mutates through `self` (directly, through
  another mutating method, or by passing `self` onward, so
  the mutation is visible to the caller exactly as stage
  0), `ref self` otherwise, no receiver for associated
  functions -- with nexus default methods inherited per
  impl (`Self` and nexus parameters substituted), generic
  impls as generic pulse templates specialised per receiver
  type, and bound dispatch resolved per specialization;
  method gate programs (the golden nexus files plus
  mutating-self visibility, temporary receivers, primitive
  impls, default override, `Self::` associated calls,
  method calls in f-strings, explicit-`self` closure
  factories, method-over-closure-field shadowing) likewise
  byte-identical. `~link` stdlib bodies load and merge
  ahead of the program, dependencies first, each module
  once (the driver's transitive closure plus the interface
  merge, mirroring stage 0's resolve_stdlib_links; library
  root from $XPHAGE_HOME, ./library or ../library; a typo
  one edit from a stdlib name and a missing module file
  are XP2071, as stage 0). Linked declarations are
  reach-gated in codegen (monomorphize/reach.xh): only the
  linked pulses/types/globals the program reaches are
  emitted, so an unreached declared-only runtime signature
  or unsupported stdlib body is not an obligation. Gate:
  examples 01/02/03/04/07 and core/string/collections/algo
  helper programs byte-identical to stage 0, including the
  option_unwrap panic path. The panic builtin and the str
  byte_at/char_at/char_len_at/slice methods the stdlib
  bodies are written with emit with stage 0's panic
  contract; char is a Unicode scalar (char32_t) as in
  stage 0, with UTF-8 encoding on beam/f-strings and
  U+FFFD for invalid char_at sequences. Realm
  declarations flatten in `xpcompiler_resolve`
  (realm.xh/realm_rewrite.xh) to qualified names before
  resolution, stage 0's own registration shape: block and
  nested realms, file-scope package style with a realm
  main entry point (multiple realm mains are XP1000, a
  late file-scope realm is XP1000), `use` aliases single
  and wildcard, same member names in different realms as
  distinct declarations, unqualified resolution local >
  own realm > use alias > top level (a bare reference from
  outside a realm does not reach its members, XP2002),
  const/flux globals, impl/nexus inside a realm and
  qualified impls outside it, enum variants by `::` and
  `.`, realm pulses as closure values. Gate: the golden
  realm files (realm_test block/nested/use, same_name,
  package_style with `~link "math"`, package_lib+package_app
  and realm.xh+realm.xp0 as merged multi-file emission,
  memory/realm_siblings, nexus assoc_realm/realm_nexus,
  closures_realm_assoc, generic_assoc_closure_infer)
  byte-identical to stage 0; the orphan_reexport impl is
  XP2023 under per-file checking, as stage 0.
  Stage 0 limits xpcompiler does not reproduce: a generic
  pulse/forge inside a realm and a qualified nexus bound
  fail in stage 0's codegen but work here, `use` inside a
  realm block brings no alias in either, and an unknown
  realm member is XP2002/XP2001 here where stage 0 falls
  through to a C++ compiler error. The `?` propagate
  operator emits (codegen_xil/try.xh): shape-based like
  stage 0 (Ok(T)+Err(E) or Some(T)+None, name never
  matters, custom Result-like enums included), operand
  evaluated once, failure rebuilt in the enclosing
  pulse/closure return enum with the error payload
  unchanged, short-circuit preserved. The failure path
  throws a typed carrier caught at the pulse/closure
  boundary instead of stage 0's statement-expression
  return, because this emitter wraps subexpressions in
  generated lambdas (Vec/Map arguments) that a `return`
  would wrongly leave; meaning is identical, and a
  closure catches its own carrier first. Gate: the golden
  propagate programs (basic/option chains, evaluation
  order, short-circuit, loop early exit, generic pulse,
  impl method, variable operand, Vec payload, enum error
  type) plus custom-shape, nested container-argument and
  closure probes byte-identical to stage 0; XP2040-XP2045
  diagnostics match stage 0 code for code. Stage 0 limit
  xpcompiler does not reproduce: `?` inside a spawn field
  breaks stage 0's C++ emission but works here.
  Recursive forge/enum definitions emit
  (codegen_xil/recursive.xh): definitions go out in
  by-value dependency order over forward declarations, so
  recursion through Vec/Map/Set or a closure type needs no
  complete type -- Json's Arr(Vec<Json>) / Obj(Map<str,
  Json>), tree forges, mutually recursive pairs through
  containers, generic recursive specializations -- while a
  by-value cycle (forge Node { next: Node }, enum
  E { Wrap(E) }, Node { next: Option<Node> } after
  monomorphisation) has no finite layout and fails loudly
  with the cycle named, where stage 0 leaks a C++
  incomplete-type error. Gate: example 08, the golden
  stdlib json programs and stage6 enum_forge_eq, plus
  tree/mutual/generic/closure-field recursive probes,
  byte-identical to stage 0. Stage 0 limit xpcompiler
  does not reproduce: a mixed cycle (enum Expr { Group(Box) }
  with forge Box { items: Vec<Expr> }) works here; stage
  0's dependency scan counts the Vec<Expr> as a dependency
  and its emission fails. The `cast(x, T)` builtin emits
  (codegen_xil/cast.xh) with stage 0's rules: float to
  integer truncates, saturates and maps NaN to 0, integer
  to char maps a non-scalar to U+FFFD, other scalar casts
  are plain conversions, and a non-scalar target fails
  loudly by name; XP2056 (only integers cast to char, char
  casts only to an integer type) matches stage 0. Two
  front-end gaps the json gate exposed are fixed with it:
  elif chains deeper than one elif now reach MIR building
  and borrowck whole (the nested if carries the else
  marker), and numeric literals lex as stage 0 lexes them
  (exponents with or without a fraction, digit separators,
  hex/binary with suffixes, f32/f64 suffixes). Declared-only
  extern pulses emit (codegen_xil/extern.xh,
  hir_typeck/extern.xh): the runtime xprt_* signatures the
  stdlib is written over, the libm pulses library/math
  declares, and user extern "C" pulses take stage 0's
  C-ABI shape -- an _xp_extern_ alias bound to the real
  symbol by asm label (Mach-O underscore selected per
  platform, so labs/getenv at XPhage widths never collide
  with libc headers), str crossing as const char* with
  .c_str() at the call site and std::string wrapping a
  str return, pulse() -> int crossing as the refcounted
  task box { fn(env) -> int, env } over xprt_env_alloc
  (an empty closure is nullptr, which the task primitives
  panic on by name), forge-by-value and raw-pointer
  (*mut T/*const T) parameters and returns, and FFI
  contract clauses parsed and kept on the declaration.
  A reached xprt_* pulse pulls xprt_args_init into main
  (the os module's argument capture), and the emitted C++
  links xprt/libxprt.a -pthread -ldl, the same link stage
  0 performs; a program reaching no xprt_* pulse needs no
  archive. XP2069 (extern pulse as a closure value),
  XP2076 (closure shape with no C ABI) and XP2077 (type
  with no C ABI layout, forge fields checked recursively)
  match stage 0. Gate: examples 05/06/09 (task spawn/join
  with snapshot captures and task_map_int, crypt hashing/
  AEAD/password hashing over runtime-loaded OpenSSL, toml/
  semver over xprt_byte_str), the golden task_basic/
  task_channel/task_sync/task_panic_*, stdlib clock_basic/
  crypt_next_level/io_files/os_basics/bytes_bootstrap and
  numeric ffi_widths/ffi_struct/ffi_libc_collision
  programs, plus os-argument, channel/atomic/mutex,
  clock/io and empty-task-closure probes, byte-identical
  to stage 0 including the exit-101 panic paths. A plain
  declared-only pulse (the ai/solver surface) still fails
  loudly by name in codegen; XP2072 for those modules,
  XP3017/XP3018 contract validation, and raw-pointer
  deref/address-of expressions are not ported yet. Sized
  integer literals keep stage 0's widths in emission
  (1u64 is an exact u64, an unsuffixed literal a 64-bit
  LL), which the bytes_bootstrap gate exposed: 1u64 << 63
  had been wrapping through a 32-bit int. Vortex/catch/
  finally emit (codegen_xil/vortex.xh, hir_typeck/
  vortex.xh) with stage 0's semantics exact: the finally
  block runs on every exit path -- fallthrough, catch,
  return (value computed first, so mutating the returned
  variable inside finally does not change it), break,
  continue and `?` propagation -- after the catch block,
  and `panic` exits the process without running it. The
  mechanism is stage 0's transpiler one: the finally
  block is a capture-by-reference lambda held by an RAII
  guard, emitted structured in the enclosing scope (try/
  catch locals are not visible in it, XP2001), while the
  try/catch bodies are MIR CFG regions bracketed by the
  guard/try/catch text (mir_build region marking, the
  catch handler reachable by an exception edge in
  dataflow); closure bodies emit the same statement
  structured. Catch catches C++ std::exceptions as stage
  0's transpiler does -- the other stage-0 backends
  reject it loudly with XP2080, this backend emits C++
  so it honours it -- and the `?` carrier is not a
  std::exception, so catch never intercepts `?`. The
  catch variable is a str holding the exception message,
  visible only in the catch block; `catch` stays a
  contextual identifier (a variable may be named catch),
  a standalone finally and a catch after finally are
  XP1000, and a transfer escaping finally (return,
  break, continue, `?`; a loop or closure inside finally
  is a boundary) is XP2079, all as stage 0. Borrowck
  merges try/catch state into finally (a move in try
  used in finally is XP3001, as stage 0). Gate: the
  golden vortex_finally program plus catch/finally,
  bare vortex, loop break/continue, nested vortex,
  closure, structured finally (loops, for, closure,
  probe, stdlib calls), probe-arm, top-level, generic,
  impl-method, realm, container, `?`-in-try/catch,
  panic-skips-finally (exit 101), dead/unreachable-join
  and finally-nested-vortex programs byte-identical to
  stage 0, examples 01-09 re-gated, and XP2079 (return/
  break/continue/`?`), XP1000 and XP2001 scope
  diagnostics matching stage 0 code for code. Stage 0
  limits xpcompiler does not reproduce: reading the
  catch variable works here as the str stage 0 types it
  as (stage 0 binds the std::exception object and leaks
  a C++ error), assigning it is XP2030 here, a catch
  after finally is one XP1000 here where stage 0
  cascades, and a top-level vortex beside pulse main
  runs the global initialisers here where stage 0 leaks
  a C++ error. Extended numeric types emit
  (hir_typeck/numeric.xh, codegen_xil/numeric*.xh):
  decimal (exact base-10, scale-preserving add/sub/mul,
  division exact at the preferred scale or half-even to
  34 significant digits, truncating remainder, half-even
  quantize/set_scale), bigint (arbitrary precision,
  truncating division, infinite two's-complement bitwise,
  arithmetic right shift) and the f32x4/f64x2/i32x4/i64x2
  lane vectors (splat or per-lane construction, lane-wise
  arithmetic, all-lanes equality, lexicographic ordering,
  lane read/write, sum/dot/lane_min/lane_max) with stage
  0's method sets, construction and cast rules. No
  implicit conversion once a sized or extended type is
  involved (XP2050); a flexible literal takes the context
  type (f32 * 3, price * 3, a literal argument, return or
  Vec element), the legacy int/float pair still mixes,
  sized integer arithmetic wraps at its width, shifts
  mask the count to the width, integer division/remainder
  by zero and the extended panic paths (lane index,
  parse text, negative pow/shift, quantize scale) panic
  with stage 0's messages and exit 101. XP2051 (literal
  out of sized range), XP2053 (bitwise/shift/range on a
  type that has none), XP2054 (float literal with an
  integer suffix), XP2056 (impossible cast), XP2057/
  XP2058 (extended method/arity, construction arity) and
  XP2077 (extended type in an extern signature) match
  stage 0. Decimal/bigint/SIMD values work as forge
  fields, enum payloads, Vec/Map/Set elements and keys,
  generic arguments, closure captures and f-string/beam
  values. Gate: example 10, the golden extended_decimal/
  extended_bigint/extended_simd/wrap_arith programs and
  decimal/bigint/SIMD operation, construction, cast,
  compound-assignment, container, generic, closure and
  panic probes byte-identical to stage 0, examples 01-09
  re-gated, and the XP2050-XP2058/XP2077 diagnostics
  matching stage 0 code for code. Stage 0 limits
  xpcompiler does not reproduce: .abs() on an extended
  value, cast of a decimal/bigint to a sized integer or
  f32, f32 remainder, bigint compound shift, and a
  generic call over a SIMD value work here where stage 0
  leaks a C++ error. Unsupported
  constructs (unresolved package `~link`, tuple/list
  spawn, enum discriminants, by-value recursive
  definitions, unsupported types at any use site) fail
  loudly by name.
- Incremental check is wired in the driver (default on,
  `--no-incremental` to bypass): results cache under a
  fingerprint of source + path + linked module bodies +
  compiler
  version in `.xpcompiler-cache/` and replay diagnostics +
  summary on a hit. Measured on `library/string/string.xh`:
  0.400s cold, 0.009s cached.

Grammar covered: pulses (generic, declared-only, extern
with FFI contract clauses and raw-pointer types),
forges/enums (generic), nexus/impl, realm/use/const,
implicit-main top-level statements, atom/shadow/flux, if/elif/else, while, for/range
(`..`, `..=`), probe/diverge (bindings, break/continue/return
arms), vortex/catch/finally, closures, spawn literals (struct/Vec/Map/Set, nested
generics `Vec<Vec<int>>`), tuple literals, index, field, `::`
paths, generic calls, `?` try, bitwise/shift, numeric suffixes
(`0u8`), f-strings, `~link` with real stdlib body loading
(transitive, dependencies first), multi-file programs.

Diagnostics render in stage 0's rich format -- coloured
header, span snippet with underline (multi-line extents and
secondary spans included), help and suggestion lines -- in
check, build and report modes, with `--message-format=json`
in stage 0's rustc shape (children, secondary spans and the
plain rendered text included). Pipeline order matches stage
0: lexer, then parser, then `~link`, then realm entry
points, then the unsafe report (printed, exit 0, even for a
program semantic analysis would reject), then strict zone
errors, then semantic diagnostics in source order with
warnings first in human mode; plain diagnostics (lexer,
parser, link, zone) keep stage 0's one-line shape. Message,
span, underline and help match stage 0 for the sampled
families -- unresolved names with the did-you-mean and
stdlib-module help ladder, duplicates with the previous
definition as a secondary span, arity in every shape
(function, method, builtin, variant, closure, pipeline),
unknown field/method/variant with the available-names help,
type mismatches including closure signatures, beam,
iterate, extern shape, trait conformance, the `?` family,
literal range, char operators, and the borrow family
(moved/invalidated secondary spans included). Known
diagnostic limits, stated plainly: of the 235 err/neg
golden programs, 51 now produce byte-identical stderr and
108 the same codes and messages in the same order; the
rest differ where the analysis itself differs (capsule
XP3009 and loan XP3020/XP3021 summary depth, task
XP3015/XP3016/XP3019 shapes, XP2074 float/container keys
still a loud codegen failure rather than a front-end
diagnostic, XP2080 backend-parity and yield not
represented in the front end), where stage 0 lists
available fields/methods in hash-map order, where its
parser recovers with a cascade of parameter-list errors,
and where a multi-file program's diagnostics render
against the first input file. PGO is applied before the
pipeline rather than after semantic analysis as stage 0
does, so an invalid program with a bad profile reports
the profile error first. (No unused-binding lint is
emitted: stage 0 never emits XP4001, and an extra warning
would break diagnostic and report parity with it.)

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
`?` on a non-Result/Option, XP2050 sized/extended numeric
mismatch, XP2051 literal out of sized range, XP2052
unsigned negation, XP2053 bitwise/shift/range on a type
that has none, XP2054 float literal with an integer
suffix, XP2055 char arithmetic, XP2056 char/extended cast,
XP2057/XP2058 str and extended-numeric methods, XP2059 indexing, XP2060 closure
parameter, XP2065 mismatched types, XP2069 extern pulse
as a closure value, XP2076 extern closure shape, XP2077
extern type with no C ABI layout, XP2078 iterating a
non-Vec, and the `?` family XP2040 (outside a pulse),
XP2041 (return not Result/Option-shaped), XP2042 (operand
not Result/Option-shaped), XP2043 (Result/Option
conversion), XP2044 (error-type mismatch), XP2045 (`?` in
an f-string interpolation), all shape-based. Linked stdlib declarations are merged into the
module being checked, so a `~link`-ed pulse's signature
type-checks and a bound against a linked nexus is checked
against the linked impls; the remaining name-only surface
is other input files of a multi-file program and
unresolved package links, whose obligations stay deferred.
Parser now also keeps explicit generic call arguments,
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
or container iteration. Linked stdlib signatures are merged,
so an `own` parameter of a `~link`-ed pulse is a move sink.
Capsule (XP3009), zone (XP3010-XP3014, warning by default,
`--zone=strict|off`), task Send/Sync (XP3015/XP3016/XP3019),
FFI contracts (XP3017/XP3018, warnings never fail the build)
and loan liveness / placeholder origins (XP3020/XP3021) are
ported as their own borrowck modules (capsule/zone/task/ffi/
loans). The parser also gained `capsule [name] {}` blocks,
`unsafe {}` blocks, ambient `bypass`/`proc`/`env`/`glob`/
`ether` expressions and unary `&`. Remaining known limits,
stated plainly: capsule region summaries through closure
fields/containers and storing methods are partial, loan
join-kills cover all-branch/exhaustive-probe/returning-arm/
guaranteed-loop shapes but not const-condition joins, and
task checking does not yet judge generic-spawn captures.
MIR expressions lower to operands/temporaries
(`xpcompiler_mir` operand module, `xpcompiler_mir_build`
expr lowering) and a forward move-path dataflow runs over
the CFG (`xpcompiler_mir_dataflow` move-paths module).

## Next phases, in order

1. **MIR transforms**: stage 0 has no constant-folding or
   dead-code-elimination pass of its own to port -- its
   middle end is finally inlining, bounds-check
   elimination (ported), automatic-capsule placement and
   the PGO transforms, and `-O` only reaches the
   downstream C++/LLVM optimiser, as it does here; MIR
   dead code after `return` is already proven unreachable
   and never emitted. What remains is the
   automatic-capsule placement codegen transform and
   deepening capsule/loan summary shapes above.
2. **Driver parity** (mostly done): `build` (with `-o`,
   `$CXX`, xprt runtime linking), `--emit=xil`, `--explain`
   (79 codes, byte-identical to stage 0), `--libs`,
   `--version`/`-vV` and `--help` match stage 0's spelling
   and output shape; unknown options fail loudly.
   `--backend=xil|llvm|lysogen`, `--emit=cpp|ast|llvm|obj|xcu`
   and `--message-format=json|human` match stage 0
   (`--emit=ir` writes the XPIR text dump to
   `<out>.xpir` for the full surface stage 0 emits --
   forge/enum/nexus/impl declarations, generic pulse/
   method/assoc/forge/enum specialisations in stage 0's
   sorted dependency order, closures with captures and
   pulse-as-value wrappers, Vec/Map/Set/str container
   calls, spawn/field/index, probe/diverge, for over
   ranges and Vecs, pipeline, tuples, casts, f-strings,
   sized/decimal/bigint/SIMD literals, `?` propagation,
   vortex/finally/capsule exits, realm-qualified names,
   duplicate-preserving `@import` lines for `~link`-ed
   modules, and bounds-check elimination over the dump
   with stage 0's proof rules -- byte-identical to stage
   0's dump on the gate probes and examples 01-10,
   including temp/label numbering. Known limits, failing
   loudly by name rather than dumping an approximation:
   a pending flux aggregate global initialiser (stage
   0's synthesised `__xp_init_globals`), an environment
   parameter name collision in a lifted closure, and
   constructs the front end itself does not represent
   (async/quantum/emit/absorb/yield shapes); `--dump-mir`
   is the MIR dump). `--target=<triple>` follows stage 0 per
   backend: check/XIL record and ignore it (even an
   unknown triple builds, as stage 0), Lysogen accepts
   x86_64 and AArch64 triples (a cross platform without
   `$XPHAGE_CROSS_XPRT` gets stage 0's exact error; any
   other triple gets stage 0's exact
   unsupported-target error), and LLVM stamps the triple
   into the module and passes it to clang (an aarch64
   module assembles to an AArch64 object; an unknown
   arch gets stage 0's target-lookup error shape, a
   32-bit triple fails loudly -- the IR model is
   64-bit-pointer today -- and wasm64-wasi needs the
   wasi SDK plus a wasm xprt archive, stage 0's exact
   archive error otherwise). `--emit=xcu` writes a
   stage-0-format XCU object and `--emit=obj` an ELF64
   object, the extension appended to `-o` exactly as
   stage 0 appends it. `link -o <out> <objs...>` is the
   own Lysogen linker (`xpcompiler_linker`): XCU, ELF64
   relocatable and `ar` archive inputs (archive members
   pull only for currently-undefined symbols, rescanned
   to fixpoint), strong/weak/common resolution with
   stage 0's duplicate-symbol error, PLT/GOT/copy/TLS
   (local-exec and initial-exec) relocations, ABS64
   dynamic relocations, init/fini/preinit arrays in
   priority order, synthesized `_start` and walkers,
   AArch64 outline-atomic helper synthesis, and
   `--platform=`/`--needed=`/`--interp=`/`--entry=`/
   `-l`/`-L` with stage 0's semantics (default needed
   sonames and interpreters per platform, `--needed=`
   replacing the defaults, OpenBSD sonames discovered
   in the `-L` sysroot dirs and never invented).
   Platforms: Linux glibc/musl for x86_64 and AArch64
   inputs, Android/FreeBSD/NetBSD/OpenBSD for AArch64
   inputs (x86_64 there fails loudly naming the system
   linker driver, as stage 0). A Linux
   `build --backend=lysogen` writes `<out>.xcu` and
   links it with the xprt archive through the own
   linker -- no system cc; system-driver platforms keep
   the ELF object + `$CC` path. XCU objects cross-link
   both ways (xpcompiler XCU linked by stage 0 and
   stage-0 XCU linked by xpcompiler, byte-identical
   program output on the gate). Deliberate divergences
   where stage 0 is wrong: the ELF reader maps
   `R_X86_64_GOTPCREL`/`GOTPCRELX`/`REX_GOTPCRELX` to
   the GOT relocation (stage 0 maps type 9 to the TLSIE
   type and rejects `R_X86_64_GOTTPOFF`, so its link of
   a GOT-using object segfaults), init/fini array
   sections are collected once (stage 0 collects them
   again as data, so a C constructor object segfaults),
   the walker branch displacements land on the loop
   head, `DT_INIT`/`DT_INIT_ARRAY`/`DT_FINI`/
   `DT_FINI_ARRAY` are emitted on Linux too (current
   glibc ignores the `__libc_start_main` walker
   arguments and runs the arrays from the tags), and
   corrupt XCU (bad arch/kind, out-of-range section,
   symbol or relocation indices) fails with a named
   error where stage 0 could read out of bounds.
   `--allocation-report`, `--unsafe-report` and
   `--layout-report` match stage 0 byte for byte on the
   gate probes and examples 01-10 (stdout, stderr and
   exit code). The allocation report runs stage 0's
   region-summary fixpoint over the merged program
   (own and `~link`-ed declarations): region signatures
   with caller/parameter/self/global/unknown sources,
   allocates/stores/stores-into/stores-via-closure/
   returns-closure/calls-unknown annotations, every
   escape class (no-escape, capsule, caller, global,
   thread, ffi), nexus default bodies, tuple/probe/for
   bindings, and automatic-capsule placement lines. The
   layout report lists every forge/enum stage 0's IR
   carries (own, stdlib and demanded generic
   specialisations), member-access counts over the
   monomorphised program, hot/cold and SoA candidates,
   the stable FFI contract for forges crossing an
   extern, and the bounds-check proof counts from the
   XPIR dump. The unsafe report counts calls inside
   f-string interpolations and spells linked stdlib
   paths as stage 0 does. The `--pgo-use` profile
   summary is appended to the layout report as stage 0
   appends it. Known limit: the automatic-capsule placement is
   reported but not applied as a codegen transform
   (stage 0's dump for a qualifying loop is not yet
   reproduced).
   `--pgo-generate=<file>` instruments the source
   (pulse/arm/Vec-spawn/Vec-push sites, stage 0's
   profile v2 format and site keys byte-identical on
   the gate program, on all three backends) and
   `--pgo-use=<file>` applies hot-pulse layout, Vec
   presizing and literal probe-arm reordering (hot arm
   first, wildcard last, arms after a wildcard dropped)
   with stage 0's summary wording and errors, the
   presize/arm-order lines interleaved in source order;
   multi-file PGO fails loudly. `-O`/`-O3`, `-v`,
   `--zone=warn|strict|off` (invalid values get stage
   0's exact error), `--export=`, `--needed=`, `-l`/`-L`,
   `.a`/`.so` link inputs and `--library-path=` are
   honoured; `--no-auto-capsule` is accepted (this
   codegen performs no automatic capsule placement to
   disable). `fmt`, `doc`, `split`, `repl` and `lsp` are
   ported (formatter, /// doc HTML + index.json,
   tri-modular split with --dry-run/--out, REPL with
   history rollback, and an LSP server over stdio
   JSON-RPC with byte-exact Content-Length framing:
   initialize with stage 0's exact capabilities,
   diagnostics from the real front end, incremental
   didChange, hover signatures, completion (keywords,
   stdlib modules after `~link`, document declarations),
   definition, document/workspace symbols and
   formatting, searching current document, other open
   documents, tri-modular siblings and `~link` stdlib
   modules in stage 0's order; unknown requests get
   -32601 and exit is 0 after shutdown, 1 without --
   gated byte-identical against stage 0 on the protocol
   probe). Operator precedence now matches stage 0's
   Pratt levels exactly (`&`/`^`/`|` bind tighter than
   `==`, shifts looser than `+`), so the golden
   `bitwise_precedence` program passes on all three
   backends. The `|>` pipeline operator parses at stage
   0's precedence (below `||`, left-associative, the
   right side the whole following expression), type
   checks with stage 0's diagnostics (XP2004 arity,
   XP2065 lambda shape, XP2019 method-as-value), and
   rewrites to the ordinary call in monomorphisation, so
   named/closure/lambda/call-result/index targets and
   generic targets run identically on all three
   backends. Tuple types, literals (including unit and
   one-element), element reads/writes, flat destructure
   bindings, and tuples in containers, Map/Set keys,
   enum payloads and closure elements likewise run on
   all three backends: monomorphisation concretises a
   tuple type to a synthetic forge, so copy, equality
   and ordering keep forge semantics everywhere. A
   generic method parameter bound only by its closure
   argument (including a nested-generic closure
   parameter) now infers at the call site, with stage
   0's XP2065 shape diagnostic; beaming a tuple, forge,
   enum or closure is XP2073/XP2067 as in stage 0.
3. **Backends**: `xpcompiler_codegen_llvm` emits LLVM IR
   text (`--emit=llvm`, `build --backend=llvm` via clang)
   and `xpcompiler_codegen_lysogen` is an own machine-code
   emitter for x86_64 and AArch64 writing ELF64 and XCU
   relocatable objects directly (`--emit=obj`,
   `--emit=xcu`; a Linux `build --backend=lysogen`
   links the XCU object with the own linker) -- no
   assembler, LLVM or C++
   intermediate in the Lysogen path. The AArch64 emitter
   (`arm64.xh` under the shared construct emitter, so the
   coverage below is the same by construction) follows
   AAPCS64: x0-x7/v0-v7 arguments then the stack, HFA
   composites one v register per member, composites
   over 16 bytes by reference with the return buffer in
   x8, adrp+lo12 section addressing, CALL26 external
   calls and GOT_PAGE/GOT_LO12 libc globals; ELF objects
   stamp EM_AARCH64 and XCU objects the AArch64 arch
   field, and `--target=aarch64-...` builds link with
   the own linker on Linux glibc/musl, Android and the
   BSDs (a cross build needs a target-architecture xprt
   archive in `XPHAGE_CROSS_XPRT`, as stage 0 does). Both cover the scalar
   subset (int/float/bool/char/str, pulses, globals,
   if/while/for-range, calls, beam, f-strings, generic
   monomorphisation, div-by-zero panic contract), forge
   and enum values with probe/diverge (spawn with named
   fields and defaults, field access/assignment,
   unit/payload/multi-field variant construction, probe
   arm tests with payload bindings and wildcard/literal
   arms, break/continue/return arms, nested and generic
   (monomorphised) forge/enum mixes, realm-qualified
   types, method impls on forges, structural
   equality/ordering with stage 0's derived-operator
   semantics, NaN behaviour included), and Vec/Map/Set
   containers with the XIL backend's semantics: spawn,
   the full method sets (Vec push/get/at/set/pop/first/
   last/remove_at/len/size/is_empty/clear/reserve, Map
   set/get/get_or/has/remove/len/size/is_empty/clear/
   keys/values, Set add/has/remove/len/size/is_empty/
   clear/to_vec), bounds-checked indexing and index
   assignment (compound included), for-in over a Vec,
   insertion-ordered Map/Set entries with
   remove-then-re-add moving to the end, order-independent
   Map/Set equality, sorted-entry Map/Set ordering and
   lexicographic Vec ordering (NaN cases included),
   Map.set returning the assigned value with the value
   evaluated before receiver and key, get_or's lazy
   default, and stage 0's exact bounds/empty/missing-key
   panic messages with exit 101, closures with the XIL
   backend's semantics (a heap box { fn, env } over
   snapshot captures in a shared environment -- mutated
   captures persist and are shared between copies, the
   outer binding untouched, globals/flux live, named
   pulses as values through generated wrappers, calls
   through locals/parameters/forge fields/Vec index and
   get/call results/immediate lambdas with the callee
   evaluated once, the empty-closure panic with stage
   0's exact message and exit 101 before any argument
   evaluates, closures passed, returned and stored in
   Vec/Map/forge fields/enum payloads, untyped
   parameters from the expected type, structured bodies
   with if/while/for/probe/beam/break/continue, nested
   closures, and the fall-off-the-end panic), and the
   `?` propagate operator by variant shape (Ok/Err or
   Some/None, custom Result-like enums included: the
   operand evaluates once, failure returns at once from
   the enclosing pulse or closure rebuilt in its return
   enum with the error payload unchanged, short-circuit
   preserved), and vortex/catch/finally with the XIL
   backend's semantics: the finally block runs on every
   exit path -- fallthrough, catch, return (value
   computed first, so mutating the returned variable
   inside finally does not change a scalar result; a
   bare heap/str name aliases as stage 0's transpiler
   return does, so its mutation/reassignment in finally
   is visible), break, continue and `?` propagation --
   after the catch block, in the enclosing scope, and
   `panic` exits 101 without running it or being
   caught, as do the division/container/empty-closure
   panics; `?` is never intercepted by catch. The
   mechanism is a handler stack plus compile-time
   finally inlining: entering a vortex pushes a frame
   (LLVM: a setjmp frame in an entry-block alloca;
   Lysogen: an own frame saving rbx/rbp/r12-r15/rsp/
   resume address in the function's slots, no libc
   setjmp), a throw pops the innermost frame, records
   the message and resumes at its landing -- the catch
   block (catch variable a str holding the message,
   visible only there), or a cleanup landing that runs
   finally and rethrows; a catch body is itself guarded
   by a cleanup frame when a finally clause follows.
   Normal exits pop the frames they cross and inline
   the finally blocks they cross, innermost first,
   before branching, so a throw inside finally reaches
   the outer handler. Panic paths exit and `?` returns,
   so neither is caught; the throwing source is the
   extern `str` return below -- a null C string throws
   stage 0's construction-from-null error through the
   handler stack, caught end to end on both backends
   (the C ABI itself does not throw, and the xprt
   runtime panics by exit, as stage 0). Declared-only
   `extern` pulses emit on both backends with the XIL
   backend's semantics (codegen_llvm/extern.xh,
   codegen_lysogen/extern.xh): the `xprt_*` runtime
   signatures, libm and user `extern "C"`, the same
   extern declared by several stdlib modules being one
   symbol when the signatures agree; `str` crosses as a
   C string and copies on return (it may name a
   runtime-owned buffer the next call overwrites), a
   null return throwing as above or aborting with stage
   0's terminate message when no handler is live;
   forge-by-value marshals between the heap slot layout
   and the SysV eightbyte classification (INTEGER/SSE
   registers, MEMORY by stack copy / sret buffer past
   16 bytes); raw `*mut`/`*const` pointers, `ref`/
   `mut_ref` parameters through a marshalled temporary
   copied back after the call, bool as the C `_Bool`
   byte, and a `pulse() -> int` parameter boxed as a
   refcounted task closure over `xprt_env_alloc` (an
   empty closure crosses as null, so the runtime panics
   by name). A reached `xprt_*` pulls `xprt_args_init`
   into the entry point, and the driver links the xprt
   runtime for both backends when the emitted code
   references it -- loudly, never an undefined symbol,
   when it is referenced but not found. A plain
   declared-only pulse (the ai/solver surface) still
   fails loudly by name. The sized integer types
   (i8/i16/i32/u8/u16/u32/u64) and `f32` emit with
   stage 0's semantics -- wrapping arithmetic at width,
   masked shift counts, unsigned division/comparison,
   saturating float-to-integer casts, exact f32 literal
   rounding in Lysogen -- as do raw-pointer dereference
   and address-of and the `str` builtin methods
   (`len`/`size`/`byte_at`/`char_at`/`char_len_at`/
   `slice`, stage 0's panic contract and U+FFFD
   decoding). A `str` value is binary-safe in both
   backends: the byte length sits in a header before
   the bytes (NUL-terminated after, so the pointer
   still crosses an extern boundary as a C string), and
   length, comparison, concatenation, slicing and beam
   all honour it, so embedded NUL bytes behave exactly
   as stage 0's `std::string` does. The extended numeric
   types emit on both backends (codegen_llvm/numeric.xh,
   codegen_lysogen/numeric.xh) with the XIL backend's
   semantics exact: decimal (exact base-10,
   scale-preserving add/sub/mul, division exact at the
   preferred scale or half-even to 34 significant
   digits, truncating remainder, half-even
   quantize/set_scale), bigint (arbitrary precision,
   truncating division, infinite two's-complement
   bitwise, arithmetic right shift) and the
   f32x4/f64x2/i32x4/i64x2 lane vectors (splat or
   per-lane construction, lane-wise arithmetic,
   all-lanes equality, lexicographic ordering with stage
   0's derived-operator NaN behaviour, lane read/write,
   sum/dot/lane_min/lane_max), including construction
   and cast rules, flexible literals parsed at full
   precision in every context position, methods, forge
   fields, enum payloads, Vec/Map/Set elements and keys
   (decimal keys hash-normalised, so 5 and 5.00 are one
   key), generic arguments, closure captures and
   f-string/beam values. The representation is a heap
   object (a ptr in the same slots as aggregates and
   containers, deep-copied on every store, aliased
   through ref/mut_ref) over the xprt numeric runtime
   (`xprt/xprt_numeric.c`): a program using an extended
   type therefore needs xprt present at build time --
   the in-tree objects, `$XPHAGE_XPRT`, or an installed
   `libxprt.a`, which now archives the numeric object --
   and the driver links it (with its numeric sibling
   object beside a loose `xprt.o`) or fails loudly,
   never an undefined symbol. The panic paths (lane
   index, parse text, negative pow/shift, quantize
   scale, division by zero, non-finite float
   conversion) keep stage 0's messages and exit 101 and
   skip finally uncaught, as stage 0. Gate: example 10
   and the golden extended_decimal/extended_bigint/
   extended_simd/wrap_arith programs byte-identical
   stdout/stderr/exit against stage 0 on both backends,
   examples 01-09 re-gated, decimal/bigint/SIMD
   operation, construction, cast, compound-assignment
   (lane compound and ref-parameter compound included),
   container, generic, closure and panic probes
   byte-identical to stage 0, evaluation-order probes
   (receiver/index/rhs evaluated once) matching except
   binary/construction operand order, which is left
   before right here (the
   .abs()/sized-cast/generic-SIMD shapes byte-identical
   to the XIL backend, where stage 0 leaks a C++ error),
   the front-end test suite, and the runtime itself
   fuzzed against Python int/decimal models and
   libstdc++ `std::to_chars` for float-to-decimal
   conversion (value and scale). Realm pulse calls (Geo::area(...), nested realms,
   through `use`) also emit on both backends, and the
   driver's name collection no longer leaks block
   locals into module scope, so a try-local used in
   finally is XP2001 as stage 0. Gate: the golden
   vortex_finally program plus catch/finally, bare
   vortex, loop break/continue (while/for-range/for-in,
   nested loops, crossing two vortexes), nested vortex,
   closure (in try, in finally, fall-off panic),
   structured finally (loops, for, probe, nested
   vortex, stdlib calls), probe-arm, top-level,
   generic, impl-method (mutating self in finally),
   realm, container, `?`-in-try/catch, panic/division/
   container-panic skipping finally and catch (exit
   101), dead code, recursion, shadow scope and
   return-value-mutation (scalar/Vec/forge/str/float/
   bool/char) programs byte-identical stdout/stderr/
   exit against stage 0 on both backends, examples
   01-10 re-gated (05 task spawn/join, 06 crypt, 07
   agent, 08 json, 09 toml/semver opening once extern
   landed; 10 numeric types), the task,
   ffi, clock, crypt, io, os, bytes, math and string
   golden programs, os-args with a shared argv,
   empty-task spawn/with-lock panics, sized/f32/str-
   method edge programs, a MEMORY-class forge and
   ref/bool extern program against a C helper, and the
   catch of a null extern `str` return (finally
   included) byte-identical on both backends, and
   XP2079 (return/break/continue/`?`), XP1000 and
   XP2001 diagnostics matching stage 0 code for code
   (a catch after finally is one XP1000 here where
   stage 0 cascades, as in the XIL backend). A heap value (aggregate, container or
   closure box) is a ptr (leaked, like these backends'
   strings; no owner tracking in this subset) and every
   value store copies it through a per-type copy helper
   -- deep for aggregates/containers, a shallow box copy
   over the shared environment for closures -- so copy
   semantics match stage 0 exactly: nested containers,
   forge fields and enum payloads holding containers or
   closures, generic specializations and recursion
   through a container or closure type included; a
   ref/mut_ref parameter aliases the caller's value and
   whole-value assignment copies into it. The receiver
   of a method or index expression evaluates exactly
   once. Both backends emit only main-reachable pulses,
   validate a declaration lazily at first reachable use,
   and fail loudly by name on everything else
   (closure comparison, indexing or for-in over a
   Map/Set, float/container/closure Map keys and Set
   elements, tuple/positional spawn, enum discriminants,
   by-value recursive types with the cycle named). Gate:
   examples 01/02/03/04 and forge/enum/probe/generic/mix
   plus container, closure (snapshot/nested/compose/
   storage/higher-order/empty panic/fall-off/live flux/
   structured/loop capture/named pulse/call forms/
   untyped contexts) and `?` (basic/option/chain/
   custom shape/evaluation order/short-circuit/loop/
   closure carrier/heap payload/mid-expression) gate
   programs and the golden closures/propagate programs
   byte-identical stdout/stderr/exit against stage 0 on
   both backends, and a sample of the
   same gate passing under the stage-2 binary. Golden
   closures_big, closures_tuple,
   generic_method_closure_infer and closures_sized pass
   byte-identical on all three backends, as do examples
   01-10 (example 10's SIMD method call inside an
   f-string included: the XIL backend now reads binding
   and declaration types from the module arena while
   emitting an interpolation arena, and the Lysogen
   backend types a closure body that calls through a
   closure parameter). A generic pulse as a pipeline
   target binds its parameter from the piped argument
   here (stage 0 leaves the result typed as the
   parameter and rejects beaming it), and pipeline or
   tuple misuse that leaks a C++ error in stage 0 gets
   the proper XP diagnostic here. Stage-0 limits
   not reproduced: a default enum is the first variant
   here (stage 0 leaves a no-initialiser local enum's tag
   undefined), heap globals default-construct (stage 0
   segfaults on a typed global with no initialiser),
   field defaults evaluate at construction (a default
   calling a user pulse leaks a C++ error in stage 0),
   field assignment through an index (`ps[0].x = v`)
   reaches the stored element as the XIL backend does
   (stage 0 leaks a C++ rvalue-as-lvalue error), a
   method/index receiver evaluates once (stage 0
   re-evaluates it for get/index), a closure-typed
   global with no initialiser default-constructs to the
   empty closure (stage 0 segfaults building it), and
   `?` in a spawn field propagates (stage 0's C++
   emission breaks there), a decimal/bigint literal
   probe pattern matches by value here (stage 0 and the
   XIL backend leak a C++ error), an integer lane
   `INT_MIN / -1` wraps here (stage 0 traps), and
   binary/construction operands evaluate left before
   right here (stage 0 inherits C++'s unspecified order).
   AArch64 gate (qemu-aarch64 user emulation on an
   x86_64 host, cross xprt archive, own-linker
   executables): the native case list byte-identical
   stdout/exit against the x86_64 Lysogen build for
   every case that builds there (51 of 59; five stop
   in the front end or fail loudly identically on
   x86_64, and crypt/websocket/gfx need target
   OpenSSL/display libraries the emulation sysroot
   lacks), examples 01-10 byte-identical except 06
   (the same missing target libcrypto), the golden
   vortex/finally and `?` programs, struct-by-value
   FFI (div/ldiv returns, the cabs HFA), many-argument
   integer/float calls past the register file, and the
   division-by-zero panic (exit 101) -- all run, not
   just emitted. An HFA extern argument that does not
   fit the remaining v registers fails loudly by name
   rather than mis-stacking.
4. **Stage 2 (done)**: xpcompiler compiles xpcompiler.
   The quadratics that blocked self-emission are fixed
   (trail-based inference snapshot/rollback, sparse
   worklist liveness and move-path dataflow, set-based
   lint/reach name tables, indexed MIR locals, small-arena
   f-string interpolation parsing, C++ keyword escaping).
   Stage 1 (built by xpcompiler) builds stage 2 with
   byte-identical generated C++; replacing the C++
   compiler as the shipped stage 0 is a release decision,
   not taken here.

## Stdlib feedback loop

Building xpcompiler exercises the stdlib like a real compiler.
Gaps are fixed in the stdlib, not worked around here:
`str_line_at`/`str_col_at`/`str_line_text`, `hash_combine`/
`int_hash`, `vec_truncate_to`/`vec_fill_to`, identifier
scanning (`str_take_ident`/`str_ident_end`/
`str_is_ident_start_byte`/`str_is_ident_byte`) for the `~link`
loader, and `str_from_bytes` (pairwise-merged exact-bytes
construction; byte-at-a-time append made `io_read` of a
multi-megabyte binary file take minutes, so `io`'s result
reconstruction uses it too).
