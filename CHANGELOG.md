# Changelog

All notable changes to XPhage are documented here.

Format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/);
versioning follows [Semantic Versioning](https://semver.org/) — see
[RELEASING.md](RELEASING.md) for how a release is cut.

**How this file is used:** entries go under `[Unreleased]` *as the work
happens* — in the same commit or PR as the change, not reconstructed
afterward from memory or commit messages. When `scripts/cut-release.sh`
runs at release time, it moves `[Unreleased]`'s content under the new
version heading automatically and generates the GitHub release body
from it — see [RELEASING.md](RELEASING.md). An empty `[Unreleased]`
at release time means nothing gets published, so keep it current.

Group entries under `Added`, `Changed`, `Fixed`, `Removed`, or
`Security` (omit sections that don't apply). Write each entry as one
clear sentence describing the user- or contributor-facing effect.
A `Known gaps` section may follow the groups when a release ships
with limitations worth stating plainly — honesty about gaps is part
of the release notes, not an afterthought.

## [Unreleased]

### Added

- xpcompiler diagnostics now render in the main compiler's
  rich format -- coloured header, source snippet with span
  underline (multi-line and secondary spans included), help
  and suggestion lines -- across check, build and the
  allocation/layout/unsafe reports, with
  `--message-format=json` in the same rustc shape; the
  unsafe report prints and exits 0 for a program semantic
  analysis would reject, as the main compiler does, and
  lexer/parser/link/zone errors keep their one-line shape
  and pipeline order. `--pgo-use` also reorders literal
  probe arms hot-first with the wildcard last, and the
  layout report appends the profile summary, matching the
  main compiler.

- xpcompiler gained LLVM and Lysogen backends for the
  scalar subset: `--emit=llvm` / `build --backend=llvm`
  (LLVM IR text, compiled with clang) and `--emit=obj` /
  `build --backend=lysogen` (own x86_64 machine-code
  emitter writing ELF64 objects directly, linked with the
  system cc). Unsupported constructs fail loudly by name.
- xpcompiler's LLVM and Lysogen backends now compile
  forge and enum values with probe/diverge -- spawn with
  named fields and defaults, field access/assignment,
  variant construction, payload bindings, wildcard and
  literal arms, nested and generic mixes, and structural
  equality/ordering -- gated byte-identical against the
  main compiler on both backends, with Vec/Map/Set,
  closures, vortex/catch and extern aggregates still
  failing loudly by name. The Lysogen backend also gained
  `char`.
- xpcompiler's LLVM and Lysogen backends now compile
  Vec/Map/Set containers with the XIL backend's
  semantics -- the full method sets, bounds-checked
  indexing and index assignment, for-in over a Vec,
  insertion-ordered Map/Set entries, order-independent
  Map/Set equality and sorted-entry ordering, nested
  containers, forge fields and enum payloads holding
  containers, generic container specializations,
  recursion through a container, copy semantics through
  per-type copy helpers, and the main compiler's exact
  bounds/empty/missing-key panic messages with exit 101
  -- gated byte-identical against the main compiler on
  both backends (examples 01-04 included), with closures,
  vortex/catch, the `?` operator and extern heap values
  still failing loudly by name.
- xpcompiler's LLVM and Lysogen backends now compile
  closures and the `?` propagate operator with the XIL
  backend's semantics -- snapshot captures in a shared
  heap environment (mutated captures persist and are
  shared between copies, globals/flux live), named
  pulses as values, calls through locals, parameters,
  forge fields, Vec index/get, call results and
  immediate lambdas, the empty-closure and
  fall-off-the-end panics with stage 0's exact messages
  and exit 101, untyped parameters from the expected
  type, and shape-based `?` (Ok/Err or Some/None, custom
  Result-like enums included) returning the failure
  rebuilt in the enclosing return enum with the payload
  unchanged -- gated byte-identical against the main
  compiler on both backends, with extern still failing
  loudly by name.
- xpcompiler's LLVM and Lysogen backends now compile
  vortex/catch/finally with the main compiler's
  semantics exact: the finally block runs on every exit
  path -- fallthrough, catch, return (value computed
  first), break, continue and `?` propagation -- after
  the catch block, in the enclosing scope, and `panic`
  exits 101 without running it or being caught. The
  mechanism is a handler stack (setjmp frames in the
  LLVM backend, an own register/stack-saving frame
  chain in Lysogen) plus finally blocks inlined on
  every normal exit edge, so a throw inside finally
  reaches the outer handler; no operation in either
  backend's subset throws yet (extern is next), so
  catch is wired and proven at the runtime level but
  has no throwing source to catch today. Realm pulse
  calls (`Geo::area(...)`, including through `use`)
  also compile on both backends now, and a try-local
  name no longer leaks into finally during checking
  (XP2001, as the main compiler). Gated byte-identical
  against the main compiler on both backends.
- xpcompiler's LLVM and Lysogen backends now compile
  declared-only `extern` pulses with the XIL backend's
  semantics -- the `xprt_*` runtime signatures, libm and
  user `extern "C"` -- including `str` crossing as a C
  string (copied on return, since it may name a
  runtime-owned buffer; a null return throws the main
  compiler's construction-from-null error, caught by an
  enclosing vortex handler or aborting with its message),
  forge-by-value with the SysV eightbyte/MEMORY
  classification, raw `*mut`/`*const` pointers,
  `ref`/`mut_ref` parameters through a marshalled
  temporary copied back after the call, bool as the C
  `_Bool` byte, and a `pulse() -> int` parameter boxed
  as a refcounted task closure (an empty closure crosses
  as null, so the runtime panics by name). The build
  driver links the xprt runtime for both backends when
  the emitted code references it (and fails loudly when
  it is referenced but not found), and `xprt_args_init`
  is injected when a runtime pulse is reached. The same
  chunk lands the sized integer types and `f32` (wrapping
  arithmetic at width, saturating float casts, unsigned
  division/comparison/shifts), raw-pointer dereference
  and address-of, the `str` builtin methods
  (`len`/`byte_at`/`char_at`/`char_len_at`/`slice` with
  the main compiler's panic contract), and binary-safe
  strings in both backends (a length header before the
  bytes, so embedded NUL bytes keep their length exactly
  as the main compiler's strings do). A plain
  declared-only pulse (the ai/solver surface) still
  fails loudly by name. Gated byte-identical against the
  main compiler on both backends: examples 01-09 (10
  still fails loudly on `decimal`), the task, ffi,
  clock, crypt, io, os and bytes golden programs,
  os-args, empty-task panics and the catch of a null
  extern `str` return.
- xpcompiler's LLVM and Lysogen backends now compile the
  extended numeric types with the main compiler's
  semantics exact: `decimal` (exact base-10,
  scale-preserving add/sub/mul, division exact at the
  preferred scale or half-even to 34 significant digits,
  truncating remainder, half-even quantize/set_scale),
  `bigint` (arbitrary precision, truncating division,
  infinite two's-complement bitwise, arithmetic right
  shift) and the `f32x4`/`f64x2`/`i32x4`/`i64x2` lane
  vectors (splat or per-lane construction, lane-wise
  arithmetic, all-lanes equality, lexicographic ordering,
  lane read/write, sum/dot/lane_min/lane_max), including
  construction and cast rules, flexible literals at full
  precision, methods, forge fields, enum payloads,
  Vec/Map/Set elements and keys, generic arguments,
  closure captures and f-string/beam values. Values are
  heap objects over the new xprt numeric runtime
  (`xprt/xprt_numeric.c`, archived into `libxprt.a` and
  linked by the build driver when the emitted code
  references it, loudly when it is referenced but not
  found), and the panic paths (lane index, parse text,
  negative pow/shift, quantize scale, division by zero)
  keep the main compiler's messages and exit 101. Gated
  byte-identical against the main compiler on both
  backends: example 10, examples 01-09 re-gated, the
  golden extended-decimal/bigint/SIMD and
  wrap-arithmetic programs, and operation, construction,
  cast, compound-assignment, container, generic, closure
  and panic probes.

- xpcompiler gained `repl` and `lsp` commands plus
  `--emit=cpp`, `--emit=ast`, `--backend=xil` and
  `--message-format=json` diagnostics.
- xpcompiler gained `fmt` (with `--check`), `doc`
  (/// comments to HTML + index.json) and `split`
  (tri-modular .xh/.xui/.xp0, `--dry-run`/`--out=`).
- xpcompiler is self-hosting: it compiles its own source
  to a working compiler (stage 1), and stage 1 compiles
  the same source to byte-identical generated C++
  (stage 2), after fixing the quadratic passes that
  blocked self-emission.
- xpcompiler gained MIR operand lowering with move-path
  dataflow, and the full XP3009-XP3021 borrowck families:
  capsule escape, trust zones (`--zone=strict|warn|off`),
  task Send/Sync, FFI contract validation and loan
  liveness/placeholder-origin checking, with `capsule`,
  `unsafe` and ambient-authority syntax in its parser.

- xpcompiler (bootstrap compiler) gained driver parity
  for the everyday command line: `build` compiles a
  program to a binary (`a.out`, or `-o <out>`, honouring
  `$CXX` and linking the xprt runtime object when the
  emitted code needs it, generated source left as
  `<out>_gen.cpp` as the main compiler leaves it),
  `--version`/`-vV`, `--help`, `--explain XPxxxx` (all
  79 explanations byte-identical to the main compiler)
  and `--libs` (the 31 stdlib modules with their
  descriptions, declared-only modules labelled).
  Unknown options fail loudly instead of being checked
  as files. `fmt`/`doc`/`lsp`/`repl`/`split` and the
  LLVM/Lysogen backends are not ported yet.
- xpcompiler (bootstrap compiler) now compiles the
  extended numeric types with the main compiler's
  semantics exact: `decimal` (exact base-10,
  scale-preserving arithmetic, half-even quantize and
  34-significant-digit division), `bigint` (arbitrary
  precision, truncating division, infinite
  two's-complement bitwise) and the `f32x4`/`f64x2`/
  `i32x4`/`i64x2` lane vectors (splat or per-lane
  construction, lane-wise arithmetic, lane read/write,
  sum/dot/lane_min/lane_max), including construction and
  cast rules, methods, forge fields, enum payloads,
  Vec/Map/Set elements and keys, generic arguments and
  closure captures. No implicit conversion once a sized
  or extended type is involved (XP2050) -- a flexible
  literal takes the context type, so `f32 * 3` and
  `price * 3` type-check -- sized integer arithmetic
  wraps at its width, shifts mask the count, and
  XP2051/XP2053/XP2054/XP2056/XP2057/XP2058/XP2077 match
  the main compiler. Example 10 and the golden
  extended-decimal/bigint/SIMD and wrap-arithmetic
  programs compile through xpcompiler to binaries
  matching the main compiler byte for byte; xpcompiler
  is not yet self-hosting.
- xpcompiler (bootstrap compiler) now compiles
  vortex/catch/finally with the main compiler's semantics
  exact: the finally block runs on every exit path --
  fallthrough, catch, return (value computed first),
  break, continue and `?` propagation -- after the catch
  block, through an RAII guard holding it as a
  capture-by-reference lambda in the enclosing scope,
  and `panic` exits the process without running it.
  Catch catches C++ std::exceptions as the transpiler
  backend does (the other main-compiler backends reject
  it loudly with XP2080), never intercepts `?`, and binds
  its variable as the str the main compiler types it as,
  holding the exception message. A standalone `finally`
  and a catch after finally are XP1000, try/catch locals
  are not visible in finally, and a return/break/
  continue/`?` escaping finally is XP2079, matching the
  main compiler. The golden vortex/finally program and
  vortex programs across closures, generics, methods,
  realms, probe arms and loops compile through
  xpcompiler to binaries matching the main compiler byte
  for byte; xpcompiler is not yet self-hosting.
- xpcompiler (bootstrap compiler) now compiles reached
  declared-only extern pulses: the runtime `xprt_*`
  signatures the standard library is written over, the
  libm pulses of `~link "math"`, and user `extern "C"`
  pulses emit the main compiler's C-ABI declaration (an
  `_xp_extern_` alias bound to the real symbol by asm
  label), with `str` crossing as `const char*`,
  `pulse() -> int` as a refcounted task box, forge-by-value
  and raw-pointer parameters, FFI contract clauses parsed,
  and a reached `xprt_*` pulse pulling `xprt_args_init`
  into main; the emitted C++ links the runtime archive
  (`xprt/libxprt.a -pthread -ldl`) exactly as the main
  compiler links it. Examples 05 (tasks), 06 (crypt) and
  09 (toml/semver) now compile through xpcompiler to
  binaries matching the main compiler byte for byte, as do
  the golden task/clock/crypt/io/os/ffi programs; XP2069,
  XP2076 and XP2077 match the main compiler. Sized integer
  literals keep their widths in emission (`1u64 << 63` no
  longer wraps through a 32-bit int). A plain declared-only
  pulse (the ai/solver surface) still fails loudly by
  name; xpcompiler is not yet self-hosting.
- xpcompiler (bootstrap compiler) now compiles recursive
  forge/enum definitions: a type may name itself, or a
  cycle of types, through Vec/Map/Set or a closure type
  (the standard library's Json -- Arr(Vec<Json>) and
  Obj(Map<str, Json>) -- included), with definitions
  emitted in by-value dependency order over forward
  declarations. A by-value cycle such as
  `forge Node { next: Node }` has no finite layout and
  fails loudly with the cycle named. Example 08 (JSON)
  and the golden json programs now compile through
  xpcompiler to binaries matching the main compiler byte
  for byte. The same work lands the `cast(x, T)` builtin
  and Unicode-scalar `char` at the main compiler's rules
  (float-to-integer truncation with saturation and
  NaN-to-0, non-scalar-to-char becoming U+FFFD, XP2056
  for invalid char casts, `str.char_at` decoding), and
  fixes two front-end gaps the JSON gate exposed: elif
  chains deeper than one elif were dropped after the
  second branch, and exponent/digit-separator/float-suffix
  numeric literals did not lex as the main compiler lexes
  them. xpcompiler is not yet self-hosting.
- xpcompiler (bootstrap compiler) now compiles the `?`
  propagate operator: the success payload unwraps, or the
  failure returns from the enclosing pulse or closure at
  once, rebuilt in its return enum with the error payload
  unchanged. Which enums qualify is decided by variant
  shape (Ok/Err or Some/None), never by name, so a custom
  Result-like enum propagates like Result; Result and
  Option do not convert, and there is no implicit error
  conversion. The golden propagate programs run
  byte-identical to the main compiler, including
  short-circuit and evaluation-order cases, and the
  misuse diagnostics match: XP2040 outside a pulse,
  XP2041 non-Result/Option return, XP2042 non-Result/
  Option operand, XP2043 Result/Option conversion,
  XP2044 error-type mismatch, XP2045 inside an f-string.
  xpcompiler is not yet self-hosting.
- xpcompiler (bootstrap compiler) now compiles realm
  declarations: block and nested realms, file-scope
  package style (`realm AeonCoreX::Capsid`) with a realm
  main entry point, `use` aliases (single and wildcard),
  same member names in different realms, const/flux
  globals, and impl/nexus inside a realm flatten to
  qualified names before resolution, mirroring the main
  compiler's registration. The golden realm programs,
  including multi-file package programs emitted as one
  merged module, run byte-identical to the main compiler;
  an unknown realm member is XP2002/XP2001, duplicate
  members XP2010/XP2011, and multiple realm entry points
  XP1000. The libm extern pulses of `~link "math"` emit
  against the platform C library; xpcompiler is not yet
  self-hosting.
- xpcompiler (bootstrap compiler) now loads `~link` stdlib
  bodies: the driver resolves the transitive closure
  (dependencies first, each module once; library root from
  $XPHAGE_HOME, ./library or ../library) and the interface
  merges the declarations ahead of the program, mirroring
  the main compiler. Linked signatures type-check, linked
  `own` parameters are move sinks, and linked generic
  declarations specialise in XIL codegen; only linked
  declarations the program reaches are emitted, so an
  unreached declared-only runtime signature does not block
  codegen, while a reached one fails loudly by name. A
  `~link` typo one edit from a stdlib name and a missing
  module file are XP2071, as the main compiler; an
  unresolved package link fails loudly in codegen. The
  panic builtin and str byte_at/char_len_at/slice methods
  now emit with the main compiler's panic contract.
  Examples 03/04/07 compile through xpcompiler to binaries
  matching the main compiler byte for byte; xpcompiler is
  not yet self-hosting.
- xpcompiler (bootstrap compiler) XIL codegen now compiles
  nexus/impl methods: impl methods and inherited nexus
  default methods desugar to pulses with an explicit
  receiver (`mut_ref self` when the body mutates through
  `self`, so the mutation is visible to the caller exactly
  as the main compiler; `ref self` otherwise), associated
  functions take no receiver, generic impls specialise per
  receiver type, and nexus-bound dispatch resolves per
  specialization. Realm declarations still fail loudly by
  name; xpcompiler is not yet self-hosting.
- xpcompiler (bootstrap compiler) XIL codegen now compiles
  generic forge/enum/pulse declarations: a new
  `xpcompiler_monomorphize` module specialises them
  demand-driven (one concrete copy per set of type
  arguments actually used; unused generics emit nothing),
  inferring type arguments from explicit arguments, call
  arguments and expected types, including nested generics,
  generic containers, generic calls in f-strings and probe
  scrutinees. `~link` codegen still fails
  loudly by name; xpcompiler is not yet self-hosting.
- xpcompiler (bootstrap compiler) XIL codegen now compiles
  closures: `pulse(...) -> ...` types, lambda literals with
  snapshot captures in a shared heap environment (mutated
  captures persist across calls and are shared between
  copies, never touching the outer binding; globals/flux
  stay live), named pulses as values, calls through locals,
  parameters, forge fields, Vec index/get results, call
  results and immediate lambdas with the empty-closure
  panic contract, and closures passed, returned and stored
  in Vec/Map values, forge fields and enum payloads.
  Nexus/impl/`~link` codegen still fails loudly by
  name; xpcompiler is not yet self-hosting.
- `--message-format=json` (rustc-style): one JSON object per
  diagnostic on stderr with message, code, level, primary and
  secondary spans, help children and the rendered text, for
  agents/IDEs; plain lexer/parser/IO errors are wrapped in the
  same shape with a null code. `--message-format=human` is the
  default and unchanged.
- Backend-parity gate (XP2080, with `--explain`): constructs a
  backend cannot honour now fail loudly instead of silently
  changing meaning — `vortex`/`catch` and `quantum` are
  transpiler-only (XIL/Lysogen previously dropped the catch
  block and ran quantum inline; LLVM ran quantum inline), and
  `yield` is rejected on every backend until generator
  lowering lands instead of emitting `co_yield` into a
  non-coroutine. Regression: `tests/tools/check_parity_json.py`.

- Extended numeric data types in the main compiler:
  `decimal` (exact base-10 arithmetic — coefficient
  × 10^-scale, scale-preserving exact add/subtract/
  multiply, division half-even to 34 significant
  digits, `quantize`), `bigint` (arbitrary-precision
  signed integer with truncating division, infinite
  two's-complement bitwise operations, shifts,
  `pow`/`gcd`), and portable 128-bit SIMD lane
  vectors `f32x4`/`f64x2`/`i32x4`/`i64x2`
  (lane-wise arithmetic, splat/lane construction,
  `dot`/`sum`/`lane`/`with_lane`, bounds-checked
  lane indexing). Literals take the type from
  context or the `decimal`/`bigint` suffixes; no
  implicit conversion to or from other numeric
  types (XP2050), construction and `cast` convert
  explicitly. Implemented by the transpiler backend;
  the XIL/LLVM/Lysogen backends and xpcompiler do
  not represent these types yet and reject programs
  using them by name rather than miscompiling.
  Design and references in `docs/NUMERIC_TYPES.md`;
  runnable tour in `examples/10_numeric_types.xp`.

- Formal core: new `AnalyserFfi` Lean layer
  mechanizing the FFI contract decision surface
  (XP3017/XP3018): a contract-less extern warns
  exactly when a raw pointer or C callback crosses
  outside the stdlib layer, each malformed contract
  clause is one XP3017 in clause order while any
  contract silences the warning, call sites are
  proved against literal null/negative-length
  arguments only, and `thread(main)`/`thread(unsafe)`
  clauses bar child-task calls. Tied to the real
  analyser by a 40-shape corpus differential
  (`tests/formal/check_ffi_linkage.py`). Honest
  scope: parameter-kind classification and contract
  text splitting are front-half inputs, foreign code
  behind a contract stays a trusted boundary, and
  this is a mechanized fragment, not a
  whole-language proof.

- xpcompiler (bootstrap compiler) XIL code generation now
  covers `Vec<T>` containers: spawn, the builtin method set
  (push/get/at/set/pop/first/last/remove_at/len/size/
  is_empty/clear/reserve), bounds-checked indexing and index
  assignment, for-in iteration, Vec forge fields, enum
  payloads, borrowed/value parameters and returns, and
  nested Vecs, with stage 0's exact bounds/empty panic
  messages and exit code. F-string interpolations are now
  parsed and emitted as expressions, so method calls
  interpolate correctly. Generics, closures and `~link`
  bodies still fail loudly by name in `--emit=xil`.

- xpcompiler XIL code generation now also covers
  `Map<K, V>` and `Set<T>` containers: spawn, the builtin
  method sets (set/get/get_or/has/remove/len/size/is_empty/
  clear/keys/values and add/has/remove/len/size/is_empty/
  clear/to_vec), forge fields, enum payloads, borrowed/value
  parameters and returns, globals and nested containers,
  with insertion-ordered keys/values/to_vec snapshots,
  order-independent equality, sorted-key ordering and stage
  0's exact `Map.get` panic message and exit code. The
  emitted containers are small insertion-ordered helpers in
  the generated code (linear lookup) rather than stage 0's
  hash tables; observable behaviour matches, lookup cost
  differs. Float/container keys fail loudly by name.

- Stdlib `proptest` module (31st module): property-based
  testing in XPhage source over `math`'s explicit-state
  splitmix64 `Rng` -- seeded generators (int/bool/float/
  vec/string/choice), int/pair/vec/string property checkers
  running range edge cases first then seeded random cases,
  greedy bounded shrinking to a smaller counterexample that
  still fails, and seed replay regenerating any case from
  (seed, case index) alone. A run is a pure function of its
  seed on every backend; golden suite against an independent
  Python oracle. Honest scope: shrinking is a local minimum
  under the candidate order, a panicking property panics the
  run, string generation is byte-based, no stateful or
  coverage-guided testing yet.

- Formal core: new `Finally` Lean layer mechanizing
  the `vortex`/`catch`/`finally` completion semantics
  (finally runs on fallthrough, return, break,
  continue, `?` propagation and yield, not on panic;
  a normally-completing finally block preserves the
  pending exit and its already-computed value; names
  resolve in the enclosing scope; nested blocks run
  innermost first, interleaved with capsule exits),
  the exit-crossing stack, and the XP2079 escape scan
  (loop-nested break/continue and lambda-boundary
  transfers accepted, a nested finally block checked
  once by its own scan), grounded in the Java
  Language Specification §14.20.2, ECMA-262 §14.15
  and SEI CERT ERR04-J.  Tied to the compiler by
  `tests/formal/check_finally_linkage.py` in
  `make check-formal`: 28 generated shapes against
  the real C++ analyser and 11 generated programs
  built and run against exact stdout.  Honest scope:
  abstract store-and-trace blocks, catch entry and
  yield as completion kinds only, the token-level
  `finally` parse and backend guard/copy lowerings
  beyond crossing order unmodelled; not a
  whole-language or Rust-level claim, limitations
  stay.

- xpcompiler MIR, codegen and incremental check: MIR is now a
  real CFG (`xpcompiler_mir` blocks/terminators/locals,
  `xpcompiler_mir_build` structured-flow lowering mirroring
  stage 0's XIL block shape, `xpcompiler_mir_dataflow`
  reachability + liveness; dead code after `return` is proven
  unreachable and never emitted), `xpcompiler_codegen_xil`
  emits that CFG as goto C++ (`--emit=xil`, `--dump-mir`) for
  the scalar/str/bool/float subset -- pulses, locals, globals,
  implicit main, if/while/for-range, calls, beam, f-strings --
  with unsupported constructs failing loudly by name, and
  checks are incremental by default (`xpcompiler_incremental`
  result cache in `.xpcompiler-cache/`, keyed by source +
  path + linked names + compiler version, `--no-incremental`
  to bypass; measured 0.400s -> 0.009s rechecking
  `library/string/string.xh`). Verified: 95 front-end tests
  pass (14 new MIR/dataflow/codegen/incremental), xpcompiler
  checks all 9 examples, all 30 stdlib modules and its own
  source clean, and examples 01/02 emitted through
  `--emit=xil` compile and run with output byte-identical to
  stage 0. Known limits: no forge/enum/probe/container/
  closure/`~link` codegen yet, so stage 2 (self-compile)
  still waits on codegen coverage and driver parity.

- xpcompiler codegen coverage: `xpcompiler_codegen_xil`
  (`--emit=xil`) now emits non-generic forges (spawn literals
  with named fields, field defaults, field assignment,
  structural equality/ordering, definitions in dependency
  order), non-generic enums (stage 0's tagged-union shape:
  `XpTag` + `std::variant` payload + `make_<Variant>`
  constructors) and probe/diverge (MIR scrutinee temp,
  enum/literal/wildcard arm tests, payload bindings including
  multi-field variants), on top of the scalar/str/bool/float
  subset. F-string interpolations now evaluate left to right.
  Generic forge/enum/pulse, nexus/impl, closures, containers
  and `~link` still fail loudly by name (example 03 stops at
  `~link "core"`). Verified: 102 front-end tests pass (7 new
  codegen), xpcompiler checks all 9 examples, all 30 stdlib
  modules and its own source clean, and forge/enum/probe
  programs emitted through `--emit=xil` compile and run with
  output byte-identical to stage 0.

- `finally` keyword (vision-book Appendix A, Phase 1 — the
  oldest missing keyword): `vortex { ... } [catch (e) { ... }]
  finally { ... }` runs the cleanup block on every exit path —
  fallthrough, `return`, `break`, `continue` and `?`
  propagation — on the transpiler (RAII guard), XIL/Lysogen
  (inlined copies in IR lowering, interleaved innermost-first
  with capsule exits) and LLVM backends, golden-tested with
  identical output. The return value is computed before the
  finally block runs, its names resolve in the enclosing scope,
  and a transfer escaping it is the new diagnostic XP2079
  instead of silently replacing the exit in flight; `panic`
  exits the process and does not run it. `catch` remains
  transpiler-only (LLVM rejects it, XIL/Lysogen do not lower
  it), and a bare `vortex { ... }` on the transpiler now emits
  a plain block instead of ill-formed C++ `try` with no handler.
- xpcompiler type inference and nexus selection: new
  `xpcompiler_infer` (unification with occurs check,
  literal-variable defaulting, generic instantiation) and
  `xpcompiler_trait_selection` (bound obligations, method and
  associated-function selection, impl validation, coherence,
  orphan rule) modules in the bootstrap pipeline, structured
  types and a declaration registry in `xpcompiler_middle`,
  and a rewritten `xpcompiler_hir_typeck` (checker/expr/call)
  driving them — generic parameters are pinned by explicit
  type arguments, the expected return type and the arguments,
  expected types propagate into initialisers, returns, spawn
  fields, probe arms and closures, and method calls resolve
  through inherent/nexus impls, type-parameter bounds and the
  builtin Vec/Map/Set/str tables. Diagnostics match stage 0
  code for code: XP2002 unknown function, XP2003 not
  callable, XP2004 arity, XP2012 bound not satisfied, XP2013
  generic argument mismatch, XP2015-XP2019 nexus/impl/method
  errors, XP2022 duplicate impl, XP2023 orphan impl, XP2042
  `?` on a non-Result/Option, XP2050 sized numeric mismatch,
  XP2057/XP2058 str methods, XP2059 indexing, XP2060 closure
  parameter, XP2065 mismatched types, XP2078 iterating a
  non-Vec; 42 inference tests join the front-end suite (81
  total), and xpcompiler still checks all 9 examples, every
  stdlib module and its own source clean, now with inferred
  types. Parser now keeps explicit generic call arguments,
  associated (`pulse`-marked) methods, inherent/generic
  impls and char literals. Design record with primary-source
  citations: `bootstrap/INFERENCE.md`. Known limits:
  declarations come from the module being checked, so a
  `~link`-ed stdlib pulse's signature is not loaded (its call
  returns unknown) and an obligation against a linked nexus
  is deferred unless an impl in the checked module satisfies
  it.

- Formal core, analyser Send/Sync layer: new
  `AnalyserSendSync` Lean module mechanizing the
  XP3015/XP3016/XP3019 capture judgement and the
  `thread_share` class — the parts conjunction
  behind the two-bit summary, the capture judgement
  in its exact check order (alias/raw/non-Send
  XP3016 before non-Sync or shared-mutated XP3019),
  the crossing judgement for Echo results and
  generic spawn arguments, the mutation scan with
  shadowing, the shared-closure and child-body
  walks with diagnostic de-duplication, the
  spawn-site table, and the three-point
  `thread_share` lattice with its auto-capsule
  gate.  Differential linkage
  `tests/formal/check_sendsync_linkage.py` (in
  `make check-formal`) pins fifty-two generated
  shapes against the real C++ analyser, including
  two gaps as they stand: an enum variant payload
  does not reach the summary, and a closure
  forwarded through a parameter is a trusted
  boundary.  Mechanized fragment only, not a
  whole-language claim; the limitations section
  stays.

- xpcompiler ownership checking: new `xpcompiler_borrowck`
  module (place/expr/checker, 867 lines) in the bootstrap
  pipeline after type checking — value copies by default, only
  `own` sinks move, scalars never move, partial places,
  branch/loop/probe state merging, reassignment
  re-initialises. Diagnostics match stage 0 code for code:
  XP3001 use after move, XP3002 double mutable borrow in one
  call, XP3003 mutation through a read-only `ref`, XP3004 loop
  move, XP3005 return `ref` to a local, XP3006 move borrowed
  into `own`, XP3007 stored borrow, XP3008 invalidated borrow
  or container iteration; 15 ownership tests in the front-end
  suite. Parser now keeps the `own` qualifier and
  `Vec<ref int>`-style generic qualifiers intact, and typeck
  diagnostics moved to their stage-0 codes (XP2065 type
  mismatch, XP2030 atom assignment). Known limits: callee
  signatures come from the module being checked, so an `own`
  parameter of a `~link`-ed stdlib pulse is not yet a move
  sink; capsule (XP3009), zone (XP3010–XP3014), task
  (XP3015–XP3019) and loan-liveness (XP3020/XP3021) checks are
  not ported yet.

- Bootstrap stdlib, diagnostics layer: new `diagnostics` module
  (`~link "diagnostics"`) — source maps and compiler-style
  diagnostic rendering in XPhage, so xpcompiler (and any tool
  that points at source text) no longer hand-rolls offset
  arithmetic and caret placement. Byte-offset `SourceSpan`
  [lo, hi), `SourceMap` with precomputed line starts
  (binary-search offset -> 1-based line/byte-column, reverse
  line/column -> offset as `Option`, line text/count), and a
  structured `Diagnostic` (code, `Severity`, message, span,
  optional secondary span, suggestion, help) rendered in the
  compiler's own two formats: the stage-0 block
  (`error[XP2001]: ...`, `--> file:line:col`, gutter snippet
  with `^` underline, multi-line and secondary-span forms) via
  `diagnostic_format`, and xpcompiler's one-line
  `file:line:col: error[XP2001]: ...` via
  `diagnostic_format_oneline`. Registered with the `~link`
  resolver, LSP module list and `--libs` catalog; undefined-name
  hints now point `diagnostic_*`/`Diagnostic` at the module.
  Golden coverage: `tests/golden/stdlib/diagnostics.xp`
  (independent Python oracle, line/column/caret positions
  computed from the source bytes), exact on transpiler, XIL,
  LLVM and Lysogen. Limits, stated plainly: no ANSI colour (the
  driver's layer), no secondary span in a different file, no
  JSON/LSP encoding, byte columns only (tabs not expanded).

- Bootstrap stdlib, file-discovery layer: new `glob` module
  (`~link "glob"`) — shell-style path patterns in XPhage, so
  xpcompiler source discovery (`**/*.xp`) and build tools no
  longer hand-roll wildcard matching. POSIX fnmatch syntax (`*`,
  `?` as one Unicode codepoint, `[...]` sets/ranges with
  `[!...]`/`[^...]` negation and POSIX `[[:alpha:]]` classes,
  `\` escapes) plus whole-segment `**` and nestable brace
  alternation `{a,b}` under a 512-alternative cap.
  `glob_match_name` is fnmatch (`*` crosses `/`);
  `glob_match_path` is segment-wise (`*` never crosses `/`, `**`
  spans zero or more segments); `glob_validate` reports the first
  syntax problem with its byte position; `glob_escape`,
  `glob_expand_braces`, `glob_static_prefix` and
  `glob_filter`/`glob_filter_names` cover the composable pieces;
  `glob_expand`/`glob_expand_in` expand against the filesystem
  sorted and de-duplicated, with the shell leading-dot rule
  (opt-out via `GlobOptions.include_hidden`), trailing-`/`
  directories-only, a missing literal root as an empty list and
  an unlistable existing directory as an `Err` rather than a
  silently partial list. Matching is iterative star-backtracking
  with memoised segment pairs, so stacked `*`/`**` stay
  polynomial. Registered with the `~link` resolver, LSP module
  list and `--libs` catalog; undefined-name hints point
  `glob_*`/`GlobError` at the module. Golden coverage:
  `tests/golden/stdlib/glob.xp` (independent Python oracle,
  pattern-to-regex translation cross-checked against
  `fnmatch.fnmatchcase` and `glob.glob` where the semantics
  coincide), exact on transpiler, XIL and Lysogen; full golden
  suite 663/663 on the transpiler. Limits, stated plainly: no extglob, no
  tilde/environment expansion, ASCII-only case folding,
  symlinked directories followed up to the depth-128 cap.

- Bootstrap stdlib, manifest layer: new `toml` module
  (`~link "toml"` — TOML 1.0 parse/serialize with tables, arrays
  of tables, dotted keys, all string forms, validated datetimes
  and the spec's redefinition rules as `Result<Toml, TomlError>`,
  deterministic sorted output) and new `semver` module
  (`~link "semver"` — strict SemVer 2.0.0 parse, precedence
  compare, bumps, and `^`/`~`/wildcard/range constraints), so a
  self-hosted compiler/XPM can read `xpm.toml` and resolve
  version requirements in XPhage itself. Both are registered
  with the `~link` resolver, LSP module list and `--libs`
  catalog. Golden coverage: `tests/golden/stdlib/toml_semver.xp`
  (Python `tomllib` + SemVer-spec oracle,
  `tests/gen/gen_toml_semver_tests.py`).

- xpcompiler (bootstrap compiler) front-end parity: the full
  surface grammar the examples and stdlib use (generic/declared/
  extern pulses, forges/enums, nexus/impl, implicit main,
  if/elif/else, for/range, probe/diverge, closures, spawn
  literals, tuples, index, `::` paths, generic calls, `?`,
  bitwise/shift, numeric suffixes, `flux`), transitive `~link`
  stdlib name loading and multi-file checking in the driver.
  Verified: front-end tests pass under stage 0, and xpcompiler
  checks all shipped examples, every stdlib module and its own
  source clean. `bootstrap/PARITY.md` tracks the remaining
  phases (ownership, inference, MIR, codegen, driver parity,
  stage 2) to full production parity. Stdlib gained identifier
  scanning (`str_take_ident`/`str_ident_end`/
  `str_is_ident_start_byte`/`str_is_ident_byte`) for the
  `~link` loader, with a golden test.

- Fresh `examples/` (hello, basics, forge/enums, collections,
  tasks, crypt, agent, JSON) and `samples/` (tri-modular todo,
  CSV report, bounded agent tool run), all verified against the
  current compiler by the new `scripts/check_examples.sh`. The
  `agent` stdlib module is now registered for `~link "agent"`
  resolution (it shipped unregistered, so no program could link
  it).

- `algo` undirected graph structure: `graph_components`
  (deterministic component order), `graph_bipartite_coloring`
  (`Option.None` on an odd cycle or self-loop), and
  `graph_cuts` / `graph_bridges` / `graph_articulation_points`
  (bridges and articulation points from one iterative Tarjan
  low-link DFS; parallel edges handled by edge id, one-sided
  adjacency listings read as undirected edges). Golden `algo3`
  checks all of it against a brute-force Python oracle
  (edge/node removal) on transpiler, XIL and LLVM.

- Networking + crypto next level (docs/net-crypt-next-level.md):
  crypt gains SHA3/BLAKE2 digests, HMAC-SHA512, AES-256-GCM and
  ChaCha20-Poly1305 AEAD with AAD, HKDF-SHA256, PBKDF2, scrypt
  password records (`password_hash`/`password_verify`),
  constant-time compare, HOTP/TOTP and JWT HS256; net gains
  TCP_NODELAY/keepalive options, URL/form/multipart encoding,
  auth header builders, exponential-backoff GET retry honouring
  Retry-After, token-bucket rate limiter, circuit breaker and
  Server-Sent Events parse/format/send. Golden tests use
  published known-answer vectors.

- Bootstrap stdlib layer for self-hosting: new `bytes` module
  (`~link "bytes"` -- ByteBuffer/ByteReader with endian fields,
  LEB128 varints + zigzag, length-prefixed framing, alignment,
  CRC-32 and FNV-1a, failure-atomic reads), plus `BitSet`,
  `Interner` and `Arena<T>` in `collections`. The `agent` module
  is now registered with the `~link` resolver, LSP module list
  and `--libs` catalog (it previously resolved to nothing), and
  declares its `string` dependency. Golden coverage:
  `tests/golden/stdlib/bytes_bootstrap.xp` (Python oracle).

- `wasm64-wasi` (memory64) target support in the compiler:
  `--backend=llvm --target=wasm64-wasi` codegen/object emission,
  width-matched runtime-archive lookup (`libxprt-wasm64.a`, never
  the wasm32 archive), `make xprt-wasm64`, and `wasm64-wasi`
  release packaging. Known gap: upstream wasi-sdk/wasi-libc ship
  no wasm64 sysroot yet, so the final link (and the runtime
  archive build) fail loudly in the SDK driver until they do;
  wasm32-wasi is unchanged and verified end to end.

- Formal core: analyser scope ∀-theorem — a new
  `AnalyserScope` layer module mechanizes the name
  resolution front half the loan and placeholder
  layers stood on (chosen over callee summaries,
  place-suffix construction and lambda capture
  regions because resolution is their foundation —
  a shadowed loan is a distinct loan only because
  resolution says so — and the symbol table is a
  pure frame chain).  Resolution is innermost-first
  with hiding, declaring replaces in the innermost
  frame and touches no other name, pushing changes
  nothing and popping a block restores resolution
  exactly (sibling blocks cannot see each other),
  the root frame is never popped, and frame names
  stay duplicate-free.  The diagnostic rules that
  read the chain are exact: XP2020 same-frame
  shadowing only (nested and root never warn),
  XP2001 unresolved, XP2062 a non-global variable
  from another boundary, XP2066 an initializer
  naming its own binding with no previous binding,
  XP2002/XP2003 callee resolution including a
  variable shadowing a pulse name, and the
  statement walk in analyser order (initializer
  before the binding exists, then warning, then
  replacement).  "Did you mean" is mechanized with
  its edit distance (zero exactly on equal names,
  symmetric, length bounds), threshold
  `max 2 (length / 3)`, kind filter, exact-name
  exclusion, closest-wins minimality, and the
  variable-then-function suggestion order.
  Thirty-six generated shapes are pinned against
  the real C++ analyser by
  `tests/formal/check_scope_linkage.py` in
  `make check-formal`, codes and suggested
  replacement.  Honest scope: root-frame contents
  are an input (declaration collection, duplicate
  top-level definitions, module/realm paths,
  method/field/type resolution and the
  boundary/global-storage classification are not
  mechanized), closure-typed variables are
  callable through their type in C++ and outside
  the entry model, within-frame suggestion ties
  are `unordered_map` order in C++ and list order
  here, edit distance is over characters versus
  C++ bytes (agreeing on ASCII), and callee
  summaries, place-suffix construction and lambda
  capture regions stay unmechanized; corpus
  differential, not a refinement proof.  Not a
  whole-language claim, the limitations section
  stays, no `sorry`.  Sources: Néron, Tolmach,
  Visser & Wachsmuth, ESOP 2015; Levenshtein,
  1966; Wagner & Fischer, JACM 1974.
- Formal core: analyser summary ∀-theorem — a new
  `AnalyserSummary` layer module mechanizes the
  callee summaries the loan and placeholder layers
  consumed as inputs (chosen over lambda capture
  regions because those are themselves summaries —
  `lambda_region_summary`, the closure-return and
  stores-via-closure fields — built on the pulse
  summary vocabulary).  The monotone fragment of
  `PulseSummary` is an equation system: direct body
  facts, call-site propagation through the argument
  mapping (return sources applied, not copied, so a
  swapped call swaps the source; a stored parameter
  is always also escaped; mutation only through a
  `mut_ref` argument; allocation propagates, a known
  callee's `calls_unknown` does not), conservative
  facts for an unknown callee (it may store its
  arguments and forward any borrow argument), and
  grow-only iteration from bottom summaries.  Proved
  for every program of direct facts and call sites:
  the derived facts are the least closed set (no
  fact without a finite derivation), iteration
  ascends, is sound at every step, finds every
  derived fact at some finite step, and a stable
  iteration is exactly the fixpoint; derivation is
  monotone and declaration-order independent; and
  with no direct or unknown-call facts nothing is
  derived however cyclic the call graph — pure
  recursion summarises to bottom, not unknown.
  Forty generated shapes are pinned against the real
  C++ analyser by
  `tests/formal/check_summary_linkage.py` in
  `make check-formal`, including a store chain
  deeper than the summary iteration cap, which
  found a real gap: the fixed iteration cap
  truncated propagation along a caller-first chain
  deeper than the cap, widening covered only the
  summaries changed in the final iteration, and the
  widened markers were not the store facts the
  capsule check reads, so a capsule escape through
  the chain head was silently accepted — the cap now
  exceeds the declaration count, widening covers
  every declaration and marks every parameter stored
  and mutated, and the shape reports XP3009.
  Honest scope: direct facts and call sites are
  inputs from the C++ body walk; the non-monotone
  closure-return / parameter-field / self-field /
  returned-receiver summaries, `stores_params_into`,
  `stores_params_via_closure`, `thread_share` and
  the aggregate region-source fields are not
  modelled, and place-suffix construction and lambda
  capture regions stay unmechanized; corpus
  differential, not a refinement proof.  Not a
  whole-language claim, the limitations section
  stays, no `sorry`.  Sources: Sharir & Pnueli,
  1981; Cousot & Cousot, POPL 1977; Reps, Horwitz &
  Sagiv, POPL 1995; Tofte & Talpin, TOPLAS 1998.

- Formal core: analyser lambda ∀-theorem — a new
  `AnalyserLambda` layer module mechanizes lambda
  capture regions, the client the summary layer
  left for it (the closure-return, parameter-field,
  self-field and returned-receiver summaries and
  `stores_params_via_closure` are built on the pulse
  summary vocabulary).  Capture analysis is
  free-variable collection with lexical scope
  (parameters, sequential declarations and
  `for`/`probe`/`vortex` bindings bind, a member
  access reads only its root, a nested closure
  contributes its captures as references here, a
  pulse boundary contributes nothing) plus
  classification against the symbol table (only a
  variable of known type from the same boundary, or
  global storage, is captured by value; a forge
  field default may capture only globals; XP2062
  before XP2060, qualifier stripped).  The region
  summary is an alias scan (each name may hold a
  set of parameter indices; declaration and
  rebinding replace the alias with the initializer's
  value flow; scalar reads flow nothing), and the
  capsule decision reads it: a capsule aggregate
  handed to a storing, unknown or
  conditionally-storing closure escapes (XP3009).
  Proved for every fragment body: collection is
  exact against its inductive reading, a bound name
  is never free, capture is transitive through
  nesting and shadowing exact, captures are
  duplicate-free in snapshot order and no parameter
  is captured; alias through declaration stores
  exactly what the source held, rebinding kills the
  alias, a field store into a tracked root stores
  nothing, an unknown callee stores every argument,
  and the via-closure forward stores exactly when a
  supplied closure is unresolvable or storing;
  visibility and the closure-return summary are
  exact, element-field summaries merge by
  intersection, and the capsule decision is exact
  per callee shape.  Fifty-two generated shapes are
  pinned against the real C++ analyser by
  `tests/formal/check_lambda_linkage.py` in
  `make check-formal`, including one conservative
  gap pinned as it stands: a forge field default
  closure is not tracked as a visible lambda, so
  calling one on a capsule aggregate reports XP3009
  even when it only reads.  Honest scope: fragment
  bodies, symbol resolution, known/builtin callee
  classification and visible-closure resolution are
  inputs from the C++ front half; closure type
  inference beyond the capture verdicts,
  `thread_share`, Send/Sync capture checks,
  `stores_params_into` region targets and
  place-suffix construction stay unmechanized;
  corpus differential, not a refinement proof.  Not
  a whole-language claim, the limitations section
  stays, no `sorry`.  Sources: Tofte & Talpin, POPL
  1994; Talpin & Jouvelot, JFP 1992; Minamide,
  Morrisett & Harper, POPL 1996.

- xpcompiler driver parity: `--target=<triple>` now
  follows the main compiler per backend (check/XIL
  ignore it, Lysogen accepts x86_64 and rejects other
  triples with the main compiler's errors, LLVM stamps
  the triple and passes it to clang, so an aarch64
  module assembles to an AArch64 object; 32-bit LLVM
  targets fail loudly by name instead of emitting the
  wrong architecture), the
  `link` subcommand links objects/archives with the own
  Lysogen linker (below), `--allocation-report`, `--unsafe-report`
  and `--layout-report` print the main compiler's
  report shapes, `--pgo-generate=`/`--pgo-use=`
  implement profile-guided layout and Vec presizing
  with the main compiler's profile format, and the LSP
  server gained hover, completion, go-to-definition,
  document/workspace symbols, formatting and
  incremental sync over byte-exact Content-Length
  framing. `-O`/`-O3`, `-v`, `--export=`, `--needed=`
  and `--library-path=` are honoured, and invalid
  `--zone=`/`--message-format=`/`--platform=` values
  get the main compiler's exact errors.

- xpcompiler gained the Lysogen XCU format and its own
  linker: `--emit=xcu` writes a stage-0-format XCU
  object (readable by both linkers -- objects cross-link
  in both directions with byte-identical program
  output), and `link` links XCU, ELF64 relocatable and
  `ar` archive inputs to an ELF executable with no
  system linker -- archive member pulling, strong/weak/
  common resolution, PLT/GOT/copy/TLS relocations,
  init/fini/preinit arrays, synthesized startup code,
  and `--platform=`/`--needed=`/`--interp=`/`--entry=`/
  `-l`/`-L` with the main compiler's semantics for Linux
  glibc/musl (x86_64 and AArch64 inputs), Android,
  FreeBSD, NetBSD and OpenBSD (AArch64 inputs). A Linux
  `build --backend=lysogen` now links its XCU object
  with the xprt archive through the own linker instead
  of the system cc, leaving `<out>.xcu` beside the
  executable as the main compiler does; `--emit=obj` and
  `--emit=xcu` append the extension to `-o` exactly as
  the main compiler does. Corrupt XCU fails with a named
  error. The standard library
  gained `str_from_bytes` (exact-bytes construction by
  pairwise merging), and `io_read` of a multi-megabyte
  binary file no longer takes minutes.

- xpcompiler's Lysogen backend now emits AArch64 machine
  code: `--backend=lysogen --target=aarch64-...` and
  `--emit=obj`/`--emit=xcu` with an AArch64 triple write
  EM_AARCH64 ELF and AArch64 XCU objects with the same
  construct coverage as x86_64 (scalar, forge/enum/probe,
  Vec/Map/Set, closures, `?`, vortex/catch/finally,
  extern including AAPCS64 HFA and by-reference
  composites, decimal/bigint/SIMD), and builds link with
  the own linker for Linux glibc/musl, Android and the
  BSDs given a target-architecture xprt archive
  (`XPHAGE_CROSS_XPRT`). Gated by running the native
  case list and examples 01-10 under qemu-aarch64
  byte-identical against the x86_64 build (target
  OpenSSL/display libraries aside); an HFA extern
  argument past v7 fails loudly by name.

### Changed

- Professional install/version messages, following the
  rustc/rustup convention: `xphage --version` now prints one
  machine-parseable line (`xphage 0.3.4`, no colour or
  banner) instead of the internal "Phases 1-4" banner, and
  the details moved to `xphage --version --verbose` (`-vV`:
  binary, host triple, release, backends, LLVM version).
  The installers (`scripts/install.sh`,
  `scripts/install.ps1`) now report each step rustup-style
  (`info: default host triple is ...`, downloading,
  checksum verified, installing, default toolchain) and end
  with an installed summary plus the exact PATH line (only
  when the bin directory is not already on PATH) and the
  `xphage --version` verification step. Internal roadmap
  wording ("Phase N") was also removed from user-facing
  output: `--help`, the allocation/layout/unsafe-surface
  reports, diagnostic explanations, and the LLVM backend
  error; `--help` now says PhageUI instead of the old Fusion
  name.

### Added

- xpcompiler now compiles the `|>` pipeline operator and
  tuple types/literals/destructuring on all three
  backends (XIL, LLVM, Lysogen), infers a generic method
  parameter bound only by its closure argument, and
  rejects beaming a tuple/forge/enum (XP2073) or closure
  (XP2067) as the main compiler does; the golden
  `closures_big`, `closures_tuple`,
  `generic_method_closure_infer` and `closures_sized`
  programs pass byte-identical against the main compiler
  on every backend.
- xpcompiler `--emit=ir` writes the XPIR text dump to
  `<out>.xpir` for the full surface the main compiler
  emits -- forge/enum/nexus/impl declarations, generic
  specialisations in the main compiler's sorted
  dependency order, closures with captures, containers,
  spawn/field/index, probe/diverge, for, pipeline,
  tuples, casts, f-strings, sized/decimal/bigint/SIMD
  literals, `?` propagation, finally/capsule exits,
  realm-qualified names, `~link` imports and
  bounds-check elimination -- byte-identical to the main
  compiler's dump on the gate probes and examples 01-10;
  the remaining shapes (a pending flux aggregate global
  initialiser, a lifted-closure environment name
  collision, async/quantum/emit/absorb/yield) fail
  loudly by name instead of dumping an approximation.
- xpcompiler `--allocation-report`, `--layout-report`
  and `--unsafe-report` now match the main compiler byte
  for byte on the gate probes and examples 01-10: the
  allocation report runs the region-summary fixpoint
  over the merged program (region signatures,
  stores/returns-closure/calls-unknown annotations,
  every escape class, automatic-capsule placement
  lines), the layout report lists the stdlib and
  demanded generic forge/enum specialisations with
  member-access counts, hot/cold and SoA candidates,
  FFI layout contracts and bounds-check proof counts,
  and the unsafe report counts f-string interpolation
  calls with the main compiler's stdlib path spelling.

### Fixed

- xpcompiler closure diagnostics now match the main
  compiler code and message for code: XP2063 (closure in
  a `flux`/`const`), XP2061 (top-level closure beside an
  explicit `pulse main`), XP2068 (generic pulse as a
  closure value, followed by XP2003 when called), XP2066
  (closure capturing itself), XP2065 (closure signature
  shape and parameter type), XP2064 (closure as a Map
  key or Set element), XP2003 (calling a literal-typed
  binding) and XP2004 (closure arity wording); the
  closure compile-fail goldens agree with the main
  compiler. The unused-binding lint (XP4001) is no
  longer emitted, as the main compiler never emits it.
- xpcompiler's XIL backend no longer rejects a method
  call on an inferred binding inside an f-string
  interpolation (example 10's SIMD `dot`): binding and
  declaration types are read from the module arena while
  an interpolation arena is emitted. The Lysogen backend
  likewise types a closure body that calls through a
  closure parameter instead of defaulting its return to
  void.
- xpcompiler operator precedence now matches the main
  compiler's Pratt levels: `&`, `^` and `|` bind tighter
  than `==` and shifts bind looser than `+`, so
  `a | 1 == 3` and `1 << 1 + 1` type-check and evaluate
  as the main compiler does (the golden
  `bitwise_precedence` program passes on all three
  xpcompiler backends); it previously reported XP2065.

### Fixed

- xpcompiler now accepts assigning a probe payload
  binding (or its fields), as the main compiler does;
  it previously reported XP2030.

- CI builds that failed on every push: the Lean formal job
  rejected its own "no `sorry`" comments (the grep exclusion
  was case-sensitive), the Lysogen harness rejected the
  `yield` hard error because the diagnostic says "not
  supported" where the harness grepped for "unsupported",
  the runtime did not compile on DragonFly BSD
  (`_POSIX_C_SOURCE` plus a hand-defined `__BSD_VISIBLE`
  hides `SA_RESTART`/`realpath` there; default header
  visibility is now used, as on OpenBSD), and generated
  C++ did not compile on NetBSD (its `<stdio.h>` defines
  `stdin`/`stdout`/`stderr` as macros, rewriting the
  process module's `ProcResult` fields; both C++ emitters
  now `#undef` them before emitting user names). The
  driver also honours `$CXX` for compiling generated C++
  (DragonFly's base `c++` is GCC 8, its port compiler
  g++13), and the decimal float conversion no longer
  needs `std::to_chars(double)`, which older standard
  libraries do not have.

### Removed

- The pre-v0.1.0 stub files in `examples/` and `samples/`
  (`phase*_*.xp0`, `streamx_core.xp0`, `titan_os_core.xp0`,
  `ai_core.xp0`, the fantasy `.xui` dashboards, and friends):
  they used syntax the compiler never accepted and described
  features that do not exist.

## [0.3.4] - 2026-12-31

### Added

- Formal core: analyser placeholder ∀-theorem — a
  new `AnalyserPlaceholder` layer module mechanizes
  the XP3021 illegal-subset check the loan layer
  left in the C++ solver's front half (chosen over
  lambda capture regions because, once the front
  half has built the subset graph and recorded flow
  sites, the XP3021 decision is a pure graph
  predicate plus two emission rules, while lambda
  capture is entangled with scope walking).  Origin
  classification is the solver's own (local +
  borrowed + named place is the illegal class; a
  direct local place is XP3005's report, not
  XP3021's), `illegalFlow` is a local-borrowed origin
  reaching the flowing value through subset edges,
  a conditional origin into a fresh origin is
  illegal exactly when a branch source is, and
  emission reports the first illegal,
  XP3005-unsuppressed site of each
  `(line, placeholder)` key.  Proved for every graph
  and site list: placeholder-to-placeholder flow and
  plain copies are legal, a local loan is illegal
  directly, through a reborrow chain and through a
  conditional origin with one local branch,
  illegality is monotone in edges and
  classification, emission is sound and complete for
  the first site of each key, emitted keys are
  duplicate-free, and a fully suppressed or fully
  legal site list emits nothing.  Twenty-nine
  generated shapes (local loan / parameter borrow /
  plain copy into assignment, parameter-field,
  storing-callee, placeholder-push, `self` and
  borrow-return sinks, reborrow and conditional
  origins, XP3005 suppression, dedup) are pinned
  against the real C++ analyser by
  `tests/formal/check_placeholder_linkage.py` in
  `make check-formal`.  Honest scope: the subset
  graph, origin classification, flow-site recording,
  XP3005 line set and boolean oracle are front-half
  inputs; name resolution, scopes/shadowing, callee
  summaries, place-suffix construction and lambda
  capture regions stay unmechanized, subset edges
  body-wide as in the solver; corpus differential,
  not a refinement proof.  Not a whole-language
  claim, the limitations section stays, no `sorry`.
  Sources: Polonius loan/relation rules; Rust RFC
  2094; Jung et al., RustBelt, *POPL* 2018; Weiss et
  al., Oxide, arXiv:1903.00982.
- Formal core: analyser loan ∀-theorem — a new
  `AnalyserLoan` layer module mechanizes the XP3020
  borrow-loan analysis the straight-line event core
  did not model: backward, location-sensitive loan
  liveness over a statement tree (branches join by
  union, loops by least fixpoint, reassignment
  kills), the invalidation check masked where an
  earlier kill on every path means later uses belong
  to the fresh loan, origin sets as subset-edge
  closure (reborrow and conditional origins union),
  and the must-reassign kill that retires the old
  origin at a join.  Proved for every tree: liveness
  and the check are monotone, the loop transfer is
  the least fixpoint of its equation (the back edge
  keeps a loan used at the body top live at a
  mutation at the body bottom), a dead loan cannot
  be invalidated (mutation after the last use is
  legal), a must-kill makes liveness independent of
  what follows, the loan is live exactly from issue
  to last use, and origin membership is exactly
  subset closure, unioned without a must-kill and
  retired by one.  Twenty-nine generated shapes are
  pinned against the real C++ analyser by
  `tests/formal/check_loan_linkage.py` in
  `make check-formal`.  Honest scope: one loan
  identity over an abstract tree; name resolution,
  scopes/shadowing, callee summaries, placeholder
  origins (XP3021), lambda capture regions and
  const-bound loop guarantees stay in the C++
  solver's front half, subset edges body-wide as in
  the solver; corpus differential, not a refinement
  proof.  Not a whole-language claim, the limitations
  section stays, no `sorry`.  Sources: Rust RFC 2094
  (non-lexical lifetimes); Polonius loan analysis;
  Jung et al., RustBelt, *POPL* 2018; Weiss et al.,
  Oxide, arXiv:1903.00982.
- Formal core: C++ emitter aggregate/variant/Vec
  lowering linkage — a new `BackendEmitterLink`
  layer module models what the transpiler actually
  emits (`forge` as a struct with fields in
  declaration order and fieldwise equality,
  `spawn` as default-construct plus assignments in
  written order, `enum` as `XpTag` plus
  `std::variant` with monostate/single/tuple
  alternatives, construction as `make_<Variant>`
  writing tag and `in_place_index` together,
  `probe` as a first-match if/else chain whose
  guarded `std::get<idx>` reads back exactly the
  constructed payload, `Vec<T>` as `_xp_vec`
  value semantics with bounds-checked
  get/set/pop) and proves it for every modelled
  shape: type lowering preserves field/variant
  names, order and payload arity
  (`cppFieldsOf_names`, `cppVariantsOf_names`),
  spawn reads are last-assignment-wins with other
  fields untouched (`getField_assignFields`,
  `getField_setField_other`), tag/index agreement
  and probe first-match/wildcard/no-match
  (`variantPayloadAt_makeVariant_self`,
  `probeVariant_no_match`), and Vec
  push/get/set/pop/len with out-of-range exactly
  the panic (`vecGet_eq_none_iff`,
  `vecGet_set_self`/`vecGet_set_other`,
  `vecPop_push`, `vecVec_wf_iff`). A 24-row
  linkage table of exact emitted-C++ fragments
  is checked against the real emitter's
  `--emit=cpp` output by
  `tests/formal/check_emitter_linkage.py` (run
  by `make check-formal`), which also builds and
  runs the corpus program and self-tests that a
  flipped fragment is caught. Honest scope: a
  finite corpus and fragment table in
  translation-validation form, not a proof that
  the emitter refines the model on every program;
  scalar int/bool/str payloads in the type model,
  float/char/closure fields, generics, impl
  methods, hash emission, Map/Set,
  capacity/growth, padding/layout and the other
  backends' emitters stay outside. Not a
  whole-language claim, the limitations section
  stays, no `sorry`. Sources: Pnueli, Siegel &
  Singerman, TACAS 1998; Leroy, CACM 52(7),
  2009; Appel, *Modern Compiler
  Implementation*, 1998, and Appel & Jim, POPL
  1989; cppreference, "std::variant" (C++17).
- Formal core: analyser join ∀-theorem — a new
  `AnalyserJoin` layer module mechanizes the merge the
  C++ analyser runs where control flow rejoins
  (`snapshot_moved` / `restore_moved` / `join_moved`
  for `if`/`elif`/`else`, `while`, `for` and `probe`),
  which the straight-line ownership machine did not
  model.  Every alternative starts from the entry
  snapshot; the join restores the entry state and folds
  in each reachable end state — moved and
  borrow-invalidated by disjunction, moved places by
  union — excluding alternatives that always return,
  with the not-taken entry path joining when there is
  no `else`/wildcard and the zero-iteration entry path
  joining after a loop.  Proved for all snapshots, end
  lists and binding ids: the join is the least upper
  bound of entry and reachable ends
  (`joinMoved_least`), exact moved/invalidated/places
  characterisations, alternative order and nested
  joins do not change the merged state, a place is
  usable after the join exactly when usable on every
  path, an all-returning branch joins to the entry
  state, and reading after a branch join is accepted
  exactly when live at entry and moved on no
  fall-through path (`branch_join_read_iff`, rejection
  XP3001 by name).  The precision limit is stated as a
  theorem: moved at entry stays moved after the join
  even if every arm reinitialises it.  Twenty generated
  shapes are pinned against the real C++ analyser by
  `tests/formal/check_join_linkage.py` in
  `make check-formal` (which also fixes the ownership
  linkage script's Lean table path after the module
  split).  Honest scope: `alwaysReturns` is a boolean
  input, not the mechanized `stmt_always_returns`
  recursion; spans, borrow liveness, scopes and
  shadowing stay outside; corpus differential, not a
  refinement proof.  Not a whole-language claim, the
  limitations section stays, no `sorry`.  Sources:
  Kildall, *POPL* 1973; Cousot & Cousot, *POPL* 1977;
  Weiss et al., Oxide, arXiv:1903.00982.
- Stdlib: `mmap` module — memory-mapped files with
  bounds-checked byte access (`~link "mmap"`,
  `library/mmap/mmap.xh` over six `xprt_mmap_*`
  primitives: POSIX `mmap`/`msync`/`munmap`,
  `MAP_SHARED`). `mmap_open_read` /
  `mmap_open_read_write` map an existing file at its
  current size, `mmap_create(path, len)` creates or
  truncates to exactly `len` bytes and maps read-write,
  `mmap_len` is fixed at open time, `mmap_get` /
  `mmap_set` are zero-copy single bytes checked in the
  runtime against that length (no raw pointer ever
  escapes; a forged or stale handle panics by name, like
  `filelock`), `mmap_read_slice` / `mmap_write_slice`
  copy binary-safe windows all-or-nothing, `mmap_flush`
  waits for write-back (`msync` `MS_SYNC`; read-only is
  Ok), and `mmap_close` unmaps exactly once after syncing
  read-write mappings. This is the random-access shape
  `io`'s whole-file read/write cannot give a package
  index, build cache or object file. Honest scope,
  documented in the module: the length never resizes
  (close, extend, remap); empty and non-regular files are
  refused; another process truncating the file under a
  live mapping raises SIGBUS on touch past the new end —
  inherent to mmap, pair with `filelock` when writers
  must be excluded; at most 64 mappings per process;
  POSIX only — Windows (`CreateFileMapping` not
  implemented yet) and WASI opens are `Err(other)` naming
  the platform, never a fake in-memory copy. Golden
  `mmap_basic` (8192-byte pattern checksum, Python
  oracle; slice patch persistence across close/reopen;
  bounds/read-only/empty/directory/missing error kinds)
  exact on transpiler/XIL/LLVM/Lysogen. Sources:
  `mmap(2)` / `msync(2)` / `munmap(2)` (Linux
  man-pages), POSIX.1-2017 `mmap`/`msync`.

- Stdlib: `signal` module — OS signals as pollable
  counters, never handler callbacks (`~link "signal"`,
  `library/signal/signal.xh` over five `xprt_signal_*`
  primitives: `sigaction`/`SA_RESTART` on POSIX, CRT
  `signal()` on Windows). The runtime handler only bumps a
  `volatile sig_atomic_t` counter — the one
  async-signal-safe thing — and the program polls where its
  state is consistent: `signal_watch` /
  `signal_pending` / `signal_count` / `signal_take` /
  `signal_clear` / `signal_wait_timeout` (monotonic
  deadline), the clean-shutdown pair
  `signal_watch_shutdown` / `signal_shutdown_requested` /
  `signal_take_shutdown` (SIGINT+SIGTERM, SIGINT wins),
  `signal_ignore` / `signal_default` (default clears the
  count), `signal_raise` (to self), `signal_name` /
  `signal_from_name`, `signal_supported`, and twelve
  canonical `SIGNAL_*` ids (INT/TERM/HUP/QUIT/USR1/USR2/
  PIPE/ALRM/CHLD/WINCH/TSTP/CONT — XPhage ids, not OS
  numbers, which differ by platform; no KILL/STOP, they
  cannot be caught). This replaces the signal declarations
  `os` removed for having no safe handler story. Honest
  scope, documented in the module: standard signals do not
  queue, so counts are deliveries observed, a lower bound
  on arrivals; polling latency is the program's choice and
  blocking runtime calls resume after the handler, noticed
  at the next poll; one disposition per signal per process;
  Windows has SIGINT/SIGTERM only (CRT emulation, SIGTERM
  raise-only in practice) and the rest are `Err(other)`;
  WASI has no signals, all `Err(other)`. Golden
  `signal_basic` exact on transpiler/XIL/LLVM/Lysogen,
  external SIGINT/SIGTERM delivery to a running program
  verified, Windows path MinGW syntax-checked, not run.
  Sources: `sigaction(2)` / `signal-safety(7)` (Linux
  man-pages), POSIX.1-2017, Microsoft Learn `signal` /
  `raise`.

- Stdlib: `filelock` module — advisory whole-file locks
  between processes (`~link "filelock"`,
  `library/filelock/filelock.xh` over two `xprt_lock_*`
  primitives: `flock(2)` on POSIX, `LockFileEx` on
  Windows). `filelock_exclusive` / `filelock_shared`
  block until granted; `filelock_try_exclusive` /
  `filelock_try_shared` return contention as
  `Ok(None)`, never an error (the single-instance
  shape); `filelock_exclusive_timeout` /
  `filelock_shared_timeout` retry with backoff until a
  monotonic deadline; `filelock_release` unlocks
  exactly once (a stale or forged handle panics by
  name, generation-checked like task/process handles);
  `filelock_probe` snapshots whether an exclusive lock
  is held. The lock file is created when missing and
  the OS releases the lock when the holder exits, crash
  included. Honest scope, documented in the module:
  POSIX locks are advisory and belong to the open file
  description (a second acquire in the same process
  contends; no re-entrancy, no atomic upgrade, no
  fairness); Windows locks are mandatory for other
  handles' I/O, so a dedicated `.lock` file is the
  contract; local files only (network filesystems may
  emulate or lack `flock`); at most 64 locks held at
  once; WASI acquires are `Err(other)` naming the
  sandbox. Golden `filelock_basic` exact on
  transpiler/XIL/LLVM/Lysogen, cross-process contention
  verified against a Python `flock` holder, Windows
  path MinGW syntax-checked, not run. Sources:
  `flock(2)` (Linux man-pages; OpenBSD/FreeBSD);
  Microsoft Learn, `LockFileEx`/`UnlockFileEx`.

- Formal core: nested heap value ∀-theorem — a new
  `BackendNestedHeap` layer module mechanizes
  vectors whose elements are themselves heap
  values to any depth (`Vec<Vec<T>>` and deeper),
  where the heap layer below it allowed flat
  sum/record elements only. The element shape is
  recursive (`NHShape`); an inner vector is one
  address slot of its outer cell, so the same five
  heap instructions run the compiled code
  unchanged. Shape soundness, heap
  well-formedness, append-only evaluation and
  compilation preservation are proved for every
  well-shaped expression, function table,
  environment, stack, frame stack, code placement
  and related heap whenever the source evaluates
  within its fuel (`compileNH_preserves`; whole
  programs halt holding exactly the value's slots,
  `compileNH_program_halts`). Honest scope: the
  modelled heap is persistent — push/set allocate
  a fresh cell where surface `Vec` mutates in
  place, so value semantics agree and space
  behaviour does not; an inner address may be
  shared by several outer cells, with no
  acyclicity or reachability claim; out-of-range
  get/set does not evaluate, where the surface
  panics; strings, closures and FFI are still not
  elements, and the C++ emitter's `Vec` lowering
  is not linked here. Not a whole-language claim,
  the limitations section stays, no `sorry`.
  Sources: Reynolds, *Separation Logic*, LICS
  2002; Leroy, CACM 52(7), 2009; Pierce, *Types
  and Programming Languages*, 2002, ch. 20.

- Formal core: parser statement-form ∀-theorem — a
  new `ParserStmtForms` layer module mechanizes two
  statement forms the declaration/block layer left
  outside: `probe`/`diverge` pattern matching
  (`probe subject { diverge Pattern -> body … }`, the
  subject a full expression, arm bodies a block, one
  modelled keyword statement (`beam`/`return`/
  `break`/`continue`) or an expression; patterns the
  wildcard `_`, a bare binding, a qualified
  enum-variant pattern with payload bindings
  (`Shape.Circle(r)`, `Geo::Shape::Circle(r)`), and
  string/integer/float/char/bool literals with an
  optional leading `-`) and `vortex`, the try/catch
  statement (`vortex { body }` with an optional
  `catch`, `catch { body }` or `catch (e) { body }`
  clause). Blocks are this layer's statement
  sequences, so the two forms nest inside each other;
  every other statement is the declaration/block
  layer's parser unchanged. Progress, remainder and
  well-formedness are proved for every token list and
  fuel (`parseXStmtF_spec`, `parseXBlockF_spec`,
  `parsePatternF_spec`). Honest scope: grammar only —
  pattern exhaustiveness/usefulness, binding scope
  and types, runtime matching and exception
  semantics, the other statement-keyword arm bodies,
  a `probe` inside an `if`/`while`/`for` or
  declaration body, and the remaining statement forms
  stay outside; surface error recovery (an arm
  without `diverge`, a `=>` arrow) is a definite
  `none` here. Not a whole-language claim, the
  limitations section stays, no `sorry`. Sources:
  Aho, Lam, Sethi & Ullman, 2nd ed., 2007, §4.4;
  Maranget, *Proc. ACM SIGPLAN Workshop on ML*, 2008;
  The Rust Reference, "Patterns" and "`match`
  expressions"; ECMA-262, §14.15.
- Stdlib: new `process` module (`~link "process"`) — argv
  subprocesses with no shell, the form a compiler driver needs
  and `os_exec`/`os_capture` shell strings cannot give:
  `proc_run`/`proc_run_stdin`/`proc_run_in`/`proc_run_timeout`
  return `Result<ProcResult, IoError>` (exit code, or `-N` on
  signal death; stdout and stderr captured separately and
  exactly, binary-safe; `timed_out` flag when the deadline
  SIGKILLs the child), and `proc_spawn` -> `Child` with
  `proc_communicate` (stdin fed while stdout/stderr drain
  concurrently via poll, so a full pipe cannot deadlock),
  `proc_wait`, `proc_try_wait` (status cached), `proc_kill`
  (`Ok(false)` when already exited) and `PROC_SIG_*`
  constants. Arguments reach the program exactly as written —
  spaces, quotes and `$` uninterpreted — and a missing program
  is `Err(not_found)` at spawn, reported by the child through
  an error pipe, never a fake exit 127. Handles are
  generation-checked (consumed/forged panics by name), the
  same XPhage source runs on transpiler/XIL/LLVM over
  fork/execvp primitives in xprt, and the golden suite checks
  exact values on all three backends. Honest limits: POSIX
  only (Windows/WASI spawn returns `Err(other)` naming the
  platform; the `os` shell forms remain there), no per-child
  environment map (inherits — set with `os_env_set` first),
  no process-group kill, no streaming pipe API, and dropping
  a `Child` without waiting leaks the handle slot.
- Stdlib: new `clock` module (`~link "clock"`) — monotonic
  time, the interval clock a compiler driver / build tool
  needs and the `os` wall clock (`os_time_ms`/`os_time_ns`,
  steppable by NTP or a manual change) cannot be:
  `clock_now` -> `Instant`, `clock_elapsed_ns/us/ms`, raw
  `clock_monotonic_ns/us/ms`, exact `clock_since_ns`/
  `clock_add_ns` arithmetic, deadlines
  (`clock_deadline_after_ns/us/ms`, signed
  `clock_remaining_ns`, `clock_expired`, `clock_sleep_until`),
  precise `clock_sleep_ns`/`clock_sleep_us` that sleep at
  least the requested interval, and `clock_resolution_ns`.
  Same XPhage source on transpiler/XIL/LLVM over three
  `xprt_clock_*` primitives (`CLOCK_MONOTONIC` + `nanosleep`
  resumed on the EINTR remainder on POSIX,
  QueryPerformanceCounter on Windows with Sleep for the bulk
  of a sleep and a counter spin for the final ~2 ms
  remainder instead of rounding up to a ~15.6 ms timer tick).
  Golden suite checks monotonic/at-least/deadline invariants
  and exact arithmetic on all three backends. Honest limits:
  the epoch is unspecified (only differences inside one run
  mean anything), reported resolution is granularity not a
  wake-up promise (scheduling can always overshoot a sleep,
  never undershoot), and whether suspended time counts is
  the platform clock's choice (Linux `CLOCK_MONOTONIC`
  excludes it, Windows QPC includes it).
- Fixed: `os_sleep`/`chronos` could sleep short and, on
  Windows, forever — POSIX `nanosleep` was not resumed after
  EINTR, so a signal handler running mid-sleep cut it short,
  and a negative argument reached Windows as
  `Sleep((DWORD)-1)` = `Sleep(INFINITE)`. Both paths now
  resume/guard: a non-positive sleep returns immediately on
  every platform.

- Formal core: parser declaration/block ∀-theorem — a
  new `ParserDeclBlock` model mechanizes the generic
  declaration grammar and lambda block bodies: the
  `<T: Ord + Clone, U>` type-parameter list with the
  split `>>` close, field declarations (`self`,
  annotation, default value), `pulse` (async,
  anonymous, generic), `forge`, `enum` with payload
  variants, qualified block `realm`, `nexus`, inherent
  and nexus `impl` with plain and `pulse`-form methods,
  and the single-signature `extern` form; a statement
  layer (`atom`/`shadow`/`const`/`global`/`flux`,
  `if`/`elif`/`else`, `while`, `for .. in`, `return`
  with the surface's optional value, `break`/
  `continue`, `beam`, `use`, expression statements,
  declarations as statements) and blocks with optional
  semicolons; and the full lambda form with a block or
  greedy expression body. Progress, remainder and
  well-formedness are proved for every token list and
  fuel (`parseDeclF_spec`, `parseStmtF_spec`,
  `parseBlockF_spec`, `parseLambdaFullF_spec`).
  Honest scope: the remaining statement forms, tuple
  destructuring, the file-scope `realm` and `extern`
  block forms, lambda parameter defaults, a `self`
  receiver expression and a block lambda nested in an
  expression stay outside; surface error recovery is a
  definite `none` here. Not a whole-language claim,
  the limitations section stays, no `sorry`.

- Formal core: backend currying (partial
  application) ∀-theorem — a new `BackendCurry`
  layer module mechanizes two-argument currying
  over the closure machine, closing that layer's
  "no currying" gap for the two-argument case: a
  `clos2` value (code tag plus flat captured
  scalars, snapshot by value) partially applied
  with `papp` builds a first-class `part` value
  storing the first argument beside the captures
  without dispatching, and `app2` dispatches on the
  stored tag into the same lambda table, entering
  the body with `arg2 :: arg1 :: captures`. No new
  machine instruction: `app2` is the existing
  indirect dispatch `callInd (w+1)` and `papp`
  compiles to a slot shuffle (park, reload in
  partial-value layout, unbind). A branch-chosen
  `clos2`, a let-bound partial value read back with
  `partVar` and reused for several second
  arguments, and snapshot semantics are covered.
  Preservation is proved for every well-shaped curry
  expression, function table, integer-bodied lambda
  table, environment, stack, frame stack and code
  placement whenever the source evaluates within
  its fuel (`compileCurry_preserves`; whole
  programs halt holding exactly the value's slots,
  `compileCurry_program_halts`; beta/uncurrying
  `curryEval_app2_papp_lam2`). Honest scope:
  exactly two arguments (no re-partial-application,
  no general closure-returning body, no
  three-or-more argument chain), flat scalar
  arguments/captures only, sum/heap layers not
  combined, strings and the C++ emitter's currying
  lowering outside; not a whole-language claim, the
  limitations section stays, no `sorry`. Sources:
  Schönfinkel, *Math. Ann.* 92, 1924; Curry & Feys,
  *Combinatory Logic* vol. I, 1958; Reynolds, Proc.
  ACM Annual Conference 1972; Appel & Jim, POPL
  1989; Leroy, *CACM* 52(7), 2009.

- Formal core: parser lambda/generics ∀-theorem — a
  new `ParserLambdaGenerics` model mechanizes the two
  remaining expression forms of the surface Pratt
  loop: lambdas (`|x: int, y|` / `||` parameter lists,
  optional parameter and `-> Type` return annotations,
  a body greedy at `Prec::Assign`, `|`/`||` still
  binary after a left side) and explicit generic type
  arguments, where the surface token lookahead over
  `< ... >` (type-name tokens only, angle depth with
  `>>` counting two, matching `>` followed directly
  by `(`) decides between a generic call
  (`zero<int>()`, `Realm::make<str, int>(x)`, nested
  `>>` closers split) and the comparison operator
  (`a < b`, `a < b > c`; the documented `a < b > (c)`
  ambiguity reads as a call). Type names mirror
  `parse_type_name` (qualified, builtin, `pulse(T) ->
  U`, tuple, `own`/`ref`/`mut_ref` modes), and call
  arguments and index expressions are now full
  expressions, so lambdas and postfix chains nest
  inside arguments. Progress, well-formedness and
  maximality are proved for every token list, fuel
  and minimum precedence (`parseLExprF_progress`,
  `parseLExprF_wf`, `parseLExprF_maximal`), and the
  lookahead is specified for every depth and token
  list (`genScan_spec`). Honest scope: lambda block
  bodies, parameter defaults, `spawn Box<int> { }`,
  generic declarations and raw-pointer type names
  stay outside; not a whole-language claim, the
  limitations section stays, no `sorry`.

- Formal core: backend FFI (extern call) ∀-theorem —
  the `BackendControl` model gains an FFI layer
  (`EExpr`/`EInstr`) closing its "no FFI" backend gap
  for scalar extern calls: a declared signature
  (`ForeignSig`) gives each foreign id its arity, the
  foreign side is a table (`ForeignTable`) from the
  marshalled argument slots to an optional result slot
  (`none` is foreign failure or an unknown id), and a
  well-formed table (`ForeignWF`) only ever answers at
  its declared arity, so an undeclared id always
  fails. Arguments compile left to right, one flat
  integer slot each, last argument on top, and one new
  instruction (`callExt id arity`) pops exactly the
  declared arity of slots, restores source order for
  the foreign table, and pushes the single result
  slot, leaving the caller stack below the argument
  frame untouched. The marshalling width comes from
  the declared signature, as a prototype drives a real
  FFI call, so preservation is proved for every
  signature, foreign table, well-formed expression
  (`EExprWF`: every extern site supplies exactly its
  declared arity), code continuation and caller stack
  whenever the source evaluates within its fuel
  (`compileE_preserves`; whole programs halt holding
  exactly the result slot, `compileE_program_halts`).
  Foreign failure and a call to an undeclared id fail
  on both sides (`compileE_extern_failure`,
  `compileE_extern_undeclared`), literal arguments
  reach the foreign side in source order
  (`eEval_extern_lits`), nested extern calls marshal
  the inner result as an outer argument slot, and an
  ill-formed-arity site is outside the theorem — the
  machine would consume caller slots, shown by
  example. Honest scope: scalar integer arguments and
  one scalar result only (no strings, pointers,
  aggregates, floats, variadic calls or struct
  returns); the foreign side is an opaque pure
  function, so no callbacks or re-entry into XPhage,
  no foreign side effects or state, and no ownership
  transfer across the boundary; the real C ABI
  (registers, alignment, calling convention, symbol
  resolution) and the C++ emitter's extern lowering
  are outside, as is combining this layer with the
  heap/closure layers; not a verified compiler, not a
  whole-language claim, limitations stays, no `sorry`.
  Sources: Matthews & Findler, ACM *TOPLAS* 31(3),
  2009 (multi-language boundaries); Patterson & Ahmed,
  *Proc. ACM Program. Lang.* 3 (ICFP), 2019
  (correctness with foreign components); Leroy, *CACM*
  52(7), 2009.
- Formal core: parser prefix address-of/dereference
  ∀-theorems — a `ParserPrefixRef` model in
  `tests/formal/lean/XPhageCore.lean` of the
  precedence-climbing loop with the full surface
  prefix set, closing the gap the
  `ParserPostfixBinary` model left open: `parse_prefix`
  in parser.cpp also takes `&` (address-of, for FFI
  out-parameters) and `*` (dereference of a raw
  pointer), each recursing at `Prec::Unary` (14) like
  `-`/`!`/`~`, so a postfix layer at 15 is gathered
  inside the operand while a binary operator after it
  combines outside, and the same glyphs stay binary
  after a completed left side. Proved for every token
  list, fuel and minimum precedence: successful parses
  strictly advance and the loop never goes backwards
  (`parseRExprF_progress`, `parseRContinueF_progress`),
  produced trees are well-formed with binary nodes
  never carrying a postfix operator and unary nodes
  carrying one of `-`/`!`/`~`/`&`/`*`
  (`parseRExprF_wf`), and with fuel exceeding the
  token count the remainder head is not consumable at
  the current minimum precedence except for a dot with
  no field (`parseRExprF_maximal`), so the chain is
  maximal in this loop too
  (`parseRExprF_not_startsSimplePostfix`); shape
  theorems pin `&a.b`, `*p.field?`, `&a + b`,
  `a + &b.c`, `-&a.b`, `&*p`, `a & *b` and `*p = q`
  for all names. Postfix or prefix `&`/`*` nested
  inside call arguments/index expressions, lambdas and
  generics stay outside. Sources: Pratt, *POPL* 1973;
  ISO/IEC 9899:2011 (C11) §6.5.2–6.5.3. Not a
  whole-language claim, limitations stays.

- Formal core: backend closure (defunctionalization)
  ∀-theorem — the `BackendControl` model gains a
  closure layer (`KExpr`/`KVal`/`KShape`) over the
  sum layer, closing its "no closures" backend gap:
  a closure value is a code tag slot on top of its
  captured environment flattened into slots (flat
  integer captures, snapshot by value at creation,
  last capture nearest the tag), creation builds the
  captures then pushes the tag, and application is
  one new indirect-call instruction (`callInd w`,
  `w` the static capture width) that pops the
  argument, the tag and the capture slots, looks
  the tag up in the compiled lambda table at run
  time, and enters that body with environment
  `arg :: captures` (`var 0` the argument,
  `var (i+1)` capture `i`) over the explicit frame
  stack, returning by `ret`. Compiled sum-layer
  segments embed into the closure machine
  instruction-for-instruction with the simulation
  transfer proved as for the heap machine
  (`kSteps_embedded_segment`), shape soundness
  (`kEval_shapeOf`, under a well-shaped lambda table
  whose bodies are integer-shaped) and the slot
  count law (`kSlots_length`) tie compile-time
  capture widths to the run-time layout, and the
  beta laws hold at source level
  (`kEval_app_lam`, `clos_capture_projection`,
  `kEval_letK_closVar_app`): a branch-chosen,
  let-bound-and-reconstructed (`closVar`), or
  body-created closure dispatches by its run-time
  tag, and a body recreating its own tag with
  updated captures is recursion by re-creation,
  bounded by fuel. Proved for every well-shaped
  closure expression, function table, lambda table,
  environment, stack, frame stack and code
  placement: whenever the source evaluates within
  its fuel, the compiled segment steps to just past
  itself with exactly the value's slots pushed and
  environment/frames restored
  (`compileK_preserves`; whole programs halt
  holding exactly those slots,
  `compileK_program_halts`). Honest scope: lambda
  bodies return an integer (no general
  closure-returning body; two-argument currying is
  the separate BackendCurry layer above), captures
  are flat
  scalars only (no captured aggregate, closure or
  heap value, no self-referential closure cell),
  the heap-vector layer is not combined with this
  one (no vector of closures, no captured vector),
  and FFI, strings and the C++ emitter's closure
  lowering are outside; not a verified compiler,
  not a whole-language claim, limitations stays,
  no `sorry`. Sources: Reynolds, Proc. ACM Annual
  Conference 1972 (defunctionalization); Appel,
  *Modern Compiler Implementation*, 1998, and
  Appel & Jim, POPL 1989 (closure conversion);
  Leroy, *CACM* 52(7), 2009.
- Stdlib `io`/`os` remaining driver gaps (self-hosting
  preparation): `os_env_all` (every environment variable as a
  snapshot `Map<str, str>`; later set/remove calls do not change
  it, set-but-empty stays present, values exact including `=`
  and newlines), `io_permissions`/`io_set_permissions` (POSIX
  mode bits as one int with `IO_PERM_*` constants -- 420 is
  0644, 493 is 0755; out-of-range modes are
  `Err(invalid_input)`, never masked), `io_read_link` (the
  stored target exactly as written, broken links included;
  `Err(invalid_input)` for a non-link), `io_create_symlink`
  (dangling targets allowed, `Err(already_exists)` when the
  link path is taken), and `io_set_mtime_ms` (stamp a file's
  modification time, access time preserved on POSIX; negative
  times refused, since `io_mtime_ms` cannot report them).
  Honest Windows limits, documented in `io.xh`: permissions
  honour only the owner-write/read-only bit (reported back as
  292/438), `io_read_link` is `Err(other)` there (stored-target
  readback not implemented), symlink creation needs Developer
  Mode or elevation, and mtime setting is one-second resolution
  and also sets the access time. New xprt primitives
  (`xprt_fs_permissions`/`_set_permissions`/`_read_link`/
  `_create_symlink`/`_set_mtime_ms`, `xprt_sys_env_snapshot`
  with key/value accessors); golden-checked with exact values
  and error kinds (`io_os_meta2`).

- Formal core: backend heap-vector ∀-theorem —
  the `BackendControl` model gains a heap layer
  (`HExpr`/`HVal`/`HShape`) on top of the sum
  layer, closing its "no heap aggregates" gap for
  vectors: a vector value is one address slot, its
  cell is a length header followed by the elements'
  flattened slots (last element on top, so length
  works even for zero-width elements), and literal,
  push, dynamic-index get/set and length compile
  to five new heap instructions (`alloc`,
  `pushElem`, `getElem`, `setElem`, `vecLen`) over
  the existing control-flow machine embedded
  instruction-for-instruction, with backward-jump
  and no-return safety proved for every earlier
  layer so embedded segments keep their targets.
  Dynamic index arithmetic into the flattened cell
  is proved exact (`vecSlice_cellOf`,
  `vecSplice_cellOf`), shape soundness
  (`hEval_shapeOf`) and heap well-formedness are
  preserved, and evaluation only appends to the
  heap. Proved for every well-shaped heap
  expression, function table, environment, stack,
  frame stack, code placement and related heap:
  whenever the source evaluates within its fuel,
  the compiled segment steps to just past itself
  with exactly the value's slots pushed,
  environment/frames restored and a related
  well-formed heap (`compileH_preserves`; whole
  programs halt holding exactly those slots,
  `compileH_program_halts`). Honest scope: the
  modelled heap is persistent (push/set allocate
  a fresh cell; surface `Vec` mutates in place —
  value semantics agree, space behaviour does
  not, no space claim), elements are flat
  sum/record values (no nested heap values,
  strings, closures or FFI), out-of-range is
  `none` where the surface panics, and the C++
  emitter's `Vec` lowering is outside; not a
  verified compiler, not a whole-language claim,
  limitations stays, no `sorry`.
- Stdlib `io`/`os` driver surface (self-hosting preparation):
  `io_mtime_ms` (modification time, `Err(not_found)` when absent —
  the incremental-rebuild primitive), `io_is_symlink`,
  `io_is_executable`, `io_canonical_path` (symlinks resolved,
  `.`/`..` folded, error when missing), `io_make_temp_dir`
  (unique build-scratch directory), `os_env_remove` (idempotent;
  children no longer inherit the variable),
  `os_stdin_is_tty`/`os_stdout_is_tty`/`os_stderr_is_tty`, and
  `os_which` (shell-style PATH lookup returning `Option`).
  Environment get/set, program arguments, exit codes,
  stdin/stdout/stderr, cwd/chdir and temp files were already
  canonical and are unchanged. New xprt primitives
  (`xprt_fs_mtime_ms`/`_is_symlink`/`_is_executable`/`_canonical`,
  `xprt_sys_env_remove`/`_isatty`); golden-checked against a
  Python oracle (`os_env_meta`, 25 checks).

- Formal core: backend sum/variant aggregate
  ∀-theorem — the `BackendControl` model gains a
  sum layer (`VExpr`/`VVal`/`VShape`) on top of the
  deep-record layer, closing its "no sums" gap: a
  sum value is a tag slot on top, zero padding,
  then the payload's flattened slots, both sides
  occupying the same static width (`1 + max` of the
  payload widths), so a sum nested in a record or
  another sum has a fixed layout. Construction
  knows the other side's shape, as a variant
  construction knows its enum type; case dispatch
  is the machine's existing compare-and-jump (tag
  `0` left, `1` right), each branch dropping its
  padding, binding the payload slots into the
  environment, running, and unbinding — no new
  machine instruction. Shape soundness under a
  static shape (`vEval_shapeOf`: branches must
  agree on shape) and the slot count law
  (`vSlots_length`) tie the compile-time padding
  and dispatch widths to the run-time layout, and
  payloads may be deep records, nested sums,
  branches, loops or recursive calls. Proved for
  every well-shaped sum expression, function
  table, environment, stack, frame stack and code
  placement: whenever the source evaluates within
  its fuel, the compiled segment steps to just
  past itself with exactly the value's flattened
  slots pushed and environment/frames restored
  (`compileV_preserves`; whole programs halt
  holding exactly those slots,
  `compileV_program_halts`; case-after-construction
  beta laws, `vEval_case_inl`/`vEval_case_inr`).
  Sums over deep records of mathematical integers,
  static shapes — no heap aggregates, arrays,
  closures or FFI, and the C++ emitter's variant
  lowering is outside; not a verified compiler.
  Sources: Leroy, *CACM* 52(7), 2009; Appel,
  *Modern Compiler Implementation*, 1998; MLton
  representation flattening (mlton.org). Not a
  whole-language claim, limitations stays, no
  `sorry`.
- Stdlib `io`: component-level lexical path algebra for
  compiler/driver-style path work — `path_components`
  (PurePosixPath.parts model: `/` root first, `.`/`//`
  dropped, `..` kept), `path_join_all`, `path_strip_prefix`
  and `path_relative_to` (both `Option`, component-wise,
  never raw string prefixes), and `path_with_file_name`.
  Pure XPhage in the existing `io` module beside the
  already-canonical join/basename/dirname/extension/stem/
  normalize/absolute/is_absolute/with_extension; POSIX
  separator only (`\` is an ordinary character except
  `path_is_absolute`'s Windows-drive recognition, stated
  in the module). 50-check Python-oracle golden test
  (`io_path_components`), identical on transpiler, XIL
  and LLVM.
- Formal core: backend deep-record aggregate
  (flattening) ∀-theorem — the `BackendControl`
  model gains a recursive record layer (`DExpr`/
  `DVal`/`DShape`) on top of the one-level record
  layer, closing its "no records inside records"
  gap: a field value may itself be a record at any
  depth, a record occupies the concatenation of its
  fields' flattened slots recursively (no heap cell,
  header or field-name table at run time), and
  named projection is the same static shuffle —
  drop the slots above the field, park the field in
  the environment, drop the slots below, restore it
  — selecting a field of any shape, record fields
  included, with every width fixed by the
  expression's static shape. Duplicate field names
  resolve to the first field at source level and in
  the shape alike, shape soundness (`dEval_shapeOf`)
  and the slot count law (`dSlots_length`) tie the
  compile-time widths to the run-time layout, and
  leaves may be nested pairs, branches, loops or
  recursive calls. Proved for every deep record
  expression, function table, environment, stack,
  frame stack and code placement: whenever the
  source evaluates within its fuel, the compiled
  segment steps to just past itself with exactly
  the value's flattened slots pushed and
  environment/frames restored
  (`compileD_preserves`; whole programs halt
  holding exactly those slots,
  `compileD_program_halts`;
  projection-after-construction beta law,
  `dEval_field_mkRecord`). Records over nested
  pairs of mathematical integers at any depth,
  static field names — no heap aggregates, arrays,
  sums, closures or FFI, and the C++ emitter's
  aggregate lowering is outside; not a verified
  compiler. Sources: Leroy, *CACM* 52(7), 2009;
  Appel, *Modern Compiler Implementation*, 1998;
  MLton tuple flattening (mlton.org). Not a
  whole-language claim, limitations stays, no
  `sorry`.
- Stdlib `string`: `str_compare` and `str_hash`, the ordering
  and hashing primitives a symbol table / interner needs on the
  road to a self-hosted compiler. `str_compare(a, b)` is
  byte-wise lexicographic order returning -1/0/1 (the Rust
  `str` Ord / Go `strings.Compare` model; a strict prefix sorts
  first, "Z" < "a", no locale or case folding). `str_hash(s)`
  is FNV-1a 64 over the UTF-8 bytes with the standard fixed
  offset basis, so the value is identical on every backend,
  platform and run — deliberately not randomized, and
  explicitly not cryptographic or hash-flooding resistant
  (collisions are possible; confirm with `==`). Sorting and
  searching needed no new helpers: `collections`'
  `vec_sorted`, `vec_sort_by` (with `str_compare` as the
  comparator), `vec_binary_search` and `vec_min_by`/`vec_max_by`
  already work on `Vec<str>`, now pinned by a 37-check golden
  test against a Python oracle (`string_order_hash`).

- Formal core: backend nested-pair aggregate
  (flattening) ∀-theorem — the `BackendControl` model
  gains a nested aggregate layer (`NExpr`/`NVal`/
  `NShape`) on top of the flat-pair layer, closing its
  "no nested pairs" gap: a pair of pairs at any depth
  is flattened onto the value stack as the
  concatenation of its components' slots (no heap
  cell or header), the expression's static shape
  fixes every shuffle width at compile time, and
  shape soundness (`nEval_shapeOf`) plus the slot
  count law (`nSlots_length`) tie those widths to the
  run-time layout. `fst` drops the right component's
  slots, `snd` parks them in the environment while
  the left slots are dropped and then restores them,
  and `swap` parks every slot, reloads the two
  components in the other order with contiguous
  `load` ranges, and unbinds — no new machine
  instruction, composing `compileC_preserves` so
  leaves may be branches, loops and recursive calls.
  Proved for every nested aggregate expression,
  function table, environment, stack, frame stack
  and code placement: whenever the source evaluates
  within its fuel, the compiled segment steps to just
  past itself with exactly the value's flattened
  slots pushed and environment/frames restored
  (`compileN_preserves`; whole programs halt holding
  those slots, `compileN_program_halts`;
  projection/swap beta laws for components of any
  shape). Nested pairs of mathematical integers
  only, static shapes — no heap aggregates, records,
  arrays, sums, closures or FFI, and the C++
  emitter's aggregate lowering is outside; not a
  verified compiler. Sources: Leroy, *CACM* 52(7),
  2009; Appel, *Modern Compiler Implementation*,
  1998; MLton tuple flattening (mlton.org). Not a
  whole-language claim, limitations stays, no
  `sorry`.

- Formal core: backend record aggregate
  (flattening) ∀-theorem — the `BackendControl`
  model gains a record layer (`RExpr`/`RVal`/
  `RShape`) on top of the nested-pair layer, closing
  its "no records" gap at one level: a record value
  occupies the concatenation of its fields'
  flattened slots (no heap cell, header or field-name
  table at run time), fields may be nested pairs,
  branches, loops or recursive calls, and named
  projection is a static shuffle — drop the slots
  above the field, park the field in the environment,
  drop the slots below, restore it — with every
  width fixed by the record's static shape. Duplicate
  field names resolve to the first field at source
  level and in the shape alike, and shape soundness
  (`rEval_shapeOf`) ties the compile-time widths to
  the run-time slot counts. Proved for every record
  expression, function table, environment, stack,
  frame stack and code placement: whenever the source
  evaluates within its fuel, the compiled segment
  steps to just past itself with exactly the value's
  flattened slots pushed and environment/frames
  restored (`compileR_preserves`; whole programs halt
  holding those slots, `compileR_program_halts`;
  projection-after-construction beta law,
  `rEval_field_mkRecord`). One record level over
  nested pairs of mathematical integers, static field
  names — no records inside records, heap
  aggregates, arrays, sums, closures or FFI, and the
  C++ emitter's aggregate lowering is outside; not a
  verified compiler. Sources: Leroy, *CACM* 52(7),
  2009; Appel, *Modern Compiler Implementation*,
  1998; MLton tuple flattening (mlton.org). Not a
  whole-language claim, limitations stays, no
  `sorry`.

- Stdlib filesystem completion in `io` (the shapes a compiler
  needs beyond single-file I/O; pure XPhage over the existing
  xprt primitives, no new native code, golden
  `stdlib/io_walk_atomic` identical on transpiler and XIL):
  `io_walk_dir(path) -> Result<Vec<str>, IoError>` lists every
  entry under a directory recursively as full paths, in
  deterministic depth-first order (directory before its contents,
  siblings sorted), so source discovery is reproducible and
  filters with `io_is_file`/`path_extension`; any unreadable
  directory fails the whole walk rather than returning a partial
  list, and nesting past 128 (a symlink cycle, since `io_is_dir`
  follows links) is `Err(invalid_input)` instead of a hang.
  `io_write_atomic(path, content)` writes a sibling temp file
  and renames it over `path` -- readers see the old file or the
  new one, never a torn write, and on failure the temp is removed
  and the original untouched (atomic visibility, not crash
  durability: no fsync; the fixed temp name means concurrent
  writers to one path must serialize). `io_remove_all(path)`
  removes a file or a whole tree children-before-parents,
  `Ok(false)` when the path did not exist. Modelled on Rust
  `std::fs` (doc.rust-lang.org/std/fs), Go `path/filepath.WalkDir`
  / `os.RemoveAll` (pkg.go.dev/path/filepath, pkg.go.dev/os) and
  Python `os.walk` / `os.replace`
  (docs.python.org/3/library/os.html), in this module's
  `Result<_, IoError>` convention.
- Formal core: backend aggregate (pair construct/project)
  ∀-theorem — the `BackendControl` model gains a flat-pair
  aggregate layer (`AExpr`/`AVal`): a pair is laid out as
  two adjacent value-stack slots, construction concatenates
  the component segments, and `fst`/`snd`/`swap` compile to
  short shuffles over the existing `drop`/`bind`/`popEnv`/
  `load`/`unbind` instructions (no new machine instruction),
  composing `compileC_preserves` so components may be
  branches, loops and recursive calls. Proved for every
  aggregate expression, function table, environment, stack,
  frame stack and code placement: whenever the source
  evaluates within its fuel, the compiled segment steps to
  just past itself with exactly the value's slots pushed
  and environment/frames restored (`compileA_preserves`;
  whole programs halt holding those slots,
  `compileA_program_halts`; projection/swap beta laws
  `aEval_fst_mkPair`/`aEval_snd_mkPair`/`aEval_swap_mkPair`).
  Flat pairs of mathematical integers only — no nested
  pairs, heap aggregates, records, arrays, closures or FFI,
  and the C++ emitter's aggregate lowering is outside;
  not a verified compiler. Sources: Leroy, *CACM* 52(7),
  2009; Appel, *Modern Compiler Implementation*, 1998.
  Not a whole-language claim, limitations stays, no
  `sorry`.

- Stdlib maturation for self-hosting (each gap closed in the
  module that already owns the area, one canonical way, golden
  `stdlib/stdlib_mature` + `stdlib/stdlib_stdin`, identical output on
  transpiler, XIL and LLVM): `string` gains `StringBuilder`
  (`sb_new`/`sb_push`/`sb_push_char`/`sb_push_int`/`sb_push_bool`/
  `sb_push_line`/`sb_len`/`sb_is_empty`/`sb_clear`/`sb_build`) —
  pieces accumulate in a Vec and join once, linear instead of the
  quadratic `out = out + piece` (builder pattern after Go's
  `strings.Builder`, pkg.go.dev/strings). `collections` gains the
  map entry/iteration surface: `map_entries` (insertion-order
  `(K, V)` Vec), `map_get_or_insert`, `map_get_or_insert_with`
  (default computed only on a miss), `map_update`,
  `map_update_or_insert` (the occurrence counter in one call),
  `map_each`/`set_each` for side effects (closures capture by
  snapshot, so accumulation iterates `map_entries`) — entry
  semantics after Rust's `HashMap::entry`
  (doc.rust-lang.org/std/collections/hash_map/enum.Entry.html),
  adapted to free pulses since there is no returnable mutable
  reference into a Map. `os` gains `os_capture(cmd) ->
  Result<ProcOutput, IoError>`: stdout captured exactly (nothing
  stripped, unlike the terse `proc` keyword) with the exit code
  always reported — non-zero exit is `Ok` with that code, `-N`
  for signal death, `Err` only when the command cannot be
  spawned (model after Python's `subprocess.run`/
  `CompletedProcess`, docs.python.org/3/library/subprocess.html);
  stderr stays inherited, `2>&1` merges it. `io` gains
  `io_read_stdin`/`io_read_stdin_lines` (whole-stdin exact read;
  `io_read_lines(path)` already existed), backed by two new xprt
  primitives (`xprt_sys_capture`, `xprt_sys_read_stdin`) on the
  existing status/result-slot contract, WASI-guarded.

- Formal core: parser postfix/binary interaction
  ∀-theorems — a `ParserPostfixBinary` model in
  `tests/formal/lean/XPhageCore.lean` of the unified
  precedence-climbing loop the surface actually runs
  (`parse_expr`/`parse_infix` in parser.cpp: postfix
  call/index/member/`?` dispatched at precedence 15,
  binary operators recursing at their table precedence,
  assignment right-associative, prefix unary at 14),
  closing the binary-operator-after-chain gap the
  `ParserPostfix` chain model left open. Proved for
  every token list, fuel and minimum precedence:
  successful parses strictly advance and the loop never
  goes backwards (`parseBExprF_progress`,
  `parseBContinueF_progress`), produced trees are
  well-formed with binary nodes never carrying a
  postfix operator (`parseBExprF_wf`), and with fuel
  exceeding the token count the remainder head is not
  consumable at the current minimum precedence except
  for a dot with no field (`parseBExprF_maximal`), so
  the chain is maximal inside the binary loop too
  (`parseBExprF_not_startsSimplePostfix`); shape
  theorems pin `a.b + c`, `a + b.c`, `-a.b`,
  `a.b * c + d`, `a = b.c` and stopping at precedence
  15 for all names. Postfix nested inside call
  arguments, address-of/dereference prefix operators,
  lambdas and generics stay outside. Source: Pratt,
  *POPL* 1973. Not a whole-language claim, limitations
  stays.

- Formal core: backend fuel-monotonicity and
  halt-determinism ∀-theorems — in the
  `BackendControl` model, source evaluation (loops
  and recursive calls included) that succeeds within
  `fuel` succeeds with the same value within any
  larger budget (`cEval_fuel_mono`/`cWhile_fuel_mono`),
  and two machine runs from one state that both halt
  end in the same state
  (`CSteps_halt_deterministic`), so any halting run
  of a compiled whole program holds exactly the
  source value (`compileC_result_unique`). Sources:
  Leroy, *CACM* 52(7), 2009; Pierce, *Types and
  Programming Languages*, 2002, ch. 3. Modelled
  fragment only, not a whole-language claim,
  limitations stays, no `sorry`.

- Formal core: algo linkage generated axis —
  `tests/formal/check_algo_linkage.py` now appends a
  deterministic seeded generated case family (222
  generated cases on every algo axis: strings, directed
  and weighted graphs, admissible usually-inconsistent
  A* heuristics, MST edge sets, integer lists) to the
  hand-written table, judged by the same independent
  oracles with their per-case specification assertions;
  default seed fixed for CI (667 cases agree),
  `XPHAGE_LINKAGE_SEED=<int>` selects a different
  family for seed sweeps. The first sweep exposed and
  fixed a Prim oracle bug (brute-force optimum must be
  restricted to the start component). Each run is still
  finite and generated testing is not a refinement
  proof. Source: Claessen & Hughes, *ICFP* 2000,
  pp. 268-279. Not a whole-language claim, limitations
  stays, no `sorry`.

- Formal core: backend control-flow/call ∀-theorem — a
  `BackendControl` model in
  `tests/formal/lean/XPhageCore.lean` extending the
  straight-line subset with compiled `if`/`while`
  (accumulator loop) and one-argument recursive calls
  on a program-counter machine (relative jumps,
  compare-and-jump, explicit frames, `call`/`ret`),
  proved for every source program, function table,
  environment, stack, frame stack and code placement:
  whenever the source evaluates within its fuel, the
  compiled segment steps to just past itself with the
  source value pushed and environment/frames restored
  (`compileC_preserves`), and a whole program halts
  with exactly that value (`compileC_program_halts`;
  recursive factorial and accumulator-loop examples
  included). Mathematical integers, one argument, no
  aggregates/closures/FFI, relative offsets only (no
  assembler encoding), panic paths and the C++
  emitter outside; not a verified compiler. Sources:
  Leroy, *CACM* 52(7), 2009; Appel, *Modern Compiler
  Implementation*, 1998. Not a whole-language claim,
  limitations stays, no `sorry`.

- Formal core: parser postfix-chain ∀-theorems — a
  `ParserPostfix` model in
  `tests/formal/lean/XPhageCore.lean` of the postfix
  layer the Pratt fragment excluded (call, index,
  member including tuple position, `?` propagate),
  mirroring `parse_call`/`parse_index`/`parse_member`
  including optional comma separation of arguments,
  proved for every token list and fuel: argument lists
  strictly advance (`parseArgsF_progress`), a chain
  parse returns a postfix extension of its input with
  a suffix remainder that never goes backwards
  (`parsePostfixF_spec`), the chain is maximal for
  always-succeeding postfix tokens when fuel exceeds
  the token count (`parsePostfixF_maximal_simple`), and
  primary-plus-chain strictly advances
  (`parsePrimaryPostfixF_progress`); the parse
  behavioural corpus gains call/index/member and
  propagate chain cases (8 inputs). Postfix nested
  inside arguments, binary-operator interaction after
  the chain, and generics stay outside. Source: Pratt,
  *POPL* 1973. Not a whole-language claim, limitations
  stays, no `sorry`.

- Formal core: A* re-expansion ∀-theorem — an
  `AlgoAStarReopen` model in
  `tests/formal/lean/XPhageCore.lean` of `graph_astar`'s
  actual process (no closed set, stale entries skipped,
  strict `g` improvements pushed), proved for every edge
  list and every admissible heuristic with `h goal = 0`,
  including admissible-but-inconsistent heuristics where
  a node is expanded, improved, and re-expanded: for
  every fuel, a returned cost is an achievable walk cost
  no walk beats and a returned `none` means the goal is
  unreachable (`astarReopen_spec`, via the coverage
  invariant `cover_path`). Termination (a fuel bound)
  and parent reconstruction are not modelled; the exact
  path stays pinned by `check_algo_linkage.py`, which
  gains an inconsistent-heuristic re-expansion case.
  The surface contract now states `heuristic[goal] == 0`
  explicitly (admissibility alone allows a negative goal
  entry, which understates the goal's `f`). Sources:
  Hart, Nilsson & Raphael, *IEEE Trans. SSC* 4(2), 1968;
  Dechter & Pearl, *JACM* 32(3), 1985. Not a
  whole-language claim, limitations stays, no `sorry`.

- Formal core: rotate and median ∀-theorems — an
  `AlgoRotateMedian` model in
  `tests/formal/lean/XPhageCore.lean` of
  `algo_rotate_left` (wrapped shift, negative rotates
  right) and `algo_median_int` (sorted middle / mean
  of middles, `None` on empty), proved for every
  list: rotation preserves length, permutes the
  input, rotation by `0` and by the length is the
  identity, and rotations compose by adding shifts
  (`rotateLeft_add`); the median is `none` exactly on
  the empty list and otherwise the exact rational
  sorted middle / mean of middles with at most half
  the elements strictly on either side
  (`medianInt_spec`; the surface float cast can round
  for very large inputs, the model is exact). Generic
  element type and `Vec` layout stay pinned by
  `check_algo_linkage.py` rotate/median cases.
  Sources: Bentley, *Programming Pearls*, 1986, §2.3;
  Knuth, TAoCP vol. 3, §5.3.3. Not a whole-language
  claim, limitations stays, no `sorry`.

- Formal core: next permutation ∀-theorems — an
  `AlgoNextPerm` model in
  `tests/formal/lean/XPhageCore.lean` of
  `algo_next_permutation_int` (rightmost-ascent pivot,
  least-greater successor swap, suffix reversal;
  descending input resets to ascending), proved for
  every list: the output is always a permutation of
  the input; on `true` it is lexicographically greater
  and immediate, with no permutation of the input
  strictly between; on `false` the input is descending
  and the output ascending (`nextPermutation_spec`).
  In-place mutation and `Vec` layout are abstracted to
  list values, pinned by `check_algo_linkage.py`
  next-permutation cases. Sources: Narayana Pandita,
  *Ganita Kaumudi*, 1356; Knuth, TAoCP vol. 4A,
  §7.2.1.2. Not a whole-language claim, limitations
  stays, no `sorry`.

- Formal core: quickselect ∀-theorems — an
  `AlgoQuickselect` model in
  `tests/formal/lean/XPhageCore.lean` of
  `algo_kth_smallest` (middle-element pivot, Lomuto
  partition scan, narrow to the side holding `k`),
  proved for every list and index: an in-range `k`
  returns an element of the list with at least
  `k + 1` elements `≤` it and at least `length - k`
  elements `≥` it (`kthSmallest_spec`, the counting
  form of `sorted[k]`, duplicates included), and the
  result is `none` exactly when `k` is out of range
  (`kthSmallest_eq_none_iff`). Surface window indices
  and swap order are abstracted away; correctness
  only, no expected-linear-time claim; generic element
  type and `Vec` layout stay pinned by
  `check_algo_linkage.py` quickselect cases. Sources:
  Hoare, "Algorithm 65: Find", *CACM* 4(7), 1961;
  Lomuto partition as in Bentley, *Programming
  Pearls*, 1986. Not a whole-language claim,
  limitations stays, no `sorry`.

- Formal core: extremum scan and sorted check ∀-theorems —
  an `AlgoExtremum` model in `tests/formal/lean/XPhageCore.lean`
  of `algo_min` / `algo_max` (one-pass best-so-far scan,
  `None` on empty) and `algo_is_sorted` (adjacent-pair
  check), proved for every list: the extremum is `none`
  exactly on the empty list and a returned extremum is an
  element bounding every element (`algoMin_spec`,
  `algoMax_spec`); the adjacent check decides pairwise
  sortedness exactly (`isSortedCheck_iff`), the same
  sortedness the bound-search and merge-sort theorems
  consume. Extremum index/tie position
  (`algo_min_index` / `algo_max_index`) is not modelled;
  generic element type and `Vec` layout stay pinned by
  `check_algo_linkage.py` extremum cases and the golden
  lines. Source: Knuth, TAoCP vol. 3, §5.3.3. Not a
  whole-language claim, limitations stays, no `sorry`.

- Formal core: prefix sums and range sum ∀-theorems — an
  `AlgoPrefix` model in `tests/formal/lean/XPhageCore.lean`
  of `algo_prefix_sum_int` (exclusive scan with total
  appended) and `algo_range_sum_int`, proved for every
  list: scan length `len + 1`, head `0`, entry `n` is the
  sum of the first `n` elements (`prefixSums_getAt`),
  consecutive entries differ by the element between them
  (`prefixSums_step`), the last entry is the whole sum,
  and the one-subtraction range query is exactly the
  window sum for every in-contract window
  `lo ≤ hi ≤ len` (`rangeSum_spec`). Out-of-range windows
  panic on the surface and are outside the theorem; the
  float twin is not modelled (rounding is not exact);
  `Vec` layout stays pinned by `check_algo_linkage.py`
  prefix cases and the golden prefix lines. Source:
  Blelloch, CMU-CS-90-190, 1990. Not a whole-language
  claim, limitations stays, no `sorry`.

- Formal core: lower/upper bound ∀-theorems — an
  `AlgoBounds` model in `tests/formal/lean/XPhageCore.lean`
  of `algo_lower_bound` / `algo_upper_bound` /
  `algo_count_sorted` as one fuelled half-open binary
  search over a monotone predicate (`boundSearch`), proved
  once: on a sorted list the result is the exact transition
  index — predicate false below it, true from it on, within
  bounds. The two surface bounds are its readings
  (`lowerBound_spec`: everything below is `< x`, everything
  from it on is `≥ x`; `upperBound_spec` dually), and the
  equal range is exactly `[lower, upper)` with
  `lower ≤ upper` (`countSorted_spec`), so
  `count_sorted` counts the indices holding `x`. Unsorted
  input is outside the surface contract and the theorem;
  generic element type and `Vec` layout stay pinned by
  `check_algo_linkage.py` bound cases and the golden bound
  lines; `algo_binary_search` is not modelled; correctness
  only, no logarithmic probe bound. Sources: Knuth, TAoCP
  vol. 3, §6.2.1; Bentley, Programming Pearls, 1986, ch. 4.
  Not a whole-language claim, limitations stays, no
  `sorry`.

- Formal core: Floyd-Warshall in-place sweep ∀-theorems — an
  `AlgoFloydInPlace` model in `tests/formal/lean/XPhageCore.lean`
  closing the aliasing gap `AlgoFloyd` left pinned by linkage:
  the surface `graph_floyd_warshall` updates one flat table in
  place, so a cell read later in a `k` phase may already have
  been written in that phase. Proved for every table, every
  `k` and every cell order (repeats included): while the `k`
  diagonal is not negative the `k` row and column cannot move
  during the phase (`fwStep_row`/`fwStep_col` — relaxing
  through `k` adds the non-negative diagonal), so every
  in-place write computes the simultaneous-update value
  (`fwSweep_eq_simultaneous`), and a covering sweep from
  `fw E k` lands exactly on `fw E (k + 1)` below `n`
  (`fwSweep_fw`) — phase-by-phase agreement exactly while no
  negative diagonal has appeared, the condition under which
  the surface returns a table at all. The negative-diagonal
  divergence, flat `Vec` layout, reachability side-table and
  overflow stay pinned by `check_algo_linkage.py` Floyd cases
  and the golden Floyd lines. Sources: Floyd, CACM 5(6),
  1962; Warshall, JACM 9(1), 1962. Not a whole-language
  claim, limitations stays, no `sorry`.

- Formal core: heap drain and heap sort ∀-theorems — an
  `AlgoHeapDrain` model in `tests/formal/lean/XPhageCore.lean`
  composing the array-layout pop (`popArr_spec`: root is an
  extremum of the whole remaining heap, invariant preserved,
  exactly that element removed) over a whole drain, which
  discharges the extract-min contract the Dijkstra/A*/Prim
  frontier models abstract to, for the pop-only regime.
  Proved for every heap and both directions: draining yields
  every element exactly once in direction order
  (`drainDir_spec`, pairwise `leDir`, permutation, same
  length), and heapify-then-drain — the surface `heap_sort` /
  `heap_sort_desc` shape — is a sorted permutation of every
  input list (`heapSortDir_spec`, ascending `heapSort_spec`,
  descending `heapSortDesc_spec`). Interleaved push/pop
  frontier discipline, equal-key tie order, generic element
  type and `Vec` layout stay pinned by
  `check_algo_linkage.py` (now including `heap_sort` /
  `heap_sort_desc` cases) and the golden heap lines;
  correctness only, no complexity bound, stability not
  claimed. Sources: Williams, CACM 7(6), 1964; Floyd, CACM
  7(12), 1964. Not a whole-language claim, limitations
  stays, no `sorry`.

- Formal core: Bellman-Ford detection converse
  ∀-theorems — an `AlgoBFConverse` model in
  `tests/formal/lean/XPhageCore.lean` closing the
  direction `AlgoSP` left unmechanized: with endpoints
  below `n` and `s < n`, relaxability after `n - 1`
  relaxation rounds implies a negative cycle reachable
  from `s` (`negCycle_of_relaxable_bf`), so with
  `relaxable_of_negCycle` detection is exact both ways
  (`relaxable_bf_iff_negCycle`) and the surface
  `graph_bellman_ford` returns `none` only when a
  reachable negative cycle exists. Proof by the
  simple-path bound in the project's own form: walks as
  node lists (`PathN`), repeated-node splitting and
  closed-segment removal (`pathN_simple`) shorten any
  walk to a simple walk of at most `n - 1` edges of no
  greater cost when no reachable negative cycle exists,
  contradicting a relaxable edge the `n - 1`-round table
  already bounds. Sources: Bellman, Quarterly of Applied
  Mathematics 16(1), 1958; Ford, RAND P-923, 1956. Not a
  whole-language claim, limitations stays, no `sorry`.

- Formal core: A* frontier process ∀-theorems — an
  `AlgoAStar` model in `tests/formal/lean/XPhageCore.lean`
  of `graph_astar`'s heap frontier, abstracted to
  extract-min by `f = g + heuristic` settling each node
  once and relaxing its row (heap layout is the earlier
  `AlgoHeapArr` invariant; tie discipline and the exact
  reconstructed path stay pinned by
  `check_algo_linkage.py`). Honest scope: settling once
  is proved under a consistent heuristic (`h u ≤ w + h v`
  per edge), stronger than the surface's admissible
  contract, under which settled nodes can improve and
  re-expand — that re-expansion and parent reconstruction
  are not modelled. Proved for every edge list with
  non-negative weights and every consistent heuristic:
  the Dijkstra invariant is preserved by every
  extract-min-by-`f` step with the extracted node optimal
  (`astarInv_step` — the fact the surface's goal pop
  relies on), and the final table is stable, achievable,
  optimal and non-negative at finite entries, `none`
  exactly at unreachable nodes (`astar_process_spec`), so
  a reached goal entry is an achievable optimal cost.
  Consistent heuristics with `h goal ≤ 0` are admissible,
  heuristic `0` is consistent (Dijkstra). Sources: Hart,
  Nilsson & Raphael, IEEE Trans. SSC 4(2), 1968; Dijkstra,
  Numerische Mathematik 1, 1959; Williams, CACM 7(6),
  1964. Not a whole-language claim, limitations stays, no
  `sorry`.

- Formal core: Floyd-Warshall k-loop ∀-theorems — an
  `AlgoFloyd` model in `tests/formal/lean/XPhageCore.lean`
  of `graph_floyd_warshall`'s intermediate-node loop as
  the simultaneous-update recurrence (`fw E k i j`: table
  after intermediates `0..k-1`; surface in-place aliasing
  within an iteration, which only differs once a diagonal
  is negative, stays pinned by `check_algo_linkage.py`).
  Specification by intermediate nodes (`MidPath E k i j c`:
  walk cost `c`, intermediates `< k`): proved for every
  edge list that finite entries are `MidPath` costs
  (`fw_achievable`) and, with no negative diagonal at
  level `k`, at most every `MidPath` cost
  (`fw_le_of_midPath` via `fw_split_le` — the bound is
  false with a negative cycle, looping beats the table,
  which is what the diagonal check detects). At `k = n`
  with endpoints below `n` and no negative diagonal, each
  row is stable, achievable, optimal, `none` exactly when
  unreachable (`fw_spec`); a negative diagonal is a
  negative closed walk and a negative closed walk below
  `n` forces some diagonal negative
  (`fw_diag_neg_of_negCycle`), matching the surface
  `none` condition both ways (Floyd, CACM 5(6), 1962;
  Warshall, JACM 9(1), 1962). Not a whole-language claim,
  limitations stays, no `sorry`.

- Formal core: Dijkstra frontier process ∀-theorems — an
  `AlgoDijkstra` model in `tests/formal/lean/XPhageCore.lean`
  of `graph_dijkstra`'s heap frontier, abstracted to its
  extract-min contract over unsettled finite entries
  (stale heap entries discarded by the surface's skip;
  heap layout is the earlier `AlgoHeapArr` invariant):
  each step settles the cheapest frontier node and relaxes
  exactly its row. Proved for every edge list with
  non-negative weights: the invariant (`DijkInv` —
  tentative distances achievable, settled nodes optimal,
  edges out of settled nodes already relaxed) is preserved
  by every extract-min step (`dijkInv_step`, via the
  first-exit edge of any walk to the extracted node), the
  frontier empties within `nodeList.length + 1` steps, and
  the final table is stable, achievable, optimal and
  non-negative at every finite entry (so the `-1`
  unreachable sentinel cannot collide), and `none` exactly
  at unreachable nodes (`dijkstra_process_spec`; Dijkstra,
  Numerische Mathematik 1, 1959; Williams, CACM 7(6),
  1964). Honest scope: negative-weight/out-of-range panics
  are validity hypotheses. Not a whole-language claim,
  limitations stays, no `sorry`.

- Formal core: Prim frontier process ∀-theorems — an
  `AlgoPrim` model in `tests/formal/lean/XPhageCore.lean`
  of `graph_prim`'s heap frontier, abstracted to its
  extract-min contract (the binary-heap array layout is
  the earlier `AlgoHeapArr` invariant; the exact
  `(weight, from, to)` tie discipline and stale-entry
  skipping stay pinned by `check_algo_linkage.py`): each
  step takes a cheapest edge crossing the visited cut.
  Proved for every edge list and start node: the process
  invariant (`PrimInv` — visited set connected inside the
  start component, accepted edges a forest spanning it,
  some optimum Prim-spec tree extending the accepted
  edges) is preserved by every cheapest-crossing step
  (`primInv_step`, via cut exchange: the exchanged-out
  edge crosses the same cut, so it is no cheaper), the
  frontier empties within `L.length + 1` steps, and the
  result is a minimum-weight Prim-spec tree with the
  common edge count (`prim_process_optimal`; Prim, Bell
  System Technical Journal 36(6), 1957; Williams,
  "Algorithm 232: Heapsort", CACM 7(6), 1964). Honest
  scope: named panics are validity hypotheses, accepted
  edges accumulate in reverse addition order in the
  model. Not a whole-language claim, limitations stays,
  no `sorry`.

- Formal core: minimum spanning forest ∀-theorems — an
  `AlgoMST` model in `tests/formal/lean/XPhageCore.lean`
  of `graph_kruskal` / `graph_prim`: undirected
  connectivity (`Conn`) of an edge list, acyclicity in
  the path formulation (`Forest`: no edge's endpoints
  connected by the remaining edges), and Kruskal's fold
  over the weight-sorted edge list accepting an edge
  exactly when its endpoints lie in different components
  of the accepted edges (the surface union-find partition
  abstracted to accepted-edge connectivity; endpoint
  tie-break/normalisation and reverse accumulation order
  abstracted, self-loops rejected since `Conn A a a`).
  Proved for every sorted edge list: accepted edges are a
  subset of the input (`kruskal_subset`), form a forest
  (`kruskal_forest`), span exactly the input's
  connectivity components (`kruskal_spanning`), and are
  minimum — no heavier than any spanning forest of the
  same edge list, with the same edge count
  (`kruskal_minimal`, via the cut-exchange lemma
  `exchange_crossing`: a crossing edge of any spanning
  forest exchanges for the lightest remaining edge
  preserving forest and connectivity; Kruskal, Proc. AMS
  7(1), 1956). Prim enters as its specification
  (`PrimSpec`: forest of start-component edges reaching
  every node the start reaches; the frontier-heap process
  itself is not modelled): the Kruskal forest of the
  start component meets it with optimum weight and edge
  count, so the Prim optimum equals the Kruskal optimum
  on the component (`prim_spec_optimal`,
  `kruskal_componentEdges_primSpec`; Prim, Bell System
  Technical Journal 36(6), 1957). Honest scope: the
  named panics (negative node count, out-of-range
  endpoint) are validity hypotheses, not modelled.
  `tests/formal/check_algo_linkage.py` now also compares
  exact surface Kruskal/Prim lines (sort/tie/frontier
  discipline pinned) against an oracle validating the
  proved specification per case, including brute-force
  minimum spanning forest weight by subset enumeration
  (disconnected forest, tied weights, self-loops,
  negative weights, duplicates/reversed endpoints,
  single-node/empty, Prim unreachable nodes). Not a
  whole-language claim, limitations stays, no `sorry`.

- Formal core: shortest-path ∀-theorems — an `AlgoSP`
  model in `tests/formal/lean/XPhageCore.lean` of
  `graph_dijkstra` / `graph_bellman_ford` /
  `graph_floyd_warshall` / `graph_astar`: weighted walks
  (`WPath`, edge count and total cost) over the row-major
  flattened edge list, and Bellman-Ford relaxation rounds
  (`bf`, a left fold of single-edge relaxations, matching
  the surface's in-place row-by-row updates; its table is
  `bf E s k` for some `k ≤ n - 1`). Proved for every edge
  list: a finite entry is the cost of a real walk
  (`bf_achievable`), a `k`-edge walk bounds the entry from
  round `k` on (`bf_le_of_path_rounds`), some round reaches
  a node iff a walk does (`bf_some_iff_path`), and once no
  edge can improve the table (`Stable` — the surface
  detection pass finding nothing) it is the
  shortest-distance specification, achievable and at most
  every walk's cost (`bf_stable_spec`). A reachable
  negative cycle makes entries unbounded below and keeps
  the table relaxable after every round count, so the
  surface detection pass returns `none`
  (`bf_unbounded_of_negCycle`, `relaxable_of_negCycle`;
  Dijkstra 1959, Bellman 1958 / Ford 1956, Floyd 1962 /
  Warshall 1962, Hart–Nilsson–Raphael 1968).
  Dijkstra/A*/Floyd are specification corollaries:
  non-negative weights make finite distances non-negative,
  so the `-1` unreachable sentinel cannot collide
  (`dijkstra_spec`), all-pairs is the per-source
  specification row by row (`allPairs_stable_spec`), and
  under an admissible heuristic the start heuristic
  lower-bounds the optimal goal distance, zero heuristic
  included (`astar_spec`,
  `admissible_zero_of_nonneg`). Honest scope: the converse
  detection direction (relaxable after `n - 1` rounds
  implies a negative cycle) rests on the simple-path
  length bound and is not mechanized; the Dijkstra/A*
  heap frontiers, A* path reconstruction, the
  Floyd-Warshall intermediate-node loop and the named
  panics (negative weight, out-of-range node, wrong-length
  heuristic) are likewise unmodelled.
  `tests/formal/check_algo_linkage.py` now also compares
  exact surface Dijkstra/Bellman-Ford/Floyd/A* lines
  against a naive simple-path-enumeration oracle validating
  the proved specification per case (zero weights, ties,
  unreachable nodes/goals, negative edges, reachable and
  unreachable negative cycles, zero heuristic equalling
  the Dijkstra cost). Not a
  whole-language claim, limitations stays, no `sorry`.

- Formal core: strongly connected components ∀-theorems —
  an `AlgoSCC` model in `tests/formal/lean/XPhageCore.lean`
  of `graph_scc` as the specification Kosaraju's two
  passes implement: mutual reachability (`SameSCC`,
  reusing `AlgoGraph.Reachable`), each node's equivalence
  class in ascending order (the surface's internal sort),
  and the deduplicated list of classes, with component
  order abstracted to first-representative order where
  the surface returns Kosaraju discovery order. Classes
  are read off a bounded closure (fuel `n`), proved exact
  under the validity hypothesis excluding the
  out-of-range-neighbour panic
  (`mem_reachIter_of_reachable`: expansion either stops
  growing — a closed set containing every reachable node
  — or grows strictly `n` times inside `0..n-1`,
  impossible). Proved for every graph under validity:
  mutual reachability is an equivalence
  (`sameSCC_refl`/`sameSCC_symm`/`sameSCC_trans`), class
  membership is mutual reachability
  (`mem_classOf_iff_sameSCC`), mutually reachable nodes
  have identical classes (`classOf_eq_of_sameSCC`), a
  node lies in its own class, and the components
  partition the nodes — duplicate-free, each nonempty
  and inside `0..n-1`, pairwise disjoint, every node in
  exactly one component, two nodes sharing a component
  iff mutually reachable (`components_partition`;
  Kosaraju unpublished, Sharir, Computers & Mathematics
  with Applications 7(1), 1981).
  `tests/formal/check_algo_linkage.py` now also compares
  exact surface SCC lines (Kosaraju discovery order,
  components sorted internally) against an oracle that
  validates the proved specification per case
  (component sets equal to independently computed
  mutual-reachability classes, partitioning the nodes;
  mutual cycle, DAG singletons, self-loops, two SCCs
  with a bridge, isolated and empty cases included).
  Not a whole-language claim, limitations stays, no
  `sorry`.

- Formal core: topological sort ∀-theorems — an `AlgoTopo`
  model in `tests/formal/lean/XPhageCore.lean` of
  `graph_topo_sort`/`graph_has_cycle` as Kahn emission over
  a remaining set (emit a node with no incoming edge from a
  remaining node, the condition the surface indegree table
  implements; smallest ready id first where the surface
  uses a FIFO queue, so emission order differs in general
  while both are topological orders). Proved for every
  graph under the validity hypothesis excluding the
  out-of-range-neighbour panic: a returned order is a
  permutation of the nodes with every edge pointing
  forward (`topoSort_some_spec`), a returned order implies
  no directed cycle (`topoSort_some_acyclic`), an acyclic
  graph always returns an order
  (`topoSort_some_of_acyclic`, via `source_exists`:
  iterating predecessors in a nonempty acyclic remaining
  set must repeat a node, and the repeated segment is a
  cycle), and together `topoSort_none_iff_cycle` — `none`
  iff a directed cycle exists, both directions (Kahn,
  CACM 1962). `tests/formal/check_algo_linkage.py` now also
  compares exact surface topo orders and `graph_has_cycle`
  against a queue oracle that validates the proved
  specification per case (permutation, edges forward, or
  an independently detected cycle; self-loop,
  prefix-hidden cycle and duplicate-edge cases included).
  Dijkstra/Bellman-Ford/Floyd/A* models remain
  open. Not a whole-language claim, limitations stays, no
  `sorry`.

- Formal core: bottom-up heapify ∀-theorem — the surface
  `heapify_dir` loop itself is now modelled in
  `AlgoHeapArr` (`heapifyDir`: `i = len / 2`, decrement,
  sift down, down to 0) and proved, for every list in both
  directions, to satisfy the array-layout heap invariant
  as a permutation of its input preserving length
  (`heapifyDir_spec`; Williams, CACM 1964, Floyd,
  "Algorithm 245: Treesort 3", CACM 1964). The proof adds a
  sift-down correctness form relative to a parent-index
  bound (`siftDown_ge_spec`) — edges below the current
  index already heap-ordered, edges above it untouched —
  closing the heap layout model's stated heapify gap.
  `tests/formal/check_algo_linkage.py` now also compares
  exact heapify layouts (both directions) against the loop
  oracle, not only sorted drains. Correctness only; the
  linear-time bound is not mechanized. Dijkstra/
  Bellman-Ford/Floyd/A*/SCC/topo models remain open.
  Not a whole-language claim, limitations stays, no
  `sorry`.

- Formal core: heap array-layout ∀-theorems — an
  `AlgoHeapArr` model in `tests/formal/lean/XPhageCore.lean`
  of the surface Vec layout itself (parent (i-1)/2, children
  2i+1/2i+2, `heap_before` with its `largest` direction):
  the layout invariant `HeapArr` is preserved by push
  (append + sift up) and pop (root + last-element move +
  sift down) for every list in both directions — min-heap
  and max-heap both proved — pop returns an extremum and
  removes exactly that element, and sift-up/down restore
  the invariant from their stated violations preserving
  length and permutation (Williams, CACM 1964). This closes
  the tree model's stated layout gap; insertion-fold
  heapify is a proved heap permutation. Tied to the surface
  by `tests/formal/check_algo_linkage.py` (heap cases
  added: push/pop/heapify drains both directions vs a
  sorted oracle, mismatch self-test) and the golden heap
  lines. Not a whole-language claim, limitations stays,
  no `sorry`.

- Formal core: BFS completeness ∀-theorem — the `AlgoGraph`
  frontier-layer model in `tests/formal/lean/XPhageCore.lean`
  now proves both directions for `graph_bfs`: soundness for
  every graph and fuel (already present) and completeness
  (`bfs_complete`: every node reachable from the start is
  returned at some fuel; together `bfs_mem_iff_reachable`),
  fuel monotonicity (`bfs_mono`), and the golden graph's
  isolated node absent at every fuel (Moore, "The shortest
  path through a maze", 1959). The Vec/queue/seen layout
  and visit order beyond the golden graph are not modelled;
  the surface is tied to the specification by
  `tests/formal/check_algo_linkage.py` (BFS cases added;
  textbook-queue oracle, mismatch self-test) plus the golden
  BFS lines. Chosen because completeness was the stated
  remaining gap next to BFS soundness; Dijkstra/Bellman-Ford/
  Floyd/A*/SCC/topo models remain open. Not a
  whole-language claim, limitations stays, no `sorry`.

- Formal core: KMP ∀-theorems — a Knuth-Morris-Pratt model
  (`AlgoKMP`) in `tests/formal/lean/XPhageCore.lean` over
  byte lists: every failure-table entry is proved the
  longest proper border of its pattern prefix
  (`piTable_entry_spec`, pi[0] = 0), the surface
  `k = pi[k-1]` fallback recurrence is recovered as the
  automaton transition (`piTable_succ_trans`), and search is
  sound and complete for every text and pattern
  (`kmpSearch_mem_iff`: an offset is reported iff the
  pattern occurs there, overlapping matches included,
  offsets strictly ascending, empty pattern nowhere as on
  the surface; Knuth, Morris & Pratt, SIAM J. Comput. 1977).
  The table is defined by the border specification and the
  search step as a longest-prefix-suffix computation proved
  equal to the fallback loop's result (`lps_step`); Vec/str
  layout and while-loop mechanics are not modelled, and the
  surface is tied to the specification by the new
  `tests/formal/check_algo_linkage.py` (wired into
  `make check-formal`; generated program vs a specification
  oracle, mismatch self-test) plus the golden KMP lines.
  Not a whole-language claim, limitations stays, no `sorry`.

- Formal core: parser progress ∀-theorem — for the
  modelled front-end fragment in
  `tests/formal/lean/XPhageCore.lean`, `parser_progress`
  proves on every token list that every successful
  expression, statement, block, and declaration parse
  strictly advances (remainder strictly shorter) and
  leaves a suffix of its input, and that the
  statement-list and declaration-list parsers never go
  backwards and leave suffix remainders. Failure is
  exactly `none`, a definite error: there is no
  successful-but-stuck parse, so no list loop in the
  fragment can spin without consuming input (Pratt,
  POPL 1973). Modelled fragment only — postfix
  call/index/member/`?`, generics, and the rest of the
  real declaration grammar are not in it, and it says
  nothing about the C++ parser beyond the corpus/table
  refinement already pinned; not a whole-language claim,
  limitations stays, no `sorry`.

- Formal core: ownership state-machine ∀-theorem — a
  diagnostic-returning form of the ownership machine
  (`ownDiagStep`) in `tests/formal/lean/XPhageCore.lean`,
  proved to accept exactly the steps `semaStep` accepts
  with the same resulting state, every rejection naming
  its XP3xxx code (XP3001/XP3002/XP3003/XP3005/XP3006/
  XP3007/XP3008/XP3020; code 0 for duplicate/unknown
  binding and ending a non-live borrow, which are not
  ownership diagnostics). All-inputs soundness for
  accepted sequences (`ownRun_sound`): aliasing-XOR-
  mutability throughout, no step of an accepted sequence
  is a rejection (no use-after-move, double mutable
  borrow, or write through `ref` at any position), a
  moved binding's read/move is XP3001, a live binding is
  readable, and a mutable borrow is unique among live
  borrows of its origin (RustBelt, POPL 2018; Oxide,
  arXiv:1903.00982). One binding table only — place
  paths, branch joins, loop depth, loan origins and
  regions are the earlier cores; not a whole-language or
  Rust-level claim, limitations stays, no `sorry`.

- Formal core: ownership analyser linkage — a Lean
  decision table (`ownLinkageTable`, 139 rows) covering
  every combination of the modelled XP3001-XP3021
  decision axes (qualifier flow, same-place call borrows,
  stored-borrow position, borrow-return origin,
  move/copy/borrow then use, loop move, iteration
  invalidation, write qualifier, capsule escape, loan
  liveness, trust-zone capability, task/Echo capture, FFI
  contract shape, placeholder origin, partial move), with
  the exact diagnostic codes per decision.
  `tests/formal/check_ownership_linkage.py` (wired into
  `make check-formal`) generates one program per row, runs
  the real C++ analyser (zone analysis for XP3010-XP3014),
  and fails on any disagreement, on a row present on only
  one side, or if its flipped-expectation self-test is not
  caught; the flow/pair/stored/write rows are proved in
  Lean against the model's decision functions, and every
  code XP3001-XP3021 is proved to appear (Pnueli, Siegel
  & Singerman, TACAS 1998; Leroy, CACM 2009). Exhaustive
  over the stated axes, not over all programs; not a
  whole-language or Rust-level claim — the limitations
  section stays, with no `sorry`.

- Formal core: graph BFS soundness ∀-theorem — a Lean
  reachability model of `library/algo/algo.xh` `graph_bfs`
  in `tests/formal/lean/XPhageCore.lean` (`AlgoGraph`):
  for every graph and fuel, every node BFS returns is
  reachable from the start, and the golden graph's BFS
  order (`bfs0 0 1 2 3 4`) is pinned. Completeness and the
  Vec/queue layout are not modelled. No `sorry`, no new
  axioms.


- Formal core: union-find ∀-theorems — a Lean partition
  model of `library/algo/algo.xh` union-find in
  `tests/formal/lean/XPhageCore.lean` (`AlgoUF`): for every
  partition, union connects its two elements and preserves
  all existing connections, a fresh structure connects only
  equal in-range elements, and component counts are pinned
  (Tarjan, JACM 1975). The parent-array layout, path
  compression and union-by-size mechanics are abstracted;
  tied to the surface by the golden `algo` union-find
  lines. No `sorry`, no new axioms.


- Diagnostics: multi-line extent reaches the loan and
  type-mismatch families, and suggested replacements are
  emitted. `span_with_extent` moved to the shared sema detail
  header; XP3020's secondary "loan issued here" span now
  covers the whole loan binding, and XP2065 (argument,
  assignment, initializer, return, field) spans the whole
  offending expression, so a construct written over several
  lines renders as a multi-line snippet instead of a point.
  XP2001/XP2002 close-match suggestions now also fill
  `suggested_replacement` (literal replacement text for the
  misspelled identifier, rendered as a `suggestion:` line;
  the compiler never rewrites source itself — rustc's
  suggested_replacement model, applicability left to the
  reader/tool).


- Formal core: algo stdlib ∀-theorems — a Lean model of
  `library/algo/algo.xh` merge sort and binary heap in
  `tests/formal/lean/XPhageCore.lean`: merge sort is sorted,
  a permutation and stable for every input; heap push/pop
  preserve the heap invariant and pop returns a minimum for
  every heap, and draining by pop sorts. The Vec layout and
  index arithmetic are abstracted (tree heap model); tied to
  the surface by golden `algo`/`algo2` and a 60-list random
  differential against Python `sorted` on the transpiler.
  Note in `docs/algo-design.md` (Hoare 1962; Williams 1964;
  Knuth TAoCP vol. 3). No `sorry`, no new axioms.

- algo stdlib completion: max-heap / max priority queue
  (`heap_max_*`, `heapify_max`, `heap_sort_desc`, `pq_max_*`
  over the same direction-aware sift as the min-heap),
  `graph_bellman_ford` (negative weights, `Option.None` on a
  reachable negative cycle) and `graph_floyd_warshall`
  (all pairs, `Option.None` on any negative cycle) returning
  `dist` + `reachable` forges instead of a sentinel,
  `graph_astar` (per-node heuristic, returns the node path),
  minimum spanning tree/forest via `graph_kruskal`
  (union-find over an edge list) and `graph_prim` (adjacency),
  and `graph_scc` (Kosaraju strongly connected components).
  Golden `algo2` against a Python oracle on transpiler,
  XIL and LLVM; measured benchmark in `benchmarks/algo_bench.xp`,
  numbers and method in `docs/algo-design.md`.

- Formal core: diagnostic colour rendering
  refinement — a five-program corpus
  pinning the exact ANSI-colour rendering
  byte for byte (error with help, warning,
  secondary span, XP3020 loan across lines,
  XP3018 warning with help) through a new
  driver render-color mode, plus the
  property that stripping ANSI sequences
  gives exactly the plain rendering,
  checked by
  `tests/formal/check_colour_behaviour.py`
  (wired into `make check-formal`) against
  the real renderer (Maranget, JFP 2007;
  Leroy, CACM 2009; Clang User's Manual,
  -fcolor-diagnostics).  Corpus
  differential only.  (Its secondary-span
  pins later gained a secondary snippet
  block when multi-line span support landed
  — next entry; emission rows unchanged.)
  Not a whole-language or Rust-level claim
  — the limitations section stays, with no
  `sorry`.
- Diagnostics: multi-line span support.
  `Span` gains an optional end position
  (`end_line`/`end_col`, 0 = unset = the
  start, so point spans render exactly as
  before); the duplicate-definition family
  (XP2010/XP2011) records the declaration's
  extent from its subtree, and the renderer
  shows a multi-line span's first and last
  line (carets to end of first line, a
  `...` continuation marker when whole
  lines are skipped, carets to the end
  column on the last line) in plain and
  colour, plus a secondary snippet with
  `-` markers wherever the source is
  available (previously a bare location
  line).  A five-program corpus (multi-line
  duplicate pulse/forge/enum, single-line
  duplicate, XP3020 loan) pins emission end
  fields and both renderings byte for byte,
  with the strip-ANSI-equals-plain
  property, checked by
  `tests/formal/check_multiline_behaviour.py`
  (wired into `make check-formal`) and
  pinned in Lean (rustc dev guide,
  diagnostics chapter; Clang diagnostics
  subsystem / TextDiagnostic per-line range
  segments; Maranget, JFP 2007; Leroy,
  CACM 2009).  Honest scope: only the
  duplicate-definition family records an
  extent today — other sites still emit
  point spans; a declaration's end is its
  last inner token, not its closing brace,
  and some node kinds record no column
  (`end_col` 0).  Corpus differential only;
  not a whole-language or Rust-level claim
  — the limitations section stays, with no
  `sorry`.
- Formal core: diagnostic renderer universal
  strip-ANSI theorem — the property the colour and
  multi-line corpora pinned on five programs each
  (stripping ANSI sequences from the colour
  rendering gives exactly the plain rendering) is
  now proved in Lean for every diagnostic record
  and source bundle with ESC-free plain text: all
  four severities (Note/Help included), any code,
  message, file, line, column, underline, span
  shape, secondary shape, label, help and source
  text (`diagStripAnsi_format_colour` over a
  `diagFormat` model mirroring `format_diagnostic`
  piece by piece).  The model is tied to the real
  renderer by a new
  `tests/formal/check_renderer_behaviour.py`
  (wired into `make check-formal`): 10,240
  constructed diagnostics over the severity/code/
  message/span/source/file/secondary/help grid,
  rendered through the C++ `format_diagnostic`
  (`tests/formal/diag_driver.cpp`) and compared
  byte for byte against a mirror of the model,
  with the strip property on every grid point
  (ECMA-48 / ISO/IEC 6429 SGR; Clang User's
  Manual, -fcolor-diagnostics; Maranget, JFP 2007;
  Leroy, CACM 2009).  Honest scope: the grid is
  finite, so model-equals-C++ is a differential
  and the universal quantification is over the
  model; suggested replacements are not rendered
  or modelled.  Not a whole-language or Rust-level
  claim — the limitations section stays, with no
  `sorry`.
- Formal core: trust-zone XP3010–XP3014
  behavioural refinement — a ten-input
  corpus pinning XP3010 extern declaration
  in Logic, XP3011 unsafe block and raw
  pointer in Logic, XP3012 ambient
  authority in Logic, XP3013 top-level
  execution in Logic and UI, XP3014
  `mut_ref` return from Logic and
  `mut_ref` parameter into UI (code, path,
  line, zone, message — exactly what
  ZoneIssue carries; no column/severity/
  help, severity is the caller's mode)
  plus three clean inputs (Engine extern,
  declared `mut_ref` lend into Logic, UI
  `flux`), checked by
  `tests/formal/check_zone_behaviour.py`
  through a new `tests/formal/
  zone_driver.cpp` (wired into
  `make check-formal`) against the real
  C++ zone analysis (Miller, Yee &
  Shapiro, Capability Myths Demolished,
  2003; Jung et al., RustBelt, POPL 2018).
  Corpus differential only, one file at a
  time; multi-file crossing, stdlib-trusted
  paths and the unsafe report remain
  unrefined.  Not a whole-language or
  Rust-level claim — the limitations
  section stays, with no `sorry`.
- Formal core: ownership XP3009–XP3021 rest
  behavioural refinement — a
  sixteen-program corpus pinning XP3009
  capsule aggregate escape, XP3015 mutable
  global in a task/Echo child, XP3016
  non-Send `mut_ref` capture, XP3017
  malformed FFI contract, XP3018 pointer
  extern with no contract (warning, still
  ok), XP3019 non-Sync shared closure,
  XP3020 loan invalidated while live,
  XP3021 local loan into a storing callee,
  partial moves (moved place reused, whole
  value after a field move) and a reborrow
  chain — full emission row each — plus
  five clean programs, checked by
  `tests/formal/
  check_ownership_rest_behaviour.py`
  (wired into `make check-formal`) against
  the real C++ analyser (Tofte & Talpin,
  Inf. Comput. 1997; Jung et al., RustBelt,
  POPL 2018; Findler & Felleisen, ICFP
  2002; Polonius loan analysis; Jung et
  al., Stacked Borrows, POPL 2020).
  Corpus differential only; trust-zone
  XP3010–XP3014 are interface-emitted and
  pinned separately.  Not a whole-language
  or Rust-level claim — the limitations
  section stays, with no `sorry`.
- Dedicated algorithm stdlib module `algo`
  (`~link "algo"`, `library/algo/algo.xh`):
  stable merge sort, sorted bounds, generic
  selection/quickselect/median, prefix sums,
  binary heap / priority queue, union-find,
  graph BFS/DFS/topological sort/Dijkstra,
  and Knuth-Morris-Pratt byte-offset string
  search, written in XPhage over `Vec<T>` and
  reusing `collections` for the small helpers
  that stay canonical there. Golden test
  against a Python oracle
  (`tests/golden/stdlib/algo.xp`); design
  note in `docs/algo-design.md`. No measured
  benchmark yet — complexity notes are
  asymptotic only.

- Formal core: secondary span and rendering
  refinement — a five-program corpus pinning
  the full diagnostic emission (primary span,
  severity, underline, help, secondary span
  and label, suggested replacement, message)
  and the exact formatted rendering for
  duplicate pulse/forge/enum (XP2010/XP2011,
  "previous definition here"), a
  did-you-mean help shape and a shadowing
  warning, checked by
  `tests/formal/check_secondary_behaviour.py`
  (wired into `make check-formal`) through a
  driver that now prints the secondary and
  replacement fields and a render mode
  (Maranget, JFP 2007; Leroy, CACM 2009).
  One finding pinned, not hidden: no corpus
  diagnostic carries a suggested replacement
  and the field has no emission site in the
  compiler today.  Corpus differential only;
  colour rendering, multi-line spans and
  secondary snippets remain unrefined.  Not a
  whole-language or Rust-level claim — the
  limitations section stays, with no
  `sorry`.
- Formal core: LLVM backend behavioural
  refinement — a seven-program corpus (the
  backend five plus a Vec push/index sum and
  a string concatenation) with pinned
  observable behaviour in Lean, checked by
  `tests/formal/check_llvm_behaviour.py`
  (wired into `make check-formal`) on the
  LLVM backend and cross-checked on the
  transpiler, XIL and Lysogen backends where
  present; with no LLVM build the check
  skips loudly rather than passing silently
  (Leroy, CACM 2009; Lattner & Adve, CGO
  2004).  Corpus differential only; no
  concurrency, FFI, capsule or Echo shapes,
  and the formal CI job still checks the
  Lean model while LLVM golden jobs cover
  the wider suite.  Not a whole-language or
  Rust-level claim — the limitations section
  stays, with no `sorry`.
- Formal core: ownership XP3xxx behavioural
  refinement — a ten-program corpus pinning
  XP3001 use of moved value, XP3002 double
  mutable borrow, XP3003 mutation through a
  read-only ref, XP3004 move inside a loop,
  XP3005 returning a ref to a local, XP3006
  moving a borrowed value into `own`, XP3007
  stored borrow and XP3008 invalidated
  container iteration (code, span, severity,
  underline, help, message) plus two clean
  borrow/move programs that must analyse ok,
  checked by
  `tests/formal/check_ownership_behaviour.py`
  (wired into `make check-formal`) against
  the real C++ analyser (Leroy, CACM 2009;
  Maranget, JFP 2007; Weiss et al., Oxide,
  arXiv:1903.00982).  Corpus differential
  only; XP3009–XP3021 capsule/trust-zone/
  Echo/FFI codes, partial moves and reborrow
  chains remain unrefined.  Not a
  whole-language or Rust-level claim — the
  limitations section stays, with no
  `sorry`.
- Formal core: concrete worklist solver —
  the abstract productive-step termination
  now has its implementation: an environment
  plus queue of SSA names, pop, re-evaluate
  the transfer, enqueue uses on change,
  proved to empty the queue within
  measure-plus-one steps (remaining
  potential scaled past any queue growth,
  plus queue length) and to reach a fixpoint
  by information gain only, via the
  stability invariant that an unqueued name
  is already at its transfer value (Wegman &
  Zadeck, TOPLAS 1991; Kildall, POPL 1973;
  Cousot & Cousot, POPL 1977).  Transfer and
  use lists are parameters with explicit
  gain, bounded-uses and locality
  hypotheses; no proof the real backend's
  SCCP transfer satisfies them and no
  separate executable-edge queue.  Not a
  whole-language or Rust-level claim — the
  limitations section stays, with no
  `sorry`.
- Formal core: iterated-frontier
  minimality — phi placement is now proved
  minimal in the valid-placement form: the
  iterated dominance frontier of the
  definition sites is a valid placement
  (closed under the frontier of definitions
  and placed phis) and every valid placement
  contains it; Cytron's worklist over
  frontier lists read off the computed
  dominator sets is proved to terminate
  within the block count and to place
  exactly the iterated frontier, no missing
  merge and no extra phi (Cytron, Ferrante,
  Rosen, Wegman & Zadeck, TOPLAS 1991;
  Cooper, Harvey & Kennedy, 2001, frontier
  lists from computed dominators).
  Minimality is against the stated
  valid-placement predicate, not Cytron's
  convergent-paths formulation; pruned SSA
  is not modelled and no proof the real
  backend places phis this way.  Not a
  whole-language or Rust-level claim — the
  limitations section stays, with no
  `sorry`.
- Formal core: dominator algorithm — the
  SSA-construction definitions now have
  their computation, in the iterative
  dataflow form Cooper, Harvey & Kennedy
  start from: candidate dominator sets
  shrinking from every block by
  `Dom(entry) = {entry}`,
  `Dom(n) = {n} ∪ ⋂ Dom(preds)`, proved to
  reach a fixpoint within the initial
  candidate count and to be exact there —
  computed membership if and only if
  Prosser dominance — with immediate
  dominators extracted from the computed
  sets (Cooper, Harvey & Kennedy, Rice
  TR-06-33870, 2001; Lengauer & Tarjan,
  TOPLAS 1979, cited for the complexity
  trade; Kildall, POPL 1973, termination).
  Set-based dataflow only: not the
  intersect walk over idom pointers, not
  Lengauer–Tarjan, no complexity bound
  beyond termination, and no proof the real
  backend computes dominators this way.
  Not a whole-language or Rust-level claim
  — the limitations section stays, with no
  `sorry`.
- Formal core: alias worklist with field
  and context sensitivity — the Andersen
  constraint layer now has its solver: a
  concrete fact-list worklist proved to stay
  inside every solution (leastness), reach
  every derivable fact in finitely many
  rounds (completeness), be a solution
  exactly when a round adds nothing, and
  terminate within the finite fact
  universe's size; field locations and
  per-context variables are name encodings
  proved injective on their bounded ranges
  and mutually disjoint, with examples
  showing sibling fields and distinct
  contexts deriving nothing about each other
  (Andersen, DIKU 94/19, 1994; Pearce, Kelly
  & Hankin, PASTE 2004, field sensitivity;
  Shivers, PLDI 1988, and Smaragdakis &
  Balatsouras, 2015, context sensitivity).
  Abstract constraint list only: no proof
  the real backend runs this solver or its
  pointers refine these constraints, fields
  bounded below 256, one flat context
  number, no flow sensitivity.  Not a
  whole-language or Rust-level claim — the
  limitations section stays, with no
  `sorry`.
- Formal core: backend behavioural
  refinement — a five-program corpus with
  pinned observable behaviour (stdout, exit
  code) in Lean, checked by
  `tests/formal/check_backend_behaviour.py`
  (wired into `make check-formal`) on the
  transpiler, XIL and Lysogen native
  backends: precedence arithmetic, loop sum,
  if/else function, recursive fib(10)=55,
  string beam with exit 3 (Leroy, CACM 2009,
  observable-behaviour preservation by
  differential testing).  Corpus
  differential only; LLVM backend not
  exercised here, aggregates/concurrency
  rest on golden + random differential.  Not
  a whole-language or Rust-level claim — the
  limitations section stays, with no
  `sorry`.
- Formal core: diagnostic emission
  refinement — over a four-program
  multi-line corpus, span line/col, severity,
  underline length, help attachment and
  message are pinned in Lean and checked by
  `tests/formal/check_diag_behaviour.py`
  (wired into `make check-formal`) against
  the real C++ analyser: XP2001 points at
  the misspelled name with a six-character
  underline and help attached, XP2020 is a
  warning without help (Maranget, JFP 2007;
  Leroy, CACM 2009).  Corpus differential
  only; secondary spans, replacements,
  rendering and XP3xxx emission unrefined.
  Not a whole-language or Rust-level claim —
  the limitations section stays, with no
  `sorry`.
- Formal core: behavioural refinement of the
  analyser — a six-program corpus with
  diagnostics (code and message, emission
  order) and ok verdict pinned in Lean, and
  `make check-formal` now also runs
  `tests/formal/check_sema_behaviour.py`
  over a driver around the real C++
  lexer+parser+analyser
  (`tests/formal/sema_driver.cpp`): XP2001
  undefined name, XP2065 initializer/return
  type mismatch, XP2020 shadowing warning
  (still ok), clean program, XP2004 wrong
  argument count; a Lean theorem proves
  every pinned code is in the 77-code
  registry (Leroy, CACM 2009; Maranget, JFP
  2007, diagnostics as specified behaviour).
  Corpus differential only; spans pinned
  next, ownership/generics/traits unrefined.
  Not a whole-language or Rust-level claim —
  the limitations section stays, with no
  `sorry`.
- Formal core: behavioural refinement of the
  parser — a six-program corpus with full AST
  preorder (depth, node kind, value) and
  parse error count is pinned in Lean, and
  `make check-formal` now also runs
  `tests/formal/check_parse_behaviour.py`,
  which compiles a driver around the real
  C++ lexer+parser
  (`tests/formal/parse_driver.cpp`) and
  checks exactly those shapes (Pratt, POPL
  1973, precedence grouping made the checked
  fact: `1 + 2 * 3`, `1 + 2 == 3`, pipeline;
  Leroy, CACM 2009, refinement by
  differential testing): pulse/parameters,
  shadow, if/else, while, assignment, enum
  variants, beam.  Corpus differential only,
  not a proof over all inputs; spans, error
  recovery, generics and the analyser remain
  unrefined.  Not a whole-language or
  Rust-level claim — the limitations section
  stays, with no `sorry`.
- Formal core: sparse solver termination —
  the SCCP worklist's missing piece is
  proved in potential-function form (Wegman
  & Zadeck, TOPLAS 1991, finite-height
  lattice; Kildall, POPL 1973, iterative
  dataflow termination; Cousot & Cousot,
  POPL 1977, least fixpoint): over a finite
  SSA name list, remaining potential (sum of
  two-minus-height) strictly decreases at
  every productive step — pointwise gain
  with one strict gain — so no infinite
  productive run exists and at most twice as
  many productive steps as names can occur
  before a fixpoint.  Abstract step relation
  only: no concrete queue implementation
  proved, and no claim about the real
  backend's solver.  Not a whole-language or
  Rust-level claim — the limitations section
  stays, with no `sorry`.
- Formal core: SSA construction layer —
  dominance over CFG paths (Prosser, 1959),
  strict dominance and the immediate
  dominator characterised, the dominance
  frontier as Cytron et al. (TOPLAS 1991)
  define it (where phi-functions go), and
  the renaming discipline (version counter
  plus per-register stack) are mechanized:
  entry dominates everything, dominance is
  transitive by a path-prefix lemma, a join
  outside a block's strict region is in its
  frontier (diamond example), definitions
  mint fresh increasing versions, a use sees
  the stack top, and popping a subtree
  restores the enclosing version exactly.
  Lengauer–Tarjan (TOPLAS 1979) and
  Cooper–Harvey–Kennedy (2001) cited as the
  computation side, not mechanized; no
  iterated-frontier minimality proof and no
  claim the real backend builds SSA this
  way.  Not a whole-language or Rust-level
  claim — the limitations section stays,
  with no `sorry`.
- Formal core: alias analysis — Andersen's
  inclusion-based points-to constraints are
  mechanized (Andersen, DIKU TR 94/19, 1994:
  address-of seeds, copy as subset, load/store
  as conditional subsets; Steensgaard, POPL
  1996, the unification alternative not taken;
  Cousot & Cousot, POPL 1977, sound
  over-approximation): solutions are closed
  under intersection so a least solution
  exists, membership propagates along copy
  chains and through loads/stores, may-alias
  is a shared abstract location, and the
  bridge theorem shows disjoint points-to
  sets under a sound concrete state mean the
  concrete locations really differ — the
  licence scheduling and LICM consume.
  Constraint/soundness layer only: no solver
  worklist proved, no field/context/flow
  sensitivity, and no claim the real backend
  runs this analysis.  Not a whole-language
  or Rust-level claim — the limitations
  section stays, with no `sorry`.
- Formal core: diagnostic registry pinned in
  full — all 77 codes of the C++ registry are
  now named in the Lean model in registry
  order, and `tests/formal/check_refinement.py`
  checks the table against `diagnostic.cpp`
  exactly instead of only checking that the 22
  codes the model happened to name exist
  (Leroy, CACM 2009, refinement by extraction;
  Maranget, JFP 2007, diagnostics as specified
  behaviour).  The 55 previously unmodelled
  codes are closed at the inventory level.
  Registry refinement only: nothing shows any
  code is emitted where it should be, or that
  messages, spans or severities agree.  Not a
  whole-language or Rust-level claim — the
  limitations section stays, with no `sorry`.
- Formal core: behavioural refinement of the
  lexer — the modelled lexer's token streams
  are pinned on a seven-input corpus in Lean,
  and `make check-formal` now also runs
  `tests/formal/check_lex_behaviour.py`, which
  compiles a driver around the real C++ lexer
  (`tests/formal/lex_driver.cpp`) and checks it
  produces exactly those streams, kind, value
  and suffix, on exactly those inputs (Leroy,
  CACM 2009, refinement by differential testing;
  Pratt, POPL 1973, maximal munch): keyword
  against longer identifier, the ~link token,
  comments, operator maximal munch, suffixed
  and radix literals, strings, f-strings, char
  literals, tuple indices.  Corpus differential
  only, not a proof over all inputs; positions,
  error recovery and parser/analyser behaviour
  remain unrefined.  Not a whole-language or
  Rust-level claim — the limitations section
  stays, with no `sorry`.
- Formal core: SSA form and phi nodes for
  SCCP — versioned names (register, version)
  with a lattice value per version (Cytron,
  Ferrante, Rosen, Wegman & Zadeck, TOPLAS
  1991: single assignment, phi-functions at
  merges; Wegman & Zadeck, TOPLAS 1991,
  executable edges and the sparse worklist;
  Cousot & Cousot, POPL 1977, soundness): a
  phi value is the least upper bound of its
  incoming versions, a constant phi comes from
  a constant incoming version and every
  constant incoming version agrees with it, a
  phi over executable predecessors ignores dead
  predecessors entirely (a dead arm's distinct
  constant cannot poison the merge), defining
  versions in a duplicate-free list never
  disturbs an earlier version, and def-use
  edges route a changed name exactly to its
  recorded uses.  Modelled data layer only: no
  dominance/dominance-frontier computation, no
  renaming pass over a CFG, no proved sparse
  solver, and no claim the real backend builds
  this form.  Not a whole-language or
  Rust-level claim — the limitations section
  stays, with no `sorry`.
- Formal core: memory-dependence scheduling —
  the scheduling licence now covers plain loads
  and stores beside assignments (Bernstein,
  IEEE Transactions on Electronic Computers
  1966, three disjointness conditions; Allen &
  Kennedy, 2002, ch. 2, data dependence: one
  location with at least one store is dependent;
  Muchnick, 1997, alias analysis as the licence
  for moving loads past stores; Leroy, CACM
  2009, preservation): independence is the
  register Bernstein conditions plus the memory
  condition — same location only when both
  accesses are loads — and is exactly the
  absence of the named register and memory
  dependences; an independent adjacent pair
  swaps in both directions with same final
  registers and memory and traces equal as
  multisets (the trace order itself permutes,
  stated plainly); same-location load/store and
  store/store pairs are never independent.
  Modelled fragment only: literal locations
  (real alias analysis unmodelled), plain
  accesses only (acquire/release never
  reordered), straight-line adjacent swaps, no
  latency/resource model, and no claim the real
  backend proves accesses disjoint.  Not a
  whole-language or Rust-level claim — the
  limitations section stays, with no `sorry`.
- Formal core: C++ table refinement check —
  the modelled front-end tables are now
  mechanically checked against the real C++
  implementation on every `make check-formal`
  (`tests/formal/check_refinement.py` extracts
  both sides and fails on disagreement):
  the 83-word keyword table exact in source
  order, the 48 operator spellings as sets,
  the type-suffix table exact in longest-match
  order, precedence for every operator
  spelling (the `Prec` enum composed with
  `token_prec`), the eleven right-associative
  assignment operators, and every diagnostic
  code the model names present in the C++
  registry (22 of 77 codes named; the other
  55 reported unmodelled).  The modelled
  tables are also pinned in full in Lean.
  All tables currently agree; no compiler
  code changed.  Table refinement only: this
  does not show the C++ lexer, parser or
  analyser behave as the model does beyond
  these tables, and it is not a
  whole-language or Rust-level claim — the
  limitations section stays, with no `sorry`.
- Formal core: sparse conditional constant
  propagation — the Wegman–Zadeck lattice
  (undefined, constant, overdefined) over the
  single-thread fragment, standing on the
  earlier constant-propagation pass
  (Wegman & Zadeck, "Constant propagation
  with conditional branches", ACM
  Transactions on Programming Languages and
  Systems, 1991: three-level lattice, meet at
  merges, executable-edge tracking, worklists;
  Cousot & Cousot, POPL 1977, on the
  soundness relation; Kildall, POPL 1973, on
  transfer functions and fixpoints; Leroy,
  CACM 2009, on the preservation statement):
  the meet is the least upper bound in the
  information order with height two strict
  steps per register, abstract evaluation is
  sound, a constant branch condition makes
  only one edge executable so a dead arm
  cannot poison a live constant, preservation
  holds exactly in both directions — same
  trace, same final registers, same final
  memory — and modelled worklist rounds over
  block transfer functions only gain
  information, preserve agreement, and a
  stable round is a fixpoint.  Modelled
  fragment only: structured control flow with
  bounded repeats unrolled, no SSA form, phi
  nodes or sparse def-use worklist, and C++
  front-end refinement still unmodelled; this
  is not a whole-language or Rust-level
  claim, and the limitations section stays —
  with no `sorry`.
- Formal core: instruction scheduling —
  dependence-preserving reordering of a
  straight-line assignment block (Bernstein,
  "Analysis of programs for parallel
  processing", IEEE Transactions on
  Electronic Computers, 1966: write/write,
  write/read and read/write sets disjoint;
  Muchnick, *Advanced Compiler Design and
  Implementation*, 1997, and Allen & Kennedy,
  *Optimizing Compilers for Modern
  Architectures*, 2002, on scheduling as
  dependence-preserving reordering; Leroy,
  CACM 2009, on the preservation statement):
  independent assignments commute exactly,
  every reordering built from adjacent
  independent swaps preserves runs in both
  directions — same trace, same final
  registers, same final memory — and is a
  permutation of the block, and a concrete
  list scheduler that pushes each instruction
  as late as its dependences allow is proved
  to stay inside that licence, never crossing
  a read-after-write, write-after-read or
  write-after-write dependence.  Modelled
  fragment only: assignments only (reads and
  writes keep their order, no memory or alias
  analysis), no scheduling across branches,
  loops or calls, no latency or resource
  model, and full SCCP and C++ front-end
  refinement still unmodelled; this is not a
  whole-language or Rust-level claim, and the
  limitations section stays — with no
  `sorry`.
- Formal core: loop-invariant code motion —
  an invariant assignment heading a bounded
  repeat's body is hoisted before the loop
  (Muchnick, *Advanced Compiler Design and
  Implementation*, 1997, on loop optimization:
  operands unmodified in the loop, moved to
  the preheader only when the move cannot
  change observable behaviour, including the
  zero-trip condition; Allen, SIGPLAN 1970,
  on the dataflow framing of loop
  optimization; Leroy, CACM 2009, on the
  preservation statement): a writes analysis
  frames every run to the registers it may
  define, the invariance side condition
  (target and operands unwritten by the rest
  of the body, target unread by the
  right-hand side) keeps the invariant value
  stable across iterations, and preservation
  holds exactly in both directions for a
  loop running at least once — same trace,
  same final registers, same final memory.
  Modelled fragment only: only an invariant
  assignment heading the body (no general
  invariant computation, strength reduction
  or loop rotation), bounded repeats only,
  writes and reads never hoisted, and
  scheduling and full SCCP still unmodelled;
  this is not a whole-language or Rust-level
  claim, and the limitations section stays —
  with no `sorry`.
- Formal core: inlining small pulses — a call
  form for the single-thread fragment
  (`call body`, a zero-argument pulse sharing
  the caller's register file) and a
  size-threshold inliner splicing the body in
  place of the call (Muchnick, *Advanced
  Compiler Design and Implementation*, 1997,
  on procedure optimization and size-gated
  inlining; Appel, *Modern Compiler
  Implementation*, 1998, on inlining as the
  enabling step for interprocedural
  optimization; Leroy, CACM 2009, on passes
  proved semantics-preserving and composed):
  preservation holds exactly in both
  directions at every size bound — same
  trace, same final registers, same final
  memory — the pass never increases the
  number of call sites, a bound at least the
  largest body removes every call, and a
  call above the bound is kept verbatim.
  Modelled fragment only: no arguments,
  return value, parameter binding or
  alpha-renaming against capture, no
  recursive calls, separate compilation or
  profile-guided threshold, and LICM,
  scheduling and full SCCP still unmodelled;
  this is not a whole-language or Rust-level
  claim, and the limitations section stays —
  with no `sorry`.
- Formal core: dead-assignment elimination —
  a backward liveness analysis over the
  single-thread fragment (Kildall, POPL 1973,
  on dataflow fact pools and generate/kill
  transfer, here backward with union at
  merges; Leroy, CACM 2009, CompCert, on
  dead-code elimination proved against an
  observable-behaviour semantics rather than
  every register; Cousot & Cousot, POPL 1977,
  on the agreement relation between original
  and transformed states): an assignment
  whose target is not live-out is replaced
  by `skip`, while writes, reads, acquire
  reads, release writes and branch
  conditions are never removed, and
  preservation holds in both directions
  under the weakened observation — same
  trace, same final memory, same value in
  every live-out register, dead registers
  free to differ — with the composed
  copy-then-dead-assignment pipeline removing
  the copy assignment itself exactly when
  its target is dead, and the
  never-reads-the-scratch discipline
  preserved.  Modelled fragment only:
  liveness by structural recursion with
  `repeatN` unrolled (no control-flow-graph
  fixpoint, no unbounded-loop layer), only
  assignments removed, the live-out set
  supplied by the caller, no concurrent
  layer, and inlining, LICM, scheduling and
  full SCCP still unmodelled; this is not a
  whole-language or Rust-level claim, and
  the limitations section stays — with no
  `sorry`.
- Formal core: copy propagation across
  statements — a forward known-copy
  environment over the single-thread fragment
  (Kildall, POPL 1973, on fact pools,
  generate/kill transfer and intersection at
  merges; Sagiv, Reps & Horwitz, POPL 1995, on
  copy-constant propagation interpreting
  `x := y`; Cousot & Cousot, POPL 1977, on the
  soundness relation an abstract state must
  satisfy; Cytron et al., TOPLAS 1991, for the
  SSA form not modelled here): substitution of
  a copy's source register preserves every
  expression value under an agreeing
  environment, an assignment records the copy
  its substituted right-hand side names (so
  copy chains collapse at the assignment),
  assignment and reads kill the target's fact
  and every fact naming the target as source,
  joins keep exactly the copies both arms
  agree on, the pass preserves runs exactly in
  both directions — same trace, same final
  registers, same final memory — with the
  outgoing environment agreeing with the final
  register file, it preserves the
  never-reads-the-scratch discipline, and the
  composed copy-then-constant pipeline
  preserves runs exactly.  Modelled fragment
  only: the copy assignment itself stays (no
  copy-assignment removal or
  dead-assignment elimination — final
  registers are observable in this model), no
  SSA form, phi nodes or sparse worklist, no
  copy coalescing or register allocation,
  inlining (the fragment has no call form),
  LICM, scheduling or full SCCP, no concurrent
  or unbounded-loop layer, and `repeatN` is
  unrolled in the transformed program; this is
  not a whole-language or Rust-level claim, and
  the limitations section stays — with no
  `sorry`.
- Formal core: ownership semantic-analysis fragment —
  the qualifier lattice (`own`/`mut_ref`/`ref`/plain
  value, downgrades to `ref`, `ref` to `mut_ref` as
  XP3003 and `ref`/`mut_ref` to `own` as XP3006), the
  stored-borrow check XP3007 over type shapes (forge
  field, enum payload, generic argument and tuple
  element are stored positions rejecting a borrow,
  parameter/return/local-binding boundaries accept a
  top-level `ref`/`mut_ref`, and a closure type re-opens
  the boundary for its own parameter and return), and a
  statement-level mode-flow checker with value semantics
  by default (plain copy leaves the source live, only a
  move into `own` moves it), live/moved state, parameter
  provenance for borrow returns (XP3005), and live
  shared/mutable borrows, mirroring
  `compiler/xphage_sema` (Jung, Jourdan, Krebbers &
  Dreyer, RustBelt, POPL 2018, on exclusive mutable
  ownership and aliasing XOR mutability; Weiss et al.,
  Oxide, arXiv:1903.00982, on source-level borrow
  checking): qualifier-flow rejection is exactly the
  XP3003/XP3006 diagnostic, the stored-borrow check is
  sound and complete against its judgement in both
  positions, every accepted step and every accepted
  program (and prefix) maintains aliasing XOR
  mutability — no simultaneous mutable alias — an
  accepted mutable borrow is the only live borrow of
  its origin, an accepted write is never through a
  `ref`, an accepted move into `own` is never of
  borrowed storage, and an accepted borrow return
  aliases a borrowed parameter.  Modelled fragment
  only: no place paths or partial moves, borrow
  invalidation or loan liveness, capsule escape, region
  inference, generics, closure capture of borrows, or
  the rest of semantic analysis, and nothing shows the
  C++ analyser emits this shape; fuller optimization
  (copy propagation rest, dead-assignment elimination,
  inlining, LICM, scheduling, full SCCP) remains, this
  is not a whole-language or Rust-level claim, and the
  limitations section stays — with no `sorry`.
- Formal core: real lexer tokenisation and Pratt
  grammar fragment — the exact 83-word keyword table,
  word/identifier maximal munch, decimal/hex/binary
  integers with `_` separators and decimal normalisation,
  float fraction/exponent forms, the type-suffix table
  with its boundary rule and legacy `f` suffix, the
  after-`.` tuple-index number rule, strings/f-strings
  with simple, `\xNN` and `\u{...}` escapes, char
  literals, `~link` versus `~`, every multi-character
  operator by longest match, whitespace and line/block
  comments, the error token and EOF sentinel, mirroring
  `compiler/xphage_lexer/src/lexer.cpp`; and the real
  precedence table (assign 1 through call 15, `&&`
  looser than `==`) with assignment-only right
  associativity, prefix unary, parentheses, and a
  `pulse`/`shadow`/`return`/`beam`/`if`/`while`
  statement fragment with mode-qualified parameters and
  optional semicolons, mirroring
  `compiler/xphage_parse/src/parser.cpp` (Lasser &
  Egolf, LangSec 2021, on maximal-munch lexer
  correctness; Chassot & Kunčak, arXiv:2510.18479, on
  longest-match invertible lexing; Pratt, POPL 1973, on
  top-down operator precedence): lexing is total with
  exactly one trailing EOF and deterministic, complete
  words classify by the keyword table, longest match
  holds for operators, printing canonical tokens with
  space separators and re-lexing returns the same token
  sequence, precedence/associativity examples parse as
  the real table dictates, a fully parenthesised
  canonical expression parses back to itself consuming
  exactly its printed tokens, and whole pulses lex and
  parse through the pipeline.  Modelled fragment only:
  no line/column positions or diagnostic list, no UTF-8
  char decoding beyond one `Char` code point, no
  f-string interpolation parsing, no postfix
  call/index/member/`?` parsing, generics or the rest
  of the declaration grammar, and nothing shows the
  C++ lexer or parser emits this shape; ownership sema
  remains the next unmodelled piece, this is not a
  whole-language or Rust-level claim, and the
  limitations section stays — with no `sorry`.
- Formal core: constant propagation across
  statements — a forward known-constant
  environment over the single-thread fragment
  (Wegman & Zadeck, TOPLAS 1991, on constant
  propagation with conditional branches and
  executable-edge pruning; Cousot & Cousot,
  POPL 1977, on abstract interpretation and
  the soundness relation an abstract state
  must satisfy; Cytron et al., TOPLAS 1991,
  for the SSA form not modelled here):
  substitution of known constants preserves
  every expression value under an agreeing
  environment, assignment records the constant
  its folded right-hand side produces, a read
  kills its target's constant, a literal folded
  condition keeps only the selected branch, a
  non-literal condition joins the two arms'
  environments keeping exactly the constants
  both agree on, bounded repeats unroll one
  analysed iteration at a time, and the pass
  preserves runs exactly in both directions —
  same trace, same final registers and memory —
  with the outgoing environment agreeing with
  the final register file.  Modelled fragment
  only: no SSA construction, sparse worklist
  or phi nodes (not full SCCP over a CFG), no
  copy propagation of unknown-register copies,
  no dead-assignment elimination, inlining,
  LICM, strength reduction or scheduling, no
  propagation over the concurrent or
  unbounded-loop layers, and nothing shows the
  real optimizer emits this shape; the real
  lexer/grammar and ownership sema remain
  unmodelled; not a whole-language or
  Rust-level claim, and the limitations section
  stays — with no `sorry`.
- Formal core: unbounded loops and divergence
  core — `while` over the operational fragment
  with an inductive terminating judgement and
  divergence in approximation form (Leroy &
  Grall, Information and Computation 2009, on
  coinductive big-step semantics for diverging
  evaluations; Cousot & Cousot, POPL 1992, on
  the inductive/coinductive pair; Blazy &
  Leroy, Journal of Automated Reasoning 2009,
  for the Clight loop exit/step rules; Hoare,
  CACM 1969, and Dijkstra, 1976, for the loop
  variant): terminating runs are exactly finite
  iteration counts in both directions, exit and
  step inversion hold, loop traces carry only
  the running thread's surface accesses, an
  invariant with an always-true condition and
  an always-runnable body proves divergence
  (`while 1 skip` diverges), prefixes truncate
  and compose with terminating continuations,
  a strictly decreasing natural measure proves
  termination, read-free statements are proved
  deterministic and for a deterministic body
  divergence and termination exclude each
  other, the flag-clearing loop terminates and
  does not diverge, and the flag-reading loop
  both terminates and diverges as candidates,
  so exclusivity really needs determinism.
  Modelled fragment only: divergence is
  arbitrarily long finite prefixes, not a
  coinductive derivation or an infinite trace,
  no break/continue, no loops over the
  concurrent layer, no interleaving of a
  diverging thread and no fairness claim, and
  nothing shows the real compiler emits this
  shape; the real lexer/grammar, ownership
  sema and fuller optimization (SCCP/copy-prop/
  inlining/LICM) remain unmodelled; not a
  whole-language or Rust-level claim, and the
  limitations section stays — with no `sorry`.
- Formal core: locks core
  — blocking-mutex trace admissibility over
  concurrent accesses (Dijkstra, EWD 123,
  1965, on the critical-section problem and
  semaphore P/V; Hoare, CACM 1974, on
  monitors; the C++ mutex requirements on
  blocking lock, unlock synchronizing-with
  the next lock, and undefined unlock or
  re-lock by a non-owner/owner; RC11,
  PLDI 2017, for the release/acquire
  synchronizes-with shape): a lock event is
  admissible only when the lock is free, an
  unlock only by the holder, admissibility
  composes and decomposes over append with a
  determined final state, holders and free
  locks persist across traces that do not
  touch them, and mutual exclusion is proved
  — no admissible trace locks a mutex a
  second time before an unlock intervenes,
  so critical sections cannot overlap and
  re-locking is inadmissible; try-lock
  succeeds exactly when free; two-lock
  deadlock is reachable and stuck, and
  starvation is admissible for every
  repetition count, so no fairness is
  claimed; the unlock-to-next-lock edge
  composes with program order so a
  lock-protected write happens-before the
  next holder's read; two lock-protected
  increments end at 2 where the unprotected
  interleaving ends at 1; and a counting
  semaphore in miniature satisfies the
  permit invariant, blocks P at zero, and
  at one permit admits no second P without
  a V.  Modelled fragment only: trace
  admissibility, not a scheduler with wait
  queues or wake order, non-recursive
  exclusive locks only (no shared locks,
  condition variables, timed waiting, lock
  ordering or deadlock detection — deadlock
  is shown reachable), happens-before not
  yet merged into the graph layer, and
  nothing shows the real runtime or compiler
  emits this shape; unbounded loops, the
  real lexer/grammar, ownership sema and
  fuller optimization (SCCP/copy-prop/
  inlining/LICM) remain unmodelled; not a
  whole-language or Rust-level claim, and
  the limitations section stays — with no
  `sorry`.
- Formal core: interleaving and scheduling core
  — a shuffle semantics for two concurrent
  traces (Lamport, IEEE Trans. Computers 1979,
  on sequential consistency as one order
  preserving each thread's program order;
  Hoare, CACM 1978, on interleaving composition;
  Blumofe & Leiserson, JACM 1999, on the
  fork-join shape where spawn enables child and
  parent continuation and join waits): an
  interleaving preserves each trace's order
  (sublist), length, membership and
  multiplicities, both sequential orders are
  interleavings, execution under an explicit
  schedule merges exactly the interleavings (a
  complete schedule's merge is an interleaving
  and every interleaving arises from a schedule
  with exact turn counts), round-robin offers
  equal turns and completes both traces,
  projecting an interleaving onto a thread id
  recovers that thread's trace, and folding an
  interleaved trace over memory is
  schedule-independent when the two sides write
  disjoint locations — every schedule ends in
  the sequential memory — while two writes to
  one location provably race, ending in
  different memories under the two orders; a
  spawn-parallel package brackets a child run
  and a parent continuation run between spawn
  and join markers with no relaxed or SC entry.
  Modelled fragment only: two finite traces, no
  n-thread or dynamic scheduling, blocking,
  locks, channels or work stealing, no liveness
  claim for infinite executions, read values
  are those recorded in the traces so `rf`/`mo`
  are still not generated from an interleaving
  and no consistent candidate is shown to arise
  from one, register files are not interleaved,
  and nothing shows the real runtime scheduler
  is round-robin; locks, unbounded loops, the
  real lexer/grammar, ownership sema and fuller
  optimization (SCCP/copy-prop/inlining/LICM)
  remain unmodelled; not a whole-language or
  Rust-level claim, and the limitations section
  stays — with no `sorry`.
- Formal core: assembling and linking core
  — a word-granularity model of the XCU
  relocatable-object shape (sections, symbol
  table, relocation table) with an assembler
  from symbolic items (literal words, labels,
  absolute and PC-relative references) and a
  static linker (Kell, Mulligan & Sewell,
  OOPSLA 2016, on ELF static linking as section
  placement plus symbol resolution plus
  relocation; Kang et al., POPL 2016, on
  separate compilation correctness including
  the link step; the System V gABI ELF symbol
  and relocation chapters for local/global/weak
  binding and `S + A` / `S + A - P` relocation
  expressions): layout is proved aligned,
  ordered and non-overlapping across object
  boundaries, resolution is proved sound (a
  resolved global is a strong or weak definition
  address, or zero for an undefined weak),
  duplicate strong definitions and missing
  globals refuse the whole link instead of
  choosing or inventing an address, locals never
  consult another object, patching preserves
  section lengths and every non-relocated word
  and writes exactly `S + A` resp. `S + A - P`
  into relocated slots, assembled objects are
  proved well-formed with labels at their
  fragment offsets, and appending an empty
  object changes neither layout nor the linked
  image.  Modelled fragment only: contents are
  words, not bytes, so instruction encoding,
  relocation field widths and overflow checks
  and the other XCU relocation types (PLT/GOT,
  TLS, AArch64 page/offset pairs) are absent,
  and there are no archives, common symbols,
  dynamic linking, entry/startup synthesis or
  ELF/XCU serialisation, and nothing yet shows
  the real backend emits these objects or the
  real linker implements this resolution order;
  interleaving/scheduling, locks, unbounded
  loops, the real lexer/grammar and ownership
  sema remain unmodelled; not a whole-language
  or Rust-level claim, and the limitations
  section stays — with no `sorry`.
- Formal core: optimization pipeline modelling
  — a two-pass optimizer over the modelled
  surface fragment (constant folding and
  dead-branch elimination, Wegman & Zadeck,
  ACM TOPLAS 1991; SSA as the real pipeline's
  representation, Cytron et al., ACM TOPLAS
  1991; per-pass preservation composing,
  Leroy, CACM 2009): literal addition and
  equality fold at compile time with the
  additive identity laws, an if/else whose
  folded condition is a literal keeps only the
  branch that literal selects, a bounded
  repeat of count zero and sequencing with
  skip drop out, and fences, spawn/join and
  every access statement keep their shape and
  mode — the passes are proved to preserve
  runs exactly at both layers (same trace,
  same final registers, same final memory, in
  both directions, so no executable access is
  removed or reordered), to preserve the
  never-reads-the-scratch discipline, and to
  compose with the front end and lowering so
  the raw-to-surface-to-optimized-to-core path
  adds and removes no observable behaviour.
  Modelled fragment only: no SSA construction
  or dataflow analysis yet propagates
  constants across statements (full sparse
  conditional constant propagation is not
  modelled), no copy propagation,
  dead-assignment elimination, inlining,
  loop-invariant code motion, strength
  reduction, instruction scheduling or access
  reordering, aggregates, calls, locks, RMW
  statements and unbounded loops are absent,
  and assembling and linking and
  interleaving/scheduling remain unmodelled;
  not a whole-language or Rust-level claim,
  and the limitations section stays — with no
  `sorry`.
- Formal core: front-end modelling — a raw
  parser-output AST for the modelled fragment
  (named variable occurrences, assign/read
  targets by name, plain/acquire reads,
  plain/release writes, sequencing,
  value-dependent if/else, bounded repeat,
  acquire/release/acq-rel fences, structured
  spawn/join) now elaborates through a sema
  environment to the proven surface fragment
  (parser correctness as validation against a
  grammar, Jourdan, Pottier & Leroy, ESOP
  2012; static semantics proved syntactically,
  Wright & Felleisen, Information and
  Computation 1994; names replaced by integers
  in the elaborated form, de Bruijn, 1972;
  surface/core elaboration, Harper, 2016):
  the decidable sema checker is proved sound
  and complete with respect to elaboration at
  all three layers (it accepts exactly what
  elaborates and rejects exactly what does
  not, undeclared names rejected in expression,
  assignment and read-target position),
  elaboration preserves statement shape and
  access mode so sema cannot silently change a
  mode, a concrete slot allocator that skips
  the reserved scratch register is proved to
  reserve it, to be injective (distinct names
  never alias) and to resolve exactly the
  declared names, and under a reserving
  environment every elaborated program is
  proved to satisfy the never-reads-the-scratch
  discipline lowering was previously stated
  under as an assumption — so the composed
  raw-to-surface-to-core path is proved to add
  and remove no observable behaviour (same
  traces, same final memory).  Modelled
  fragment only: no lexer, grammar or LR
  automaton yet shows the real parser produces
  this tree from source text, sema checks
  declaredness only (no ownership, borrowing,
  capsule or effect checking, no scopes or
  shadowing), aggregates, calls, locks, RMW
  statements and unbounded loops are absent,
  the allocator is the fragment's slot
  assignment rather than the real register
  allocator, and the real optimization
  pipeline, assembling and linking, and
  interleaving/scheduling remain unmodelled;
  not a whole-language or Rust-level claim, and
  the limitations section stays — with no
  `sorry`.
- Formal core: full-surface lowering — the
  modelled surface statement layer (assign,
  plain/acquire reads, plain/release writes,
  sequencing, value-dependent if/else, bounded
  repeat, acquire/release/acq-rel fences,
  structured spawn/join) now lowers to a core
  form and the lowering is proved to preserve
  semantics in both directions (simulation and
  behaviour refinement, Leroy, CACM 2009;
  refinement as the correctness relation,
  Pnueli, Siegel & Singerman, TACAS 1998;
  values named before use, Flanagan et al.,
  PLDI 1993): writes and branches move their
  expression into a reserved scratch register
  first so core stores/branches read only a
  register, sequencing becomes a flat block,
  bounded repeat unrolls to a block of exactly
  that many copies, access modes are typed
  fields of the core syntax (no relaxed or SC
  access can be written), every surface run
  lowers to a core run with the same final
  memory and mapped trace exactly the surface
  trace (thread, location, value, kind and
  mode preserved access by access), every core
  run of a lowered program comes from a
  surface run with the same trace and final
  memory so lowering adds and removes no
  observable behaviour, registers agree
  outside the scratch register for programs
  that never read it, and the mapped lowered
  trace feeds the candidate-graph translation
  to the same graph.  Modelled fragment only:
  no parser or semantic analysis yet shows the
  real front end produces this statement shape
  or reserves the scratch register, aggregates,
  calls, locks, RMW statements and unbounded
  loops are absent, the core form is a
  statement-level IR — the real optimization
  pipeline, register allocation beyond the one
  scratch, assembling and linking are not
  modelled and the arithmetic backends are not
  yet composed with this lowering — and
  spawn/join stays structured with no
  interleaving/scheduling; not a
  whole-language or Rust-level claim, and the
  limitations section stays — with no `sorry`.
- Formal core: plain-location discipline
  derivation — the guarded plain package's
  graph hypothesis is now derived from a
  surface location classification (plain
  normal data vs atomic communication;
  Boehm & Adve, PLDI 2008; RC11, Lahav et
  al., PLDI 2017; RA+NA split, Kaiser et
  al., ECOOP 2017): a well-formed access's
  mode is plain exactly at plain locations,
  no well-formed program mixes plain and
  non-plain accesses at one location, the
  translated graph of a well-formed surface
  program satisfies the plain-location
  discipline (location 0 plain, for the
  out-of-bounds default events; in-bounds
  form unconditional), operational and
  concurrent statement well-formedness is
  preserved into every generated trace
  including spawn/join children, a boolean
  checker decides well-formedness exactly,
  the guarded message-passing program meets
  the discipline by derivation, a mixed
  plain/release program is well-formed
  under no classification and its graph
  violates the discipline, and the guarded
  package applies with the discipline
  derived, not assumed.  The classification
  is a surface model only: no parser or
  semantic analysis yet shows the compiler
  assigns/enforces it on real programs, no
  aliasing, fence events still carry
  location 0 in the concurrent graph, and
  consistency/race-freedom/po totality
  remain hypotheses — with no `sorry`.
- Formal core: spawn/join and fences — a
  concurrent statement layer over the
  single-thread generation core (RC11 fence
  synchronizes-with, Lahav et al. PLDI 2017;
  thread creation/join synchronizes-with,
  C++17 draft [thread.thread.member];
  structured fork-join shape, Blumofe &
  Leiserson, JACM 1999): acquire/release/
  acq-rel fence statements emit one fence
  marker and change no state, structured
  `spawnJoin child s` emits spawn marker,
  child trace and join marker with parent
  registers preserved and the child's memory
  continuing, no generated event is relaxed
  or SC and fence modes stay within
  acquire/release/acq-rel, a child plain
  write is visible to the parent after the
  join, the fence message-passing program
  generates its traces and its translated
  graph admits no consistent stale-data
  candidate, and spawn/join happens-before
  edges compose transitively.  Structured
  fork-join only: no interleaving/scheduling,
  detached threads, `rf`/`mo` generation, SC
  fence, locks or unbounded loops, and
  spawn/join edges are not yet merged into
  the graph happens-before — with no `sorry`.
- Formal core: operational generation and
  control flow — a big-step semantics
  (Plotkin 1981; Kahn 1987) for one thread
  (expressions over registers, plain/acquire
  reads, plain/release writes, sequencing,
  value-dependent if/else, bounded repeat)
  generates surface-access traces, reads
  observing arbitrary candidate values in the
  Batty et al. (POPL 2011) sense; every
  generated access carries the thread id and
  is never a fence, relaxed or SC, sequencing
  and repeat append traces, branches run
  exactly the side the condition selects, a
  generated trace fed to the surface-to-graph
  translation has well-formed program order
  respecting trace order with every access an
  event, the guarded flag program's data read
  exists exactly when the flag read observes
  1, and a plain write then plain read has a
  coherent run observing the written value.
  Single-thread fragment only: interleaving/
  scheduling, `rf`/`mo` generation from an
  interleaving, spawn/join, fences, unbounded
  loops/divergence, parser/sema and
  full-surface lowering are not modelled —
  with no `sorry`.
- Formal core: mixed surface discipline DRF-SC
  settled — candidate acyclicity proved
  underivable for plain/acquire/release/acqRel
  executions (release/acquire store-buffering
  counterexample, consistent and race-free),
  and the guarded plain package proved (plain
  coherence steps are happens-before; under a
  plain-location discipline, plain coherence
  order is happens-before and the plain
  candidate order is acyclic) — with no
  `sorry`.
- Formal core: surface-to-graph translation —
  threads as lists of plain/acquire/release/
  acq-rel accesses translate to an RC11
  execution graph with program order
  irreflexive, transitive, thread-respecting
  and total within a thread, preserving
  thread/location/value/kind/mode and never
  relaxed, SC or a fence; guarded message
  passing has no consistent stale-data
  execution and surface races correspond
  exactly to graph races. Operational
  generation of executions, control flow,
  spawn/join and fences are not modelled —
  with no `sorry`.
- Formal core: compiler-semantics composition
  in the CompCert style (Leroy, CACM 2009) —
  observable behaviours, behaviour refinement
  with no new wrong behaviour, and monadic
  composition of partial semantics-preserving
  passes, instantiated with the five fragment
  backends, a proved constant-folding pass
  and a checked fold/bound/lower pipeline;
  all five backends agree with the source
  value on the arithmetic fragment. Parsing,
  semantic analysis, full-surface lowering,
  the real optimization pipeline and linking
  remain unmodelled — with no `sorry`.

- Formal core: trusted foreign / lying FFI boundary
  — foreign code modelled over a lent buffer with a
  return descriptor; honest foreign code proved to
  preserve and compose safety, lying foreign code
  counterexemplified clause by clause (null, length,
  tag, bound, private alias, undeclared mutation),
  the unconditional and contract-alone safety claims
  proved false, pre-call checks proved to prevent
  the call and post-return validation proved exact
  for the descriptor clauses, with mutation
  rollback, dangling results and wrong contents
  proved unrecoverable by checks — with no `sorry`.

- Formal core: fundamental-type orphan locality
  — receiver type expressions mechanized with
  locality flowing through `ref`/`mut_ref`/`Box`
  and stopping at non-fundamental heads, so
  `Vec<Local>`/`Option<Local>` are not local
  (XP2023, golden fixtures pin both) and two
  packages cannot both definably implement one
  foreign nexus for one receiver — with no
  `sorry`.

- Formal core: variadic `al`, Windows x64 and
  AAPCS64 argument placement — SysV `al` proved
  exactly the number of vector registers used
  (0–8), Windows first four arguments by position
  in RCX/RDX/R8/R9 or XMM0–XMM3 above the
  32-byte shadow space, AAPCS64 x0–x7/v0–v7
  counted independently with HFA aggregates in
  consecutive v registers or wholly on the stack;
  every placement injective with stack offsets
  strictly increasing — with no `sorry`.

- Formal core: emitter exact interval
  construction for linear-scan register
  allocation — parameters touch at 0, every
  definition and use touches at its linearised
  position, live-in/live-out blocks widen to
  their span boundaries; the point set is
  characterized exactly, both endpoints are
  attained, every use lies inside, the interval
  is the least covering interval (endpoints
  exact, not padded), widening only widens,
  variables used at one position overlap so
  greedy admission never gives them one
  register, and disjoint point sets expire
  cleanly — with no `sorry`.

- Formal core: IEEE 754 binary32, NaN payloads
  and correctly rounded arithmetic — the 1/8/23
  format with quiet/signalling NaN split by the
  quiet bit and 22-bit payload, encode/decode
  round-trip, quieting that preserves sign and
  payload (binary64 payload included), arithmetic
  NaN results always quiet by quieting
  propagation, grid rounding proved optimal and
  unique off a tie, correctly rounded aligned
  addition, and normalised significand
  multiplication with renormalisation and carry
  proved nearest, ties-to-even and exact on-grid
  — with no `sorry`.

- Formal core: DRF-SC candidate-order acyclicity
  settled against the existing RC11 axioms — the
  relaxed store-buffering execution proves it does
  not follow from consistency plus race-freedom
  alone, each edge class (`hb`/`mo`/`fr`) is
  acyclic on its own, and both candidate orders
  are proved acyclic for plain-only executions
  (race-free, per-thread program order total, no
  RMW) and all-SC executions, discharging the
  total-order construction's irreflexivity
  hypothesis in those regimes — with no `sorry`.

### Fixed

- Variables named `argv`/`argc`: the generated
  C++ entry point declared its parameters as
  `int argc, char** argv`, so a user local named
  `argv` or `argc` inside `pulse main` (or at top
  level under the implicit main) failed the C++
  compile with "declaration shadows a parameter",
  and a module global with either name was
  silently shadowed inside `main` — reads and
  writes hit the C parameters instead of the
  global. The entry parameters now carry the
  reserved names `_xp_entry_argc`/`_xp_entry_argv`
  (a user identifier spelled that way is renamed
  by the same reserved-name mechanism, so no user
  name can collide), on both the AST transpiler
  and the XIL emitter; process-argument capture
  for `os_argc`/`os_arg`/`os_args` is unchanged.
  Guarded by the new goldens `user variables
  named argv/argc inside pulse main`, `user
  variables named argv/argc at top level
  (implicit main)` and `module globals named
  argv/argc read and written inside pulse main`,
  exact on the transpiler, XIL and LLVM backends.

- Generic closure inference (XP2065): a type
  parameter can now be bound by the closure
  argument itself — its annotated parameter type
  (nested generics included, `run(|bx: Box<int>| ...)`
  for `run<T>(pulse(Box<T>) -> T)`), its annotated
  return type, or its body's return type
  (`map2(v, |x| f"n={x}")` binding `U = str`) —
  instead of failing with a spurious mismatched-types
  error whenever no earlier argument had already
  fixed it. An annotated type whose shape cannot
  unify with the expected type is still XP2065, and
  a later argument disagreeing with the bound type
  is still XP2013. Guarded by the new goldens
  `generic type parameter bound by closure
  annotation/body return` and `annotated parameter
  shape mismatch is XP2065`, exact on the
  transpiler, XIL and LLVM backends.

- Generic method closure inference: the same
  binding now works for a method's own type
  parameters (`pulse map<U>(self, f: pulse(T) -> U)
  -> U` inside `impl<T> Box<T>`), which previously
  failed semantic checking outright and, past it,
  leaked the abstract parameter into every backend.
  The receiver fixes the impl parameters, the
  closure argument (annotation or body return) or a
  later argument binds the method parameters, and
  each distinct instantiation is specialized per
  call site; a conflicting later argument is XP2013
  and an annotated shape mismatch is XP2065, as for
  a generic pulse. Guarded by the new goldens
  `generic method parameter bound by closure
  annotation/body return`, `generic method
  conflicting argument is XP2013` and `generic
  method annotated shape mismatch is XP2065`, exact
  on the transpiler, XIL and LLVM backends.

- Generic associated-function inference: the same
  binding now works with no receiver at all —
  `Runner::apply(|n| n + 1, 41)` for
  `pulse apply<U>(f: pulse(U) -> U, x: U) -> U`
  inside `impl Runner`, and `Box::make(41)` for an
  associated function of `impl<T> Box<T>`, where the
  impl parameters have no receiver to fix them.
  Explicit type arguments (`Runner::id<int>(41)`,
  `Box::wrap<str>(...)`), the expected result, the
  closure argument (annotation or body return) or a
  later argument bind impl and method parameters
  alike, an impl parameter mentioned nowhere needs
  no binding, and each distinct instantiation is
  specialized per call site (`Self::` and
  realm-qualified calls included); a conflicting
  later argument is XP2013, an annotated shape
  mismatch is XP2065 and a bound violation is
  XP2012, as for a generic pulse. Previously every
  such call failed semantic checking with a spurious
  XP2065 against the abstract parameter. Guarded by
  the new goldens `generic associated-function
  parameter bound by closure annotation/body
  return`, `generic associated-function conflicting
  argument is XP2013` and `generic
  associated-function annotated shape mismatch is
  XP2065`, exact on the transpiler, XIL and LLVM
  backends. Honest limits: a generic associated
  function reached through a type parameter's bound
  (`T::f<U>(...)`) and one called from inside a
  generic impl's own concrete specialization stay
  outside, and a realm associated function whose
  signature names a generic specialization inherits
  the existing realm/generic-type ordering limit on
  the transpiler. Not a whole-language claim, the
  limitations section stays.

- `io_is_executable` / `io_canonical_path` on
  DragonFly BSD (and any root-run process):
  executable now requires a regular file with an
  execute bit in addition to `access(X_OK)` —
  root passes `access` on plain files — and
  canonicalisation uses a fixed buffer instead of
  the `realpath(path, NULL)` extension DragonFly
  libc does not support. Guarded by the existing
  `os/io` driver-surface golden, which failed on
  the DragonFly CI VM.

- LLVM backend: temporaries created inside a `probe`
  arm are now destroyed on the arm path. They were
  recorded in the enclosing statement's temp scope
  and destroyed in the probe merge block, where the
  arm's values do not dominate, so probing a `None`
  whose untaken `Some` arm passed a string literal
  freed a garbage pointer — the `algo2` golden
  segfault on Linux/ARM64 CI since the algo stdlib
  completion. Guarded by the new golden
  `probe arm temporaries scoped to the arm`.

### Changed

- Formal core structure: the single 82,680-line
  `tests/formal/lean/XPhageCore.lean` is split into
  seventeen layer modules under
  `tests/formal/lean/XPhageCore/` (Core, Ownership,
  Backend, BackendAbi, Semantics, Frontend, Parser,
  Optimisation, Diagnostics, Algo, Linkage, AlgoPaths,
  AlgoMore, ParserExt, BackendControl, BackendHeap,
  BackendClosureFfi), each importing the previous
  layer, with the root `XPhageCore.lean` re-exporting
  them all. Every declaration name and statement is
  unchanged and no `sorry` is introduced; the check is
  now `lake build` in `tests/formal/lean` (CI and
  `make check-formal`), so editing one layer no longer
  recompiles the whole proof.
- Compiler structure: module boundaries are now
  enforced rather than conventional — no global
  CMake include directories, every module links
  exactly the modules it uses, the shared
  foundation headers (`xphage/ast.hpp`,
  `xphage/ir.hpp`, …) are exposed through an
  `xphage_foundation` hub target, and no relative
  `../` includes remain under `compiler/`.
  `scripts/check_module_boundaries.sh` gates this
  in CI, including a 3,000-line cap per compiler
  file: the six god files (`semantic_analyzer.cpp`
  13,909 lines, the three codegens, `ir_lower.cpp`,
  `interface.cpp`) are split by concern
  (resolve/typecheck/trait/ownership/summaries/
  capsule/loan-liveness, x86_64/AArch64 emission,
  AST/XIL transpilation, LLVM codegen, lowering/
  bounds-check elimination, pipeline/PGO/multi-file)
  with internal state in per-module
  `<module>_detail.hpp` headers, and
  `xphage_middle` is documented as the hub
  (typed IR + session state) in
  `docs/compiler-structure.md`. No behaviour
  change: the golden suite passes identically on
  all three backends.

### Removed

- Benchmarks: the Kotlin (JVM) benchmark twins and runner
  support are removed; the benchmark comparison is now
  C, C++ and Rust only. Previously measured C/C++/Rust
  numbers are unchanged.

## [0.3.3] - 2026-12-18

### Added

- Orphan identity is now the manifest triple,
  not the checkout directory: package origin
  reads repository (or publisher), name and
  version from `xpm.toml`, so two copies of the
  same package version are one owner, the same
  name at two versions is two owners (XP2023
  across the versioned duplicate), and a `use`
  re-export never transfers ownership (XP2023).
  Golden fixtures cover all three shapes; the
  identity rule is mechanized in the formal core
  with no `sorry`.

- Formal core: MEMORY-class ABI — SysV eightbyte
  classification (field-class merging and
  post-merger cleanup), whole-argument stack
  placement, no register/stack splitting, and
  the hidden sret pointer for MEMORY returns,
  with mixed eightbytes such as `{double, long}`
  staying in registers — with no `sorry`.

- Formal core: liveness control-flow fixpoint —
  the backward CFG operator is monotone, its
  least fixpoint satisfies the liveness
  equations, liveness is characterized by a
  path to a use with no intervening definition
  (loop back edges included), and finite
  iteration from empty reaches every witness —
  with no `sorry`.

- Formal core: IEEE 754 binary64 exponent and
  subnormal encoding — reserved-field
  classification, unbiased exponent range,
  scaled decoding, gradual-underflow adjacency
  at 2^-1074, the finite ordering key, and
  underflow rounding on the subnormal grid —
  with no `sorry`.

- Formal core: DRF-SC total order — the one
  sequential order is constructed for a finite
  race-free execution (candidate-predecessor
  rank, event-id tie-break), extending program
  order, reads-from, modification order and
  from-read, with every read seeing the last
  preceding write to its location — with no
  `sorry`. Candidate acyclicity remains a stated
  hypothesis of the construction.

- Orphan rule (XP2023) now crosses the
  dependency-package boundary: package origin is
  the nearest `xpm.toml` ancestor, so an impl in
  one package of another package's nexus for a
  foreign type is rejected, while a dependency
  nexus for a local type stays legal (golden
  fixtures both ways). Manifest-less programs
  keep the previous behaviour. The package-origin
  rule is mechanized in the formal core with no
  `sorry`.

- Formal core: call ABI deepening — SysV
  argument placement as the emitter implements
  it (six integer registers `rdi`–`r9`, eight
  `xmm` registers, independent banks, stack
  overflow in order) and the aggregate
  descriptor layout (forge field offsets as
  prefix sums, distinct fields disjoint, enum
  tag word plus widest payload) — with no
  `sorry`.

- Formal core: liveness and spill heuristic —
  the backward liveness equation (uses live,
  definitions kill, liveness flows backward),
  the linear-scan spill choice ending no earlier
  than every active interval, spilling proved
  unobservable through the write-through cache,
  and greedy cache admission proved to maintain
  allocation soundness — with no `sorry`.

- Formal core: IEEE 754 specials and rounding —
  NaN propagation, invalid operations producing
  NaN, signed-infinity division by zero, NaN
  unordered in comparisons, and round-to-nearest
  ties-to-even mechanized on the scaled grid
  (nearest with error at most half an ulp, exact
  on the grid, ties to the even neighbour) —
  with no `sorry`. Exponent range, subnormals
  and signed zero are not modelled.

- Formal core: store-buffer machine and AArch64
  compilation mapping — the FIFO store buffer is
  mechanized operationally (forwarding, drain
  preserving every load, fence waiting for an
  empty buffer, flag-after-data FIFO visibility)
  and the `ldar`/`stlr` mapping axiomatically
  (message passing stale and release/acquire
  store buffering forbidden, plain store-to-load
  not preserved) — with no `sorry`.

- Formal core: DRF-SC deepening — the candidate
  SC order (happens-before plus modification
  order plus from-reads, closed) is mechanized:
  in a consistent race-free execution every
  conflicting plain pair is comparable in it,
  plain writes are modification-ordered as it
  orders them, and a plain read either precedes
  the conflicting write or does not see a value
  it overwrote — with no `sorry`. Constructing
  the one total order for an arbitrary program
  is still not claimed.

- Formal core: FFI/Echo deepening — Echo join is
  mechanized as synchronization (a child's writes
  happen-before the parent's reads after the join,
  stale reads forbidden by coherence, cancellation
  keeping the ordering, the nursery join a barrier
  for both children) and the foreign-call boundary
  is packaged (frame isolation, no capsule escape
  through the return bound, no mutable-alias
  capability in any zone) — with no `sorry`.
  Foreign code and a lying contract remain trusted.

- Formal core: the Lysogen float/SSE and AArch64
  emitter cores are mechanized — SSE opcode
  selection (`addsd`/`subsd`/`mulsd`/`divsd`) and
  exact-rational arithmetic with `cvtsi2sd`
  exactness (IEEE rounding/NaN stated out), and
  the AArch64 integer selection proved to
  translate instruction-for-instruction to the
  x86_64 subset on every program in the shared
  subset, with register-register encodings —
  with no `sorry`.

- Formal core: the Lysogen call and aggregate
  core is mechanized — call frame isolation (a
  callee respecting its watermark leaves every
  caller slot below it untouched, nested calls
  included) and heap aggregates (field
  read-over-write at fixed offsets, distinct-field
  and distinct-identity independence, clone
  independence) — with no `sorry`. Argument
  registers, descriptor layout and
  retain/release counting are not modelled.

- Formal core: the Lysogen linear-scan regalloc
  core is mechanized — the write-through cache
  invariant (a cached register always equals its
  frame slot), store/load through the cache
  returning exactly the slot value cached or
  spilled, and expired live intervals never
  overlapping the interval that reuses their
  register — with no `sorry`. Liveness, the spill
  heuristic and candidate exclusions are not
  modelled.

- Formal core: the x86-TSO compilation-mapping
  core is mechanized — preserved program order is
  program order minus the store-to-load
  different-location edge (Owens, Sarkar & Sewell),
  message passing's stale outcome is TSO-forbidden
  (the plain-`mov` mapping of release/acquire is
  sound for that shape), SC-fence store buffering
  is TSO-forbidden, and the dropped store-to-load
  edge is stated positively — with no `sorry`.
  The store-buffer machine and the AArch64
  `ldar`/`stlr` mapping are not modelled.

- Formal core: the DRF-SC core is mechanized —
  the data-race definition (conflicting plain
  accesses, different threads, happens-before
  unordered), race-free executions ordering every
  conflicting plain pair by happens-before, and
  coherence giving SC-like visibility for those
  pairs; message passing's data pair is proved
  race-free under release/acquire and racy without
  synchronization — with no `sorry`. The full
  DRF-SC theorem over arbitrary programs is not
  claimed.

- Formal core: the RC11 SC order is now mechanized
  in its full form — `scb`, `pscbase` and `pscF`
  exactly as Lahav et al. (PLDI 2017) define them,
  replacing the simplified fence clause — and
  all-SC store buffering, all-SC IRIW and SC-fence
  store buffering are re-proved forbidden against
  the full relation, with no `sorry`. The surface
  still has no SC accesses or fences, so these
  verdicts describe the model.

- Formal core: structured branch selection is
  mechanized — `if a < b` evaluates exactly one
  branch and the untaken branch's panic does not
  fire, as compare-and-jump behaves — with no
  `sorry`. Label resolution, loops/back-edges and
  flags state are not modelled.

- Formal core: the `Vec` bounds contract is
  mechanized — in-range read/write returns exactly
  the element, out-of-range read/write and `pop`
  on an empty Vec are the panic (never a silent 0
  or a segfault) — with no `sorry`. Capacity,
  growth and element drop are not modelled.

- Formal core: the Lysogen emitter subset now
  covers the unsigned condition codes (`b`/`ae`/
  `be`/`a`, comparing unsigned readings) and
  unsigned div/mod selection (`xor edx, edx;
  div rcx`, modelled fused), with the sign-boundary
  behaviour machine-checked (`-1` above `1`
  unsigned, below it signed) — with no `sorry`.

- Formal core: the Lysogen emitter subset now
  includes sized extension (`extend_rax` for
  8/16/32-bit signed and unsigned): unsigned results
  land in `[0, 2^width)`, signed in
  `[-2^(width-1), 2^(width-1))`, extension is the
  identity in range and wraps exactly at the
  boundary, and the encoding follows the emitter's
  `movzx`/`movsx`/`movsxd` bytes — with no `sorry`.

- Formal core: panic propagation is mechanized as
  abrupt termination — division/modulo by zero and
  `INT64_MIN / -1` panic, a panicking subexpression
  in any position makes the whole evaluation panic
  (nothing after it runs), and the panic-free
  fragment agrees with the source semantics — with
  no `sorry`. Bounds panics, cleanup on the panic
  path and cross-thread panic are not modelled.

- Formal core: a subset of the LLVM backend's IR
  emission is mechanized — `ConstantInt`,
  `CreateLoad`/`CreateStore` over `alloca` slots,
  `CreateAdd`/`CreateSub`/`CreateMul`/`CreateNeg`
  over SSA registers — with preservation (destination
  register holds the source value, registers and
  alloca slots below the watermarks untouched) and
  proved agreement with the Lysogen emitter subset
  on every program in the shared subset, with no
  `sorry`. Control flow, calls, aggregates, floats,
  GEP, poison/undef and the optimization pipeline
  are not modelled.

- Formal core: `psc` now carries RC11's reflexive
  `hb?; (fr ∪ mo); hb?` clause, and all-SC IRIW
  (independent reads of independent writes) is
  machine-checked forbidden — SC accesses cannot
  be observed in opposite orders by two readers —
  with no `sorry`. `psc` is still not RC11's full
  `pscbase`/`pscF` pair and no DRF-SC theorem is
  claimed.

- Formal core: the Lysogen emitter subset now
  includes signed div/mod selection — the panic
  guards (`test rcx, rcx`, `cmp rcx, -1` plus the
  `INT64_MIN` check) and `cqo; idiv rcx`, modelled
  fused: preservation holds for the non-panicking
  inputs with truncating-division semantics, and
  the guard/`cqo`/`idiv` bytes follow the emitter —
  with no `sorry`. The panic paths themselves and
  unsigned division are not modelled.

- Formal core: XP3008 borrow/iteration invalidation
  is mechanized — a borrow remembers its origin
  place, moving an aliasing place invalidates it and
  using it after is rejected, mutating or moving a
  place aliasing an iterated container inside the
  loop is rejected (nested iteration frames
  included), sibling fields stay usable, and
  invalidation is monotone and joins by union at a
  branch merge — with no `sorry`. Runtime-index
  places, provenance through calls and reborrow
  chains are not modelled.

- Formal core: the Lysogen emitter subset now
  includes signed integer compare selection
  (`emit_compare`'s staging path plus
  `cmp rax, rcx; setcc cc, al; movzx rax, al`,
  modelled fused): preservation is proved (`rax`
  holds 1 exactly when the signed condition holds
  between the operand values) and the encoding
  follows the emitter's bytes — with no `sorry`.
  Unsigned/float compares and compare-and-branch
  fusion are not modelled.

- Formal core: the RC11 model now has fences and
  release sequences — synchronizes-with is RC11's
  full form (releasing write or release fence,
  through the release sequence, read by an acquiring
  read or acquire fence) and the SC order includes
  the fence clause. Message passing through fences,
  release-sequence message passing, store buffering
  with SC fences and the atomicity lost-update shape
  are machine-checked, with no `sorry`. The release
  sequence's RMW step omits RC11's program-order
  prefix and the SC order is not RC11's full
  `pscbase`/`pscF` pair; no DRF-SC theorem is
  claimed.

- Formal core: a subset of the real Lysogen x86_64
  emitter is modelled — the integer instruction
  selection (`mov_imm64`/`load_slot` operand loads,
  `emit_arith`'s staging-slot general path and
  immediate-right-operand path, `neg_r`) with its
  accumulator discipline. Preservation is proved
  (`rax` ends holding the source value, frame slots
  below the watermark untouched), agreement with the
  register backend shape is proved, and the byte
  encoding of the modelled instructions follows the
  emitter's REX/opcode/ModRM arithmetic — with no
  `sorry`. Still a subset: mathematical integers (no
  2^64 wrap), and register allocation, control flow,
  calls, aggregates, floats, div/mod, AArch64 and
  the LLVM/C++ emitters are not modelled; not a
  verified compiler.

- The orphan rule is enforced: implementing a
  stdlib nexus (`Display`, `Cmp`, ...) in your own
  code for a type you do not own — a primitive, a
  builtin like `Vec<T>`, or a stdlib type — is now
  rejected by the analyzer as XP2023 with a
  wrap-it-in-your-own-forge hint and an `--explain`
  entry, instead of silently competing with an impl
  the stdlib could add itself. A local nexus or a
  local forge/enum receiver stays definable, and
  stdlib impls are exempt. The formal core
  mechanizes definability by owner (same-owner
  impls are definable in exactly one package) with
  no `sorry`. Dependency-package files have no
  origin in the AST yet and count as local, so that
  boundary is not yet enforced.

- Formal core: the RC11 weak-memory model is
  mechanized in axiomatic form (Lahav et al., PLDI
  2017) — execution graphs with program order,
  reads-from and modification order, derived
  from-reads/eco/synchronizes-with/happens-before/SC
  order, and consistency as coherence, atomicity,
  SC-acyclicity and no-thin-air. The defining litmus
  verdicts are machine-checked: message passing and
  WRC forbid the stale outcome under
  release/acquire, load buffering is forbidden even
  relaxed, store buffering is allowed relaxed (a
  consistent execution is exhibited) and forbidden
  when every access is SC; the four coherence shapes
  and SC-per-location for writes are derived — with
  no `sorry`. The surface still offers only
  acquire/release atomics; fences, release-sequence
  chains, RC11's full SC order and a DRF-SC theorem
  are not modelled or claimed.

- Formal core: backend preservation now covers a
  second backend shape — a three-address register
  machine with watermark allocation (the LLVM/Lysogen
  lowering shape) over literals, variables,
  arithmetic and `let`: the destination register ends
  holding the source value, other registers below the
  watermark are untouched, the environment is
  restored, and the register and stack shapes are
  proved to agree on every program in the subset —
  with no `sorry`. Still a subset: control flow,
  aggregates, calls and the real LLVM/Lysogen/C++
  emitters are not modelled; not a verified compiler.

- Nexus coherence is enforced: a duplicate
  `impl Nexus for Type` is now rejected by the
  analyzer as XP2022 with a merge-or-delete hint,
  instead of leaking a raw backend redefinition
  error. Same-named types in different realms stay
  distinct. The formal core mechanizes the same
  discipline — resolution uniqueness under coherence,
  override-beats-default lookup, conformance failing
  exactly at an uncovered required method, and the
  orphan shape — with no `sorry`. Generic-impl
  overlap is checked (XP2022 above);
  orphan enforcement is XP2023 above.

- Formal core: the weak-memory ordering the surface
  actually has is mechanized — runtime atomic loads
  are acquire and add/swap/CAS/`task_atomic_set` are
  acquire-release, with no relaxed access in the
  language: a release store synchronizes-with an
  acquire load that reads from it, that edge feeds
  happens-before, message passing through an atomic
  flag orders the guarded plain accesses so they do
  not race, no store hides between a synchronizing
  pair, and a relaxed pair is proved never to
  synchronize — with no `sorry`. Still a fragment:
  no full promising/RC11 weak-memory model, no real
  OS threads, and no full DRF-SC theorem is claimed.

- Formal core: a backend preservation subset is
  mechanized — the XIL stack lowering over literals,
  variables, arithmetic and `let` executes to exactly
  the source value with the environment restored, for
  every expression, environment and stack, so
  compiled fragments compose — with no `sorry`.
  Still a fragment: the full instruction set, control
  flow, aggregates and the LLVM/Lysogen backends are
  not modelled; this is not a verified compiler.
- Formal core: thread happens-before is mechanized —
  program order, spawn, join and mutex
  release-to-acquire edges closed transitively,
  acyclicity, spawn/join and critical-section
  ordering so protected accesses do not race, and
  the DRF-SC shape (race-free conflicting pairs are
  ordered consistently with the execution) — with no
  `sorry`. Still a fragment: real OS threads, weak
  memory and relaxed atomics are not modelled, and
  no full DRF-SC theorem is claimed.
- Formal core: generic bounds and monomorphization
  are mechanized over the generic-parameter shapes —
  a bound is a required Send/Sync pair, the
  instantiation check rejects an argument missing
  its bound, substitution preserves a summary
  requirement (the Featherweight Generic Java
  shape), and monomorphizing over parameter-free
  arguments leaves no parameter behind — with no
  `sorry`. Still a fragment: trait method
  resolution, inference and per-instantiation code
  generation are not modelled.
- Formal core: mutually recursive forges are
  mechanized as a Lean mutual inductive block under
  strict positivity — field reads both directions, a
  well-formed pair keeps its capsule depth through
  every read and round trip, progress and
  preservation for reads, and size decreasing along
  field chains — with no `sorry`. Still a fragment:
  layout, drop glue and generic mutual forges are
  not modelled.
- Formal core: or-patterns and guards are mechanized
  over the probe exhaustiveness core — an or-arm
  expands to one row per alternative with coverage
  and exhaustiveness equal to the expanded rows, and
  a guarded arm contributes no coverage: a guarded
  wildcard neither makes a probe exhaustive, nor
  rescues a missing witness, nor makes a later arm
  redundant — with no `sorry`. Still a fragment:
  nested or-patterns, guard expressions and binding
  consistency across alternatives are not modelled.
- Formal core: the Option/Result stdlib combinators
  are mechanized — map/and-then/filter/or-else/
  flatten/unwrap-or for `Option`, map/map-err/
  and-then/or-else/to-option for `Result`, with the
  functor and monad laws, absence/error propagation
  (`None`/`Err` never invent a value) and the
  `option_ok_or`/`result_to_option` round-trip —
  with no `sorry`. Still a fragment: the panicking
  unwraps are the defined-panic surface, not total
  functions in the model.

- Formal core: the remaining collections/stdlib
  surface is mechanized — set union/intersect/diff
  membership laws (disjunction/conjunction/negation,
  diff and intersect partition the first set),
  subset reflexivity and union/intersect bounds,
  vec filter (membership, length, conjunction of
  predicates), fold over concatenation, take/drop
  split, zip length and first projection, reverse
  and contains — with no `sorry`. Still a fragment:
  generic element types beyond `int`, sorting and
  the string/math stdlib are not modelled.

- Formal core: the generational-handle core now
  mechanizes the write side — `world_set` /
  `world_update` through a live handle write exactly
  that slot at the same generation (get-after-set
  and get-after-update read back, other slots
  untouched, free-list invariant preserved), and
  through a stale or foreign handle are the
  identity, so the ABA write into a reused slot's
  new occupant is rejected — with no `sorry`.
  Still a fragment: generic element types and the
  surface `Option`/panic returns are not modelled.

- Formal core: the Lean fragment now mechanizes
  thread semantics — a sequentially consistent cell
  store, thread actions (read/write/atomic
  increment), execution under an explicit schedule
  and the data-race predicate: threads writing
  disjoint cells commute, so every interleaving
  ends in the sequential store; read-only sharing
  and disjoint access never race, a write/read or
  write/write pair on one cell does, and atomic
  increments on one cell commute with both landing
  — with no `sorry`. Still a fragment: real OS
  threads, weak memory, deadlock and panic
  propagation are not modelled, and this is not a
  whole-language proof.

- Formal core: the Lean fragment now mechanizes
  generic parameters — substitution over type shapes
  with identity and composition laws, and the
  summary substitution lemma (summarizing an
  instantiated type is summarizing the generic body
  with each parameter's summary replaced by its
  argument's), so judging the argument at the
  instantiation site is exact and no instantiation
  smuggles a raw pointer or `flux` past the summary;
  plus the generic `map` free theorems and
  parametric identity under its stated
  relation-respect hypothesis (Reynolds 1983,
  Wadler 1989, in the fragment's own form) — with no
  `sorry`. Still a fragment: bounds, inference and
  monomorphization are not modelled, and this is
  not a whole-language proof.

- Formal core: the Lean fragment now mechanizes
  recursive types — `mu` binds a type variable and
  the Send/Sync summary unfolds it once under the
  coinductive visiting-set hypothesis `(true,
  true)` (structural recursion, always terminating),
  the pure cycle summarizes optimistically, and a
  raw pointer or `flux` anywhere in the unfolding
  poisons both bits under every hypothesis
  environment; recursive values are finite
  linked-list trees with map/append/sum laws proved
  by structural induction (RustBelt's step-indexed
  recursive-type treatment, POPL 2018, in the
  fragment's own form) — with no `sorry`. Still a
  fragment: mutually recursive forges and layout
  are not modelled, and this is not a whole-language
  proof.

- Formal core: the Lean fragment now mechanizes
  nested-pattern usefulness — patterns and values
  are two-field trees (scalar, pair, tagged variant
  with a nested payload pattern), matching is
  structural, and specialization on a variant tag
  is proved exact (a variant value is covered
  exactly when its payload is covered by the
  specialized arms), so nested usefulness and
  exhaustiveness reduce to the payload question, a
  duplicated nested arm is redundant at any depth,
  and a nested witness lifts to the whole probe
  (Maranget's specialization recursion, JFP 2007,
  in the fragment's own form) — with no `sorry`.
  Still a fragment: or-patterns, guards and witness
  printing are not modelled, and this is not a
  whole-language proof.

- Formal core: the Lean fragment now mechanizes the
  partial-move / field-place core behind XP3001 —
  moved places are field paths under a root, two
  places alias exactly when one path prefixes the
  other (the compiler's `moved_places` discipline),
  so a sibling field stays usable after a partial
  move while the moved place, its sub-places, its
  ancestors and the whole root are rejected,
  reinitialising a place clears every aliasing entry
  and restores it, and the branch join is union of
  the moved sets (the Rust Reference's place
  discipline, in the fragment's own form) — with no
  `sorry`. Still a fragment: runtime-index places
  and XP3008 borrow invalidation are not modelled,
  and this is not a whole-language proof.

- Formal core: the Lean fragment now mechanizes the
  ownership checker core — use-after-move and
  double-move rejected (XP3001), reinitialisation
  restores a moved binding, branch join live exactly
  when both arms live, a loop move kills at the join
  (XP3004), and the XP3002 aliasing-XOR-mutability
  call conflict — with no `sorry`. Still a fragment:
  partial moves and field places are not modelled,
  and this is not a whole-language proof.

- Region inference for tuple-element closure chains:
  a tuple element's field summaries key by index path
  (`0.score`), so `t.0.score(users)`, an extracted
  element, a direct tuple literal, a tuple stored as
  a Vec element and a parameter-field pulse supplied
  `t.0` all summarise by the agreed closure, and a
  non-storing one may read a capsule aggregate. A
  storing tuple-element closure is XP3009 through
  the same path.

- Formal core: the Lean fragment now mechanizes the
  probe exhaustiveness/usefulness core — a wildcard
  arm or every variant named is exhaustive, a missing
  variant is the witness against exhaustiveness, and
  an arm after a wildcard or a duplicated tag is
  redundant while an uncovered tag is useful
  (Maranget's usefulness question, JFP 2007, in the
  flat constructor case) — with no `sorry`. Still a
  fragment: nested-pattern usefulness is not
  modelled, and this is not a whole-language proof.

- Formal core: the Lean fragment now mechanizes the
  Send/Sync structural summary behind XP3016/XP3019 —
  the two-bit summary recurses over fields, collection
  elements and generic arguments by conjunction, a raw
  pointer or `flux` anywhere inside poisons both bits
  (proved by induction), a closure type is Send but
  never Sync, `ref T` is Send exactly when `T` is Sync,
  `mut_ref T` never Sync, and an alias capture never
  crosses into a child (the Rustonomicon auto-trait
  derivation, in the fragment's own form) — with no
  `sorry`. Still a fragment: recursive types, generic
  parameters and thread semantics are not modelled,
  and this is not a whole-language proof.

- Formal core: the Lean fragment now mechanizes a
  two-arm enum probe (`enumProbe2`) with first-match
  semantics — arms are tried in order, a duplicated
  tag takes the first arm, and the wildcard runs only
  when neither tag matches (Maranget, "Compiling
  Pattern Matching to Good Decision Trees", ML 2008,
  in the fragment's own form) — with soundness
  (progress-or-fuel-exhausted, preservation, region
  bound as the max of all three arms) machine-checked
  and no `sorry`. Still a fragment: generic payload
  types and exhaustiveness checking over named
  variants are not modelled, and this is not a
  whole-language proof.

- Loan solver const-bound while / derived-bound
  branch join: a `while` whose condition
  constant-propagates true on entry (`while N > 0`,
  or a counter declared with a const initializer
  immediately before the loop, `shadow i = 0` +
  `while i < N`) now runs at least once in the loan
  must-analysis exactly like `while true`, and an
  `if` whose condition is provably true (`if N < M`,
  counter-init adjacency included) needs no else arm
  — the same flat-lattice constant propagation
  (Wegman & Zadeck, TOPLAS 1991) applied to the
  condition in this AST-point form — so the definite
  reassignment kills the pre-loop / pre-branch origin
  at the join and mutating the old origin afterwards
  is legal; a provably false condition with a plain
  else arm joins on the else side alone. A counter
  mutated between declaration and loop, a parameter
  bound and a break before the reassignment prove
  nothing and keep the branch-join union; mutating
  the body's new origin stays XP3020.

- Region inference for nested Map `values()`-element
  closure chains: an inner Map stored in an outer Map
  now contributes its element closure-field summary
  under a `*.` path prefix, merged by the same
  intersection (Andersen's element-insensitive
  abstraction applied recursively through the
  container read), so `outer.values().get(0).get(k)`,
  `outer.get(k).get(j)`, an extracted inner Map and
  an extracted Handler all summarise by the agreed
  closure, and a non-storing one may read a capsule
  aggregate. A storing inner element is XP3009
  through the nested chain, disagreeing inner Maps
  drop the nested summary, and a storing handler set
  into the inner Map after it was stored cannot reach
  the value-copy snapshot.

- Mechanized enum str-payload in the Lean fragment:
  a tagged variant carrying one `str` payload (the
  `StrV(str)` shape) now joins the enum core —
  construction copies the string into the variant's
  own allocation at the current capsule depth, so
  the payload lives in the enum's region (the region
  discipline of Tofte & Talpin, "Region-based memory
  management", Information and Computation 1997), a
  fresh str-payload enum inside a capsule cannot be
  the capsule's result, and the probe binds the
  payload as a `str` at the scrutinee's region
  bound, never region 0 like the scalar payloads, so
  the payload cannot escape the enum's region.
  Soundness (progress-or-fuel, preservation, region
  bound) is machine-checked with no `sorry`;
  payloads beyond int/bool/str, generic payload
  types and exhaustiveness checking over named
  variants are not modelled, and the fragment is
  still not a whole-language proof.

- Loan solver const-bound range guaranteed-loop join:
  a `for` whose bounds are `const` int declarations
  (or arithmetic over them, `const M = N + 1`,
  `for i in N..M`) with lo < hi now runs at least once
  in the loan must-analysis exactly like a literal
  non-empty range — constant propagation over a flat
  constant/unknown lattice (Wegman & Zadeck, "Constant
  Propagation with Conditional Branches", TOPLAS 1991)
  in this AST-point form — so its definite
  reassignment kills the pre-loop origin at the join,
  in a branch contribution too, and mutating the old
  origin afterwards is legal. An empty const range, a
  mutable `shadow`/`flux` bound (even shadowing a
  const) and a parameter bound prove nothing and keep
  the branch-join union; mutating the body's new
  origin stays XP3020.

- Region inference for Map `values()`-element
  closure chains: `m.values()` is a snapshot Vec
  holding exactly the values the Map may hold, so it
  inherits the Map's element-insensitive closure-field
  summary (Andersen's points-to abstraction projected
  through the container read) — `shadow vs =
  m.values()` then `vs.get(0).score(users)`, an element
  extracted from `m.values().get(0)`, the extracted
  field and a parameter-field supply all summarise by
  the agreed closure, and a non-storing one may read a
  capsule aggregate. A storing value is XP3009 through
  the snapshot too, pushing a disagreeing handler into
  the snapshot drops the summary by intersection, and
  a storing value set into the Map after the snapshot
  cannot reach into it.

- Mechanized flux batch-write in the Lean fragment:
  a batch of `flux` assignments now lands in full
  before the batch observer re-renders exactly the
  Vision nodes depending on a written cell, so no
  node renders a half-updated store — the glitch of
  Cooper & Krishnamurthi, "Embedding Dynamic Dataflow
  in a Call-by-Value Language" (ESOP 2006), in this
  fragment's own form. Batch composition,
  last-write-wins, unwritten cells untouched,
  disjoint batches commuting and skipping an
  unrelated node soundly are proved, machine-checked
  with no `sorry`; real rendering and the Fusion
  engine are not modelled, and the fragment is still
  not a whole-language proof.

- Loan solver exhaustive-probe join: a probe naming
  every variant of an enum, or both bool arms, now
  guarantees some arm runs exactly like a wildcard arm
  (the constructor-coverage case of Maranget's
  pattern-match exhaustiveness, JFP 2007), so
  `probe c { diverge Color.Red -> { r = b }
  diverge Color.Green -> { r = d } }` kills the
  pre-probe origin at the join and mutating it
  afterwards is legal, while mutating an arm's new
  origin stays XP3020. The same exhaustiveness feeds
  the guaranteed-loop probe join and the returning-arm
  exclusion; a probe missing a variant keeps the full
  branch-join union.

- Region inference for Map-value closure chains: the
  element-insensitive closure-field summary (Andersen's
  points-to abstraction) now seeds from a fresh
  `spawn Map<K, V> {}` as well as a fresh Vec, so when
  every value a Map may hold agrees on a closure field
  (visible handlers `set` by key, merged by
  intersection), `m.get(k).score` keeps that field's
  region summary — called in place, extracted as a
  value (`shadow a = m.get(k)`) or as the field itself,
  or supplied to a parameter-field pulse — and a
  non-storing value closure may read a capsule
  aggregate. A storing value closure is XP3009, values
  that disagree (even a branch `set`) drop the summary,
  Map reads (`has`/`get_or`/`keys`/`values`) keep it,
  and an unprovable mutation of the Map drops it.
  Writing a closure through an element place
  (`hs[0].score = ..`) now drops the element summary
  instead of summarising later reads by the closure
  every element used to agree on.

- Mechanized Map remove in the Lean fragment:
  `Map<str, int>` gains the total core form of
  `m.remove(k)` (the updated map threaded as a value,
  like the Set core; the surface present/absent return
  is not modelled) — remove preserves the map's region
  bound, and lookup after remove (same key gone, other
  keys untouched), remove idempotence and
  absent-key-remove identity are proved, the finite-map
  delete laws of Krebbers' stdpp `fin_maps`
  (`lookup_delete`/`lookup_delete_ne`) in this
  fragment's own association-list form. Soundness
  (progress-or-fuel-exhausted, preservation, region
  safety) and capsule no-escape stay machine-checked
  with no `sorry`; generic key/value types are not
  modelled, and the fragment is still not a
  whole-language proof.

- Loan solver nested guaranteed-loop join: a guaranteed
  loop inside a guaranteed loop or a branch arm now
  contributes its definite reassignment to the enclosing
  join (its exits target it, not the outer loop), so
  `for i in 0..2 { for j in 0..2 { r = b } }` kills the
  pre-loop origin at the join and mutating it afterwards
  is legal, while mutating the new origin stays XP3020.
  A break inside the inner loop before the reassignment,
  or an inner loop that may run zero times, keeps the
  full branch-join union.

- Region inference for Vec-element closure chains:
  when every element a fresh `Vec` may hold agrees on
  a closure field (visible handlers pushed or stored
  by index, merged by intersection), `hs.get(0).score`
  keeps that field's region summary — called in place,
  extracted as an element (`shadow a = hs.get(0)`) or
  as the field itself, or supplied to a parameter-field
  pulse — and a non-storing element closure may read a
  capsule aggregate. A storing element closure is
  XP3009, elements that disagree on the field (even a
  branch push) drop the summary, and an unprovable
  mutation of the Vec (unknown or mutating callee)
  drops it too.

- Mechanized multi-payload enum core in the Lean
  fragment: a variant now carries two payloads, an int
  and a bool (the finite-sum / variant form of Harper's
  PFPL ch. 11 and Pierce's TAPL ch. 11, in the
  fragment's own form) — construction allocates at the
  current capsule depth like a forge spawn, `enumTag`
  reads the tag as a scalar, and `enumProbe` binds both
  payloads on a tag match with the join bound the max
  of the arms. Soundness (progress-or-fuel-exhausted,
  preservation, region safety) and capsule no-escape
  are machine-checked with no `sorry`; payloads beyond
  an int and a bool, generic payload types and
  exhaustiveness checking over named variants are not
  modelled, and the fragment is still not a
  whole-language proof.

- Loan solver capsule-block nested join: a `capsule`
  block is straight-line for loan purposes like
  `unsafe`, so a definite reassignment inside a capsule
  in a branch arm, guaranteed loop or probe arm, a
  probe inside a capsule, or a plain reassignment in a
  capsule statement kills the pre-block origin at the
  block exit (mutating it afterwards is legal, mutating
  the new origin stays XP3020, a break inside the
  capsule before the reassignment keeps the union).
  Storing an outside-capsule aggregate into outside
  storage inside a capsule is no longer XP3009 — only
  a value allocated inside the capsule stored outward
  escapes.
- Region inference for closure-field reassignment: a
  straight-line store of a visible closure into a
  closure-typed field (directly, nested, from a
  let-bound closure, into `self`'s field), a whole
  binding replacement, or a closure binding
  reassignment installs the new value's region summary,
  so a non-storing reassigned field closure may read a
  capsule aggregate; a storing closure installed the
  same way stays XP3009, and a reassignment inside a
  branch/probe arm/loop/lambda/short-circuit installs
  nothing (the other path may hold a different closure
  at the join).
- Mechanized enum core in the Lean fragment: a tagged
  variant value with an int payload (the finite-sum /
  variant form of Harper's PFPL ch. 11 and Pierce's
  TAPL ch. 11, in the fragment's own form) —
  construction allocates at the current capsule depth
  like a forge spawn, `enumTag` reads the tag as a
  scalar, and `enumProbe` is the one-arm-plus-wildcard
  case analysis binding the payload on a tag match,
  with the join bound the max of the arms. Soundness
  (progress-or-fuel-exhausted, preservation, region
  safety) and capsule no-escape are machine-checked
  with no `sorry`; multi-payload variants, generic
  payload types and exhaustiveness checking over named
  variants are not modelled, and the fragment is still
  not a whole-language proof.
- Loan solver nested-join contribution: a probe with
  a wildcard arm inside a guaranteed loop, and an
  `unsafe` block inside a branch or a guaranteed loop,
  now contribute their definite reassignment to the
  enclosing join, so
  `for i in 0..2 { probe c { diverge true -> { r = b }
  diverge _ -> { r = e } } }` kills the pre-loop origin
  at the join and mutating it afterwards is legal,
  while mutating an arm's new origin stays XP3020. A
  break in a probe arm before the reassignment, a
  probe without a wildcard, or a pattern binding
  shadowing the loan keeps the full branch-join union.

- Region inference for deep closure field chains:
  field-path summaries are no longer depth-bounded, so
  a closure field four segments deep
  (`w.outer.inner.handler.score`) keeps its summary —
  called in place, extracted at any depth
  (`shadow a = o.inner`, `shadow b =
  pickw(w).outer.inner`), bound from a deep
  parameter-field return, supplied deep to a returned
  receiver or a parameter-field pulse
  (`pick(w.outer.inner.handler).score(...)`,
  `via(w.outer.inner.handler)(...)`), or chained
  through a returned receiver — and a non-storing deep
  field closure may read a capsule aggregate. A
  storing deep field closure is still XP3009, and
  reassigning any prefix of the path kills the
  summary.

- Formal: the Lean fragment now mechanizes the
  tri-modular assembly and flux cores. Assembly
  (XP2021) accepts only when every body matches a
  declared signature and sibling layers merge with no
  name collision, with checker soundness and
  completeness machine-checked. `flux` is a cell store
  — read-over-write same/other cell, last assignment
  wins, distinct-cell assignments commute — whose
  dependency observer re-renders exactly the bound
  Vision nodes depending on the written cell; a
  dependency-respecting node outside the write is
  proved unchanged, so skipping its re-render cannot
  show stale output, and an Echo/task child touching
  flux is the XP3015 checker core (snapshot, channel
  and atomic touches cross, flux never). No `sorry`.
  Still a fragment, not whole-language proof; real
  rendering, the Fusion engine, emit/absorb order and
  thread scheduling are not modelled.

- Loan solver guaranteed-loop branch contribution: a
  loop guaranteed to run at least once inside a branch
  or probe arm (`for` over a literal non-empty range,
  or `while true` with no break/continue before the
  reassignment) now contributes its definite
  reassignment to that branch, so
  `if c { for i in 0..2 { r = b } } else { r = e }`
  kills the pre-branch origin at the join and mutating
  it afterwards is legal, while mutating the loop
  body's new origin stays XP3020. A break before the
  reassignment, or a loop that may run zero times,
  keeps the full branch-join union.

- Region inference for returned receivers: a method
  whose every return path yields exactly `self` and a
  pulse whose every return path yields exactly one
  parameter (directly, through a let-bound copy, or
  forwarded from another returned-receiver call) now
  record a returned-receiver summary, so the supplied
  value's closure fields keep their summaries across
  the call — `shadow a = h.me()` then `a.score(...)`,
  `pick(h).score(...)` chained directly, a nested
  supplied field, or forwarding through another
  pulse's parameter all resolve against the supplied
  field closure, and a non-storing one may read a
  capsule aggregate. Mixed return paths, a mutated
  receiver/parameter, a field store before the return
  or an unknown call stay conservative (XP3009).

- Formal: the Lean fragment now mechanizes the
  trust-zone and FFI boundary cores. Trust zones
  (XP3010–XP3014) are a per-zone capability list —
  Logic/UI hold no FFI, unsafe/raw-pointer or ambient
  capability, Engine/Beginner hold them, and no zone
  exports a mutable alias — with checker soundness
  (an accepted program uses no capability outside its
  zone) and completeness (one forbidden use fails the
  check) machine-checked. The FFI core (XP3017/XP3018)
  proves a declared contract contradicted by a
  provable call-site fact (literal null, negative
  length, child-task call against a main-thread term,
  stored callback against a scoped term) is a
  violation, a conforming site is never flagged, a
  missing contract is its own warning class, and the
  `ffi_callback_*` guard runs the work only while
  alive — after revoke a late call returns -1 without
  touching it, revoke is idempotent and no transition
  resurrects a revoked or freed guard. No `sorry`.
  Still a fragment, not whole-language proof; the
  foreign implementation and a lying contract remain
  trusted, exactly as on the surface.

- Loan solver returning-branch join exclusion: a branch
  or probe arm that definitely returns never reaches the
  join, so it is excluded from the all-branch/probe-arm
  join kill — `if c { return } else { r = b }` (nested
  forms included) kills the pre-branch origin when every
  remaining branch reassigns the loan, and mutating the
  old origin after the join is legal while mutating a
  reaching branch's new origin stays XP3020. A
  break/continue that can reach the join with the old
  origin still blocks the kill.

- Region inference for closure field-of-field returns:
  the parameter-field and self-field summaries now carry
  a field path of up to two segments, so `return
  o.inner.score` and `return self.inner.score` (through a
  let-bound copy or forwarded) are polymorphic in the
  supplied nested closure — a non-storing one may read a
  capsule aggregate, supplied from a binding or a nested
  spawn literal, extracted directly or called in place,
  while a storing, unresolvable or reassigned-away
  (`o.inner = ...`) nested field stays XP3009. Deeper
  chains stay conservative.

- Formal: the Lean fragment now mechanizes the bounded
  int channel core (`task_channel`/`task_send`/
  `task_recv_or`/`task_close` as a FIFO queue with a
  capacity bound and a closed flag): send appends only
  while open and below capacity, close keeps the queue
  so receivers drain it in order and then see the
  default. Capacity-bound preservation, closed/full
  send identity in the total form, FIFO head/drain
  order, send-then-receive, soundness and capsule
  no-escape are machine-checked with no `sorry`. Still
  a fragment, not whole-language proof; blocking, the
  send-after-close panic and real threads are not
  modelled.

- Loan solver probe-arm join kill: a `probe` with a
  wildcard arm always runs some arm, so when every arm
  definitely reassigns a `mut_ref` loan the pre-probe
  origin is killed at the join and the fresh join loan
  is judged against the arms' new origins only
  (mutating the old origin after the join is legal,
  mutating an arm's new origin stays XP3020). A probe
  without a wildcard keeps the full branch-join union.

- Region inference for closure self-field returns: a
  method whose every return path yields the same closure
  field of `self` (`return self.score`, through a
  let-bound copy or forwarded from another method on
  `self`) records a self-field summary polymorphic in
  the receiver's closure, so a non-storing receiver
  field closure may read a capsule aggregate while a
  storing or unresolvable one stays XP3009. Forwarding
  through a parameter receiver (`return h.extract()`)
  becomes a parameter-field summary.

- Formal: the Lean fragment now mechanizes the
  generational-handle core (`World<int>` slot table,
  `Handle<int>` = index + generation + world tag):
  add reuses the most recently freed slot, remove bumps
  the slot generation, and lookup checks tag, bounds,
  generation and occupancy. Add-then-get, stale-after-
  remove, ABA safety after slot reuse, foreign/null
  handle rejection, free-list invariant preservation,
  soundness and capsule no-escape are machine-checked
  with no `sorry`. Still a fragment, not whole-language
  proof; generic element types and `world_set`/`update`
  are not modelled.


- Loan solver while-true / break-after-reassign loop-join
  kill: `while true` joins the guaranteed-loop kill (the
  body runs at least once), and in any guaranteed loop a
  `break`/`continue` that can only execute after the loan
  is definitely reassigned no longer blocks the kill —
  that path reaches the join with the loan overwritten, so
  mutating the pre-loop origin after the loop is legal. A
  break before the reassignment, or a loop that may run
  zero times, keeps the full branch-join union (XP3020).

- Region inference for closure parameter-field returns: a
  pulse whose every return path yields the same closure
  field of the same parameter (`return h.score` with `h` a
  parameter, through a let-bound copy or forwarded from
  another pulse) records a parameter-field summary
  polymorphic in the caller's closure, so a non-storing
  field closure supplied by the caller may read a capsule
  aggregate in its own region. A storing or unresolvable
  field closure stays XP3009.

- Mechanized Echo cancellation core: the Lean fragment now
  covers `echoCancelJoin` — two `int -> int` children both
  observe the cancelled token before a deterministic
  spawn-order join, mirroring `echo_scope_cancel_join` —
  with soundness, token-delivery and capsule no-escape
  (XP3009) proved, no `sorry`. Real threads, polling and
  panic propagation remain outside the fragment.

- Loan solver loop-join kill: when a `for` loop over a
  literal non-empty range is guaranteed to run at least
  once, its body definitely reassigns a `mut_ref` loan on
  every path, and no `break`/`continue` can leave the
  loop before the reassignment, the pre-loop origin is
  killed at the join and a fresh loan is issued there
  judged against the body's new origins only, so mutating
  the old origin after the loop is legal. Mutating the
  body's new origin while the loan is live stays XP3020,
  and a loop that may run zero times keeps the full
  branch-join union.

- Region inference for closure field returns: a pulse
  whose every return path yields the same closure field
  (`return h.score`, the field initialised from a visible
  lambda in a `spawn`) records a closure return summary,
  so a non-storing field closure may read a capsule
  aggregate in its own region. Extracting a closure field
  into a binding and initialising a field from a maker
  call or another closure field keep the summary; a
  storing field closure is XP3009, and a binding or field
  reassigned on any branch or in a loop loses its summary
  at the join.

- Mechanized fragment: `Set<int>` collection core in the
  Lean formal core. A set literal normalises to a
  duplicate-free list; `setAdd`/`setHas`/`setRemove` and
  `len` are the total core forms of `s.add(x)`/`s.has(x)`/
  `s.remove(x)`/`s.len()`, add/remove preserve the set's
  region bound like `push`, and membership after add and
  remove, add idempotence and normalisation
  (duplicate-free, membership-preserving) are proved
  with no `sorry`. Generic element types and the surface
  add/remove return values are not modelled, and it is
  still a fragment proof, not whole-language.

- Loan solver all-branch reassign kill: when every branch
  of an if/else (elif chains included) reassigns a
  `mut_ref` loan, the pre-branch origin is killed at the
  join and a fresh loan is issued there judged against
  the branches' new origins only, so mutating the old
  origin after the join is legal (previously XP3020).
  Mutating any branch's new origin while the loan is
  live stays XP3020, and a loan reassigned on only some
  paths keeps the full branch-join union.

- Region inference for returned closures: a pulse whose
  every return path yields the same visible lambda
  literal (directly, through a let-bound binding, or
  forwarded from another maker) records a closure return
  summary (`[returns closure]` in
  `--allocation-report`), so a non-storing returned
  closure may read a capsule aggregate in its own region
  — bound from the call, called directly, or supplied to
  a forwarding pulse. A storing returned closure is
  XP3009; differing or unresolvable return paths stay
  unknown and conservative.

- Mechanized fragment: Vec get-or/set core in the Lean
  formal core. `vecGetOr`/`vecSet` are the total core
  forms of `v.get(i)`/`v.set(i, n)` (out-of-bounds
  yields the default / is the identity; the surface
  panic is not modelled), set keeps the Vec's region
  bound like `push`, and read-over-write (same index,
  other index), length preservation and the
  out-of-bounds case are proved with no `sorry`.
  Fragment only — not a whole-language proof.

- Loan solver branch-join union of origins: a loan
  reassignment inside a branch or loop now flows the new
  origin into the loan's origin as a subset edge, so at
  the join the loan is judged against the union of the
  origins it may borrow on any path. Mutating the new
  origin after the join while the loan is live is XP3020
  (previously only the old origin was judged); the
  pre-branch origin stays in the union even when every
  branch reassigns. Subset edges are otherwise still
  body-wide, not per-point MIR Polonius.

- Region inference for closures forwarded through a
  parameter: a pulse that passes an aggregate parameter
  to its closure parameter records a conditional store
  (`stores r1 via closure r0` in `--allocation-report`)
  instead of an unconditional unknown store. At the call
  site the supplied closure decides — a non-storing
  literal, let-bound lambda or closure field may read a
  capsule aggregate in its own region, forwarding through
  another pulse's closure parameter stays conditional,
  and a storing or unresolvable closure is XP3009.

- Mechanized fragment: Echo nursery core in the Lean
  formal core. `echoScope` spawns two `unit -> int`
  child closures with snapshot capture only (no borrowed
  capture crosses into a child) and joins them in spawn
  order, producing the results as a `Vec<int>` at the
  scope depth; a scope inside a capsule cannot be the
  capsule's result, and soundness (progress-or-fuel-
  exhausted, preservation, region bound) covers spawn
  and join with no `sorry`. Deterministic join-order
  semantics only — real threads, cooperative
  cancellation and panic propagation are not modelled,
  and it is still a fragment proof, not whole-language.

- Loan solver per-point subset step: a straight-line
  reassignment of a `mut_ref` loan issues a fresh loan
  identity at that point, with subset edges from the new
  origin only, so mutating the old origin afterwards is
  legal and mutating the new origin while the fresh loan
  is live is XP3020. A reassignment inside a branch or
  loop does not split — at the join the loan may still
  borrow the old origin and stays judged against it.
  Subset edges are otherwise still body-wide, not
  per-point MIR Polonius.

- Region inference for closure fields: a closure-typed
  field initialised from a lambda literal in a `spawn`
  gets an inferred region summary like a let-bound
  closure, so a non-storing field closure may read a
  capsule aggregate in its own region and a storing one
  is XP3009; copying the whole binding copies the field
  summary, reassigning the field or the binding drops
  it. A closure forwarded through a parameter remains an
  unknown boundary.

- Mechanized fragment: first-class closures in the Lean
  formal core. A closure value captures its environment
  and call stack by snapshot, can be let-bound, returned
  and passed as an argument (higher-order application),
  and applies at its defining capsule depth under its
  signature's region bounds; a closure created inside a
  capsule cannot be the capsule's result. Soundness
  (progress-or-fuel-exhausted, preservation, region
  bound) covers closure creation/application via a
  logical relation, with the step-indexed form proved at
  every index and no `sorry`. Still a fragment proof,
  not whole-language.

- `.xui` keyed identity and split panels lower natively: the
  `.key("...")` modifier emits `weave_key`, and
  `Split(ratio:, min_first:, min_second:, horizontal:)` with
  exactly two panes emits `fusion_split` (XP2100 otherwise).

- Lysogen backend parity: event `emit`/`absorb` now lower
  natively (synchronous xprt event-bus dispatch, registration
  order) on x86_64 and AArch64, closing the last named
  backend rejections — the golden suite no longer needs a
  Lysogen diagnostic allowlist.
- Structural Send summary for Echo/task spawns: a snapshot
  capture whose type contains a raw pointer or ref/mut_ref
  anywhere inside (forge/enum fields, collection elements)
  is XP3016, inferred with no annotation.
- Send/Sync proof completed to a two-bit structural summary:
  Sync is judged where sharing really happens (XP3019 — a
  closure environment mutating captures shared between tasks,
  `task_map_int`/concurrent-HTTP work closures mutating a
  capture, closure-typed fields), method calls from a child
  are followed for mutable-global touches (XP3015), inferred/
  returned/`self`/nested/reassigned and generic-instantiated
  captures are judged by their real types (XP3016), and an FFI
  `thread(main|unsafe)` contract called from a child task is
  XP3017 (`thread(unsafe)` now parses). A closure forwarded
  through a parameter and foreign code behind a contract
  remain trusted boundaries.
- Region polymorphism, inferred with no new syntax: every
  pulse/method gets a region signature (each aggregate
  parameter quantified over its own region, `self` over
  `rself`; aggregate result region caller/parameter/self/
  global/unknown, allocation and storing effects inferred
  from the body by summary fixpoint). `--allocation-report`
  prints the signatures, names each binding's capsule region
  and depth, and names unknown summaries as trusted
  boundaries. Automatic capsule placement now accepts loops
  calling region-safe helper pulses/methods (known summary,
  stores nothing beyond a loop-local target, no global
  storage, no unknown boundary), so the helper-call loop
  shape gets the iteration arena. A capsule-allocated
  aggregate passed to a callee with no inferred region
  summary (closure value, unknown method) or to a method
  that stores `self` is XP3009 instead of a silent trusted
  boundary; values from an outer region and region-relative
  stores into a same-or-deeper target remain legal.
- Region inference for closures: a let-bound lambda literal
  that is never reassigned (or a directly called literal, or
  an alias copy of such a binding) now gets an inferred
  region summary from its visible body, like a pulse — a
  non-storing closure may read a capsule aggregate in its own
  region, while a closure that stores its parameter beyond
  the call (captured container, storing/unknown callee,
  nested-closure capture) is XP3009 in a capsule.
  Reassignment invalidates the summary, and a closure
  forwarded through a parameter remains an unknown region
  boundary. Pulse summaries calling a summarised lambda no
  longer cross an unknown boundary.
- Polonius-style loan liveness (XP3020): a local
  `ref`/`mut_ref` binding is a loan over its origin place
  set (conditional origins from summary return sources
  included), live until its last use on each path — backward
  liveness with branch joins and loop fixpoints, so a borrow
  used on only one branch does not block mutation on the
  other. Mutating or reassigning the origin while the loan
  is live afterwards is XP3020, as is mutating through a
  local `mut_ref` loan, whose snapshot write would otherwise
  be silently lost. No new syntax; this is location-sensitive
  loan liveness, not a full origin/subset solver or a
  mechanized proof.
- Mechanized proof subset (Lean 4): `tests/formal/lean/
  XPhageCore.lean` machine-checks, with no `sorry`, progress,
  preservation and region safety for a formal-core fragment
  (scalars, `Vec<int>` tagged with allocating capsule depth,
  let/sequence/if, push/len, capsule), capsule no-escape
  (XP3009), and the loan-liveness core behind XP3020
  (live-after specification, invalidation soundness and
  completeness on a path, branch join as union). The typing
  judgment carries a region bound, the mechanized form of
  the inferred region signatures. `make check-formal` runs
  it when Lean is present (loud skip otherwise) and CI
  checks it in a `formal-lean` job. This is a mechanized
  proof of the fragment only — not of the whole language or
  compiler, and not a Rust-level proven-safety claim.
- Mechanized fragment widened (Lean 4): `str` (literal,
  concat with region bound the max of both sides, len) and a
  two-field rec forge (construct, field reads) join the
  fragment, region-tagged like `Vec<int>`, with capsule
  no-escape and fresh-aggregate rejection proved for both.
  Still a fragment proof only.
- Mechanized fragment widened further (Lean 4): `probe` on
  int (first-match literal arms plus wildcard; branch-join
  region bound is the max of the arms) and `while` with fuel.
  Soundness is now progress-or-fuel-exhausted — a disjunction
  with a `FuelOut` predicate naming the taken path — with
  unconditional progress recovered for the while-free
  fragment and a proof that a true-condition while exhausts
  any fuel. No termination claim; still a fragment proof.
- Loan solver step 1 (XP3020): loans now carry origin ids
  and reborrows / conditional origins add subset edges
  between origins, closed by fixpoint (Polonius R1–R3 in
  AST-point form) instead of copying place strings;
  conditional origins compose through two calls. Names
  resolve to binding identities, so a shadowed loan in an
  inner scope is a distinct loan — mutating its origin
  while it is live is now XP3020, and a shadowed origin
  place no longer aliases the outer place. Subset edges
  are body-wide, not per-point MIR Polonius.
- Loan solver step 2 (XP3021): placeholder origins for
  `ref`/`mut_ref` parameters, `self` and borrow returns.
  A local loan flowing into a placeholder — returned,
  assigned/stored into a parameter place, stored through a
  placeholder receiver, or handed to a callee whose summary
  stores/escapes that parameter — is an illegal subset,
  XP3021 (suppressed where XP3005 already reports the same
  return). Placeholder-to-placeholder flow and escaping a
  plain copy stay legal; `--explain XP3021` documents it.
- Region deepening: mutually recursive pulses generalise
  their region signatures by bottom-seeded fixpoint (a
  not-yet-computed recursive callee no longer pollutes the
  cycle with `unknown`), bare aliases track the growing
  signature every iteration, and a signature still growing
  at the iteration bound is widened to unknown instead of
  trusted. `--allocation-report` now names a
  per-allocation-site region variable (`site=a0`, `a1`, …)
  for every aggregate binding. Measured on the helper-loop
  and mutually-recursive-builder benchmarks: runtime
  unchanged within noise (signature precision, not
  codegen); see benchmarks/RESULTS.md.
- Mechanized fragment widened to calls (Lean 4, no
  `sorry`): first-order pulse calls join the fragment —
  a one-argument pulse defined and called in place
  (`own`/`ref`/`mut_ref` argument mode), lexical capture
  of the defining environment by snapshot, and recursive
  calls bounded by evaluation fuel. Soundness
  (progress-or-fuel-exhausted, preservation, region
  bound) is proved by strong induction on fuel with a
  step-indexed well-formed call stack; a borrowed call
  may not return a region deeper than the call site, and
  neither a fresh aggregate nor a captured capsule
  binding escapes a capsule through a call. Closures are
  not first-class values in the fragment yet, and this is
  still a fragment proof, not whole-language.
- Mechanized fragment widened to a collection core (Lean 4,
  no `sorry`): `Map<str, int>` joins the fragment — literal,
  set, get-or, has and len, region-tagged like `Vec<int>`.
  Set preserves the map's region bound, lookup after set is
  proved for the same key and for other keys, and a fresh
  map inside a capsule is rejected as a capsule result
  (XP3009). Closures are still not first-class values in
  the fragment, and this is still a fragment proof, not
  whole-language.
- Loan solver per-point step (XP3020): program points
  inside one statement are ordered. A mutation is checked
  against the loans used after its own point — later
  siblings in evaluation order plus the loans live after
  the statement — so `beam bump(v) + r.len()` is XP3020
  even when the loan is dead after the statement, while
  `beam r.len() + bump(v)` stays legal. Branch arms are
  not sequenced against each other. Still AST-point
  liveness, not a full per-point MIR Polonius solver.
- Loan solver lambda-body step (XP3020): a lambda body is
  its own loan-liveness region. A loan declared inside the
  body is invalidated by a mutation point inside the same
  body while it is still live afterwards, and mutating
  through a `mut_ref` loan declared inside the body is the
  same lost write as in a pulse body — both used to print
  stale snapshot values silently. Captures snapshot by
  value, so mutating a captured origin inside the body does
  not invalidate an outer loan, and a nested lambda capture
  counts as a use at the capture point. Still AST-point
  liveness, not a full MIR Polonius solver.

### Fixed

- Fixed: overlapping generic impls leaked a raw
  backend redefinition error — `impl<T> N for Box<T>`
  beside `impl N for Box<int>`, alpha-renamed
  generics (`Box<T>`/`Box<U>`), and blanket impls
  are now rejected by the analyzer as XP2022
  (duplicate or overlapping impl) with the earlier
  impl named. Non-overlapping generic and concrete
  impls still coexist. The formal core mechanizes
  receiver-pattern overlap and resolution uniqueness
  under pattern coherence, with no `sorry`. Bounds
  on type parameters are not consulted; overlap is
  rejected conservatively.

- Nested tuple access (`t.0.0`, `u.1.0 = 80`) and
  method calls on a `Vec` reached through a tuple or
  `Vec` element (`pair.0.len()`, `pair.0[0].len()`,
  `xs[0].len()`) now work identically on the
  transpiler, XIL, LLVM and Lysogen backends. The
  lexer merged `0.0` into one float token so nested
  indices never reached the parser; the transpiler
  never registered a tuple literal's type string, so
  `pair.0.len()` was emitted raw on the vector; and
  the XIL emitter's field-address instruction had no
  tuple-index form (`&pair.0`, an untyped register).
- XIL backend: a tuple literal's element access
  (`(h, 7).0.score(users)`) now resolves the element
  type — the tuple register carries its XPhage tuple
  type string so the positional GEP can read the
  element type out of it, instead of declaring the
  element register `auto rN{};` (invalid C++). This
  was the Linux CI failure in the XIL golden leg
  (616/617, region tuple-element closure chain);
  the transpiler leg was unaffected.
- Bare `self` inside a method is the receiver value on every
  backend: `return self`, `shadow c = self` and passing `self`
  as an argument once handed the XIL backend the receiver
  pointer where the forge value belongs (generated C++ did not
  compile — this also broke the returned-receiver region test
  on XIL), a `mut_ref` argument naming `self` must bind the
  receiver itself rather than a snapshot, and `self = value`
  now writes through to the caller's object on XIL and Lysogen
  instead of failing to compile / silently leaving the caller
  unchanged. Nested field places on XIL (`w.inner.n = 42`,
  `w.inner.items.push(x)`, `self.inner.items.push(x)`) likewise
  reach the real nested field instead of a scratch copy.
- Lysogen capsule exit no longer releases a closure env
  it does not own: calling an outside-capsule closure
  field inside a capsule recorded the field's env slot
  for release at capsule exit, double-freeing it (abort
  when the handler was used afterwards). Only closures
  produced inside the capsule are released there.
- Lysogen capsule arena no longer dangles outside
  storage: growing or cloning a heap object inside a
  capsule (outer Vec push, str append, Map/Set growth,
  aggregate store into outer storage) allocated in the
  capsule arena and aborted after bulk release.
  Allocation now follows the owner's region, and copies
  whose target lives outside the capsule (container
  element, field, outer slot/global) allocate on the
  heap.
- Top-level untyped literal declarations (`shadow name =
  "XPhage"`) carry their literal's type in the IR instead of
  `auto` with an unquoted initializer, which Lysogen rejected
  as a non-constant global initializer.
- Lysogen closure self-capture: `load %self` is an aggregate
  snapshot (the block pointer word), not a dereference of
  field 0, so `make_getter`/`make_bumper` shapes compile and
  snapshot correctly on the native backend.

### Known gaps

- The Lean 4 formal core is a widened mechanized fragment,
  not a whole-language proof: DRF-SC candidate acyclicity is
  a stated hypothesis, IEEE correctly-rounded arithmetic for
  every operation and binary32 are not modelled, the
  emitter exact interval construction, variadic and
  Windows/AAPCS64 ABI, and fundamental-type orphan locality
  remain outside. No Rust-level proven-safety claim is made.
- Foreign FFI contracts are trusted at the boundary; a
  lying contract is outside the proof.

## [0.3.2] - 2026-12-16

Lysogen deepening: the seven phases shipped through v0.3.0 are
real but bounded; this cycle closes the measured gaps the
audit found, without claiming a mechanized proof or Rust-level
proven safety. Design references (ideas implemented in
XPhage's own style, no code copied): Tofte & Talpin, region
inference (POPL 1997) and Tofte & Birkedal (TOPLAS 1998);
Andersen, program analysis points-to (1994); Gay & Aiken,
memory management with explicit regions (PLDI 1998);
Kotzmann et al. escape analysis (VEE 2005); Gupta, flow
analysis for bounds-check elimination (1993); Wuerthinger et
al. (PPPJ 2007) and Joyner (CC 2011) on check elimination;
Poletto & Sarkar, linear scan register allocation (TOPLAS
1999); LLVM PGO and the rustc PGO book for counter design;
RustBelt (POPL 2018) as the mechanized standard not claimed.

### Added

- Automatic capsule placement (bounded region inference): a
  loop whose aggregate bindings provably never escape the
  iteration is wrapped in an implicit capsule on every
  backend, with a profitability bound that keeps a single
  large scalar `Vec` on the heap (arena growth copies
  measured slower there). `--allocation-report` lists
  placements, `-v` prints them, `--no-auto-capsule` opts
  out. Measured (`benchmarks/RESULTS.md`, median of 5):
  capsule_loop shape without an explicit capsule now matches
  the explicit-capsule time — Lysogen 32 ms heap baseline to
  18 ms auto-capsule, LLVM 19 ms to 7 ms; transpiler/XIL
  unchanged within noise.
- Linear-scan register allocation in Lysogen native
  (x86_64 rbx/r12-r15, AArch64 x19-x26): int-like values are
  cached write-through in callee-saved registers over
  liveness intervals, the frame slot stays coherent, and
  single-use temporaries are excluded (caching them measured
  slower). `XPHAGE_NO_REGALLOC=1` disables it for A/B
  measurement; an int-heavy loop measured 678 ms without vs
  607 ms with allocation on the benchmark machine.
- Formal core widened: `str`, a forge record with scalar
  fields, and the XP3005 return-origin rule join the core
  calculus, guarded by 186 negative-fuzz and 200
  mutation-fuzz programs in `make check-formal` (still a
  subset with a proof sketch, not a mechanized proof).
- Golden suite now runs on the Lysogen backend as parity
  evidence: 483 checks (477 output-parity plus 6
  named-diagnostic allowlist entries for constructs Lysogen
  rejects explicitly), alongside 483 transpiler / 483 XIL /
  484 LLVM and the 58-check native harness.
- Benchmark suite extended with the Lysogen-deepening
  programs (capsule_loop explicit/auto/opt-out, world_churn,
  layout_soa, probe_dispatch PGO legs) per backend in
  `benchmarks/RESULTS.md`; C/C++/Rust columns re-measured,
  Kotlin stated absent on this machine, never estimated.

### Changed

- Cheap PGO counters: training instrumentation is now
  compile-time integer site ids with a plain increment per
  hit (profile format v2, v1 profiles still load) instead of
  a string-keyed runtime call per hit. Measured
  probe_dispatch training run: 2229 ms before (audit
  baseline, ~11.6x un-guided) to 227-337 ms per backend in
  `benchmarks/RESULTS.md` (1.17x-1.60x un-guided); guided
  output is identical to un-guided, including the
  wildcard-first regression case.
- Bounds-check elimination deepened: a proven index fact
  survives a call to a known pulse whose summary proves it
  cannot mutate the guarded storage (facts about
  `ref`/`mut_ref` arguments still die, unknown/extern/
  closure calls still kill everything), and counted-loop
  propagation proves `v[k]` inside `while k < 100` under a
  dominating `100 <= v.len()` fact. The panic contract is
  unchanged where no proof exists.

### Fixed

- Container round-trip provenance hole (Andersen-lite store
  sets): returning a `ref` to a container element, or to a
  value stored into a container from a local and read back,
  is now XP3005 on every backend — element reads are
  copies, so the borrow dangled (transpiler/XIL segfaulted
  on the shape). Owning the element copy remains legal, and
  field round-trips that were sound still compile.
- Lysogen method call on a `ref` aggregate receiver passed
  the caller's slot address as `self`, reading the aggregate
  pointer word as field 0 (garbage result); it now passes
  the aggregate pointer, matching the other backends.
- Lysogen `cast(n, char)` for a non-scalar `n` (negative,
  above U+10FFFF, or a surrogate) now yields U+FFFD on
  x86_64 and AArch64, matching transpiler/LLVM.
- Docs drift: README/manual golden counts and Lysogen parity
  wording now match the measured suite, the stale PGO
  roadmap line and harness count are corrected, and a stale
  benchmark comment no longer calls shipped Phase 5 work
  future work.

### Known gaps

- No mechanized proof, no full region polymorphism, no
  Polonius-style borrow checker, no Send/Sync proof: the
  formal core remains a tested subset, and Lysogen still
  rejects event emit/absorb, non-constant global
  initializers, and one closure conversion shape with named
  diagnostics (the golden allowlist above).

## [0.3.1] - 2026-12-16

### Fixed

- PGO probe-arm reorder could change program meaning: arms
  after a wildcard arm are unreachable (first-match
  semantics), but `--pgo-use` sorted the wildcard last while
  keeping those arms, resurrecting them. The reorder now
  drops unreachable arms before sorting the live literal
  arms. Found by live-verifying the published v0.3.0 release
  archive (guided output changed 149 -> 80 on a
  wildcard-first probe); golden regression case added.
  Everything else in v0.3.0 is unchanged.

## [0.3.0] - 2026-12-15

### Added

- Lysogen Memory Model, Phase 7 (Formal Core and PGO) — the
  final phase of the Lysogen plan. Two halves. (1) A formal
  core for the language (`docs/formal-core.md`): a small,
  precisely defined subset (`int`/`bool`/`Vec<int>`/`unit`,
  `let`/sequence/assign/`if`/`while`/`probe`/`capsule`,
  `own`/`ref`/`mut_ref`/`plain` calls) with flow-sensitive
  typing and ownership rules mapped to the existing
  diagnostics (XP3001 use-after-move, XP3002 borrow conflict,
  XP3003 write through `ref`, XP3004 move in a loop, XP3009
  capsule escape) and a small-step operational semantics with
  progress/preservation stated and proof-sketched. The core is
  executable (`tests/formal/core_spec.py`, `make
  check-formal`, part of `make test`): random well-typed core
  programs are stepped on the abstract machine with the
  safety invariant checked after every step, translated to
  `.xp`, and every backend's output must agree with the
  machine. Campaign evidence: 40 generated programs / 9,106
  machine steps differentially on transpiler+XIL+Lysogen
  (plus LLVM), 500 more programs / 122,663 steps
  machine-only, 6 negative checker cases rejected. (2)
  Profile-guided layout/allocation: build a training binary
  with `--pgo-generate=<profile>`, run a representative
  workload (pulse/probe-arm/Vec site counts plus runtime
  allocation counters are written to the profile on exit),
  then rebuild with `--pgo-use=<profile>`. The guided
  transforms are semantics-preserving and applied on the
  shared AST before any backend, so all backends agree: Vec
  presize (`reserve(avg)` after spawn, replacing growth
  reallocations), hot-first literal probe-arm order (wildcard
  last, first-match semantics unchanged), and hot-first pulse
  layout. `--pgo-use=<profile> --layout-report` is the
  allocation/cache report: hot pulses, allocation counters,
  capsule peak working set in cache lines, probe order with
  hit counts, and each presize's byte/cache-line cost.
  `Vec.reserve(n)` is also available directly on every
  backend (exact-fit capacity hint; non-positive or
  below-length is a no-op). A frontend fuzz campaign
  (`tests/fuzz/`, `make check-fuzz`) mutates golden-suite
  seeds into an ASan/UBSan-built compiler across AST/IR/C++
  emit, reports and Lysogen builds: 1,680 mutated programs
  over three seeds, no crash, timeout or sanitizer report.
  Measured on Lysogen native (best of five, same machine):
  PGO probe dispatch 190ms -> 106ms (1.8x, hot arm sorted
  first), vec push 245ms -> 244ms guided (presize removes
  ~17 growth reallocations; the push loop dominates, so the
  win is honestly small); un-guided regression suite
  unchanged within noise (loop sum 199ms -> 198ms, vec push
  247ms -> 245ms, capsule loop 17ms -> 17ms, layout SoA
  448ms -> 441ms, world churn and echo overlapping both
  sides across repeated runs). Honest limits: the formal
  core is a subset with a proof sketch checked by generated
  programs — not a mechanized proof, the backends are
  differentially tested rather than verified, and no
  Rust-level proven-safety claim is made; PGO allocation
  counters count `xprt` runtime allocations only (the C++
  backends' generated containers are not counted), training
  pays counter overhead and needs a representative workload,
  presize needs a single spawn site per Vec, arm reorder is
  literal-arms only, and a stale profile leaves unmatched
  sites in their un-guided form.

### Fixed

- Transpiler: a `probe` whose wildcard arm was not last
  generated invalid C++ ("else without a previous if") while
  the IR backends ran it. First-match semantics — arms after
  `_` are unreachable — is now implemented identically on
  every backend. Found by the Phase 7 formal-core
  differential test, which generates wildcard arms in any
  position; golden case `probe_wildcard_order` pins it.

## [0.2.9] - 2026-12-15

### Added

- Lysogen Memory Model, Phase 6 (Echo and FFI Safety):
  structured concurrency with a compile-time data-race proof
  and declared FFI contracts. `EchoScope` (`~link "task"`) is
  the nursery: `echo_scope_spawn(scope, work)` adds a
  cancellable child to the parent scope,
  `echo_scope_join(scope)` waits for every child in spawn
  order, frees each one and returns the results, and
  `echo_scope_cancel_join(scope)` signals cooperative
  cancellation to all children first, then joins and frees
  them deterministically — no child outlives its parent
  scope. The compiler proves the sharing side where it can
  see it, with no new annotation: a task/Echo child touching
  a mutable global or `flux` is XP3015, and capturing a
  `ref`/`mut_ref` alias or raw pointer from the parent is
  XP3016, while snapshot captures, immutable globals and
  consts, channels, atomics, mutexes and generational
  handles cross freely. An `extern` pulse may declare its
  boundary with a contract clause —
  `contract { nonnull(p) length(p, n) owner(caller)
  free(none) thread(safe) callback(scoped) }` (also
  `nullable`, `encoding(utf8|bytes|ascii)`,
  `callback(stored)`) — a malformed contract or a call site
  that provably violates it (literal null into `nonnull`,
  negative length) is XP3017, and a pointer/callback extern
  with no contract warns XP3018 so existing bindings keep
  building. The new `ffi` module (`~link "ffi"`) guards the
  runtime side: `ffi_callback_new`/`ffi_callback_fn`/
  `ffi_callback_revoke`/`ffi_callback_free` give a stored
  callback a lifetime boundary (a late call after revoke
  returns -1 without touching the work or its captures),
  plus `ffi_require_len` / `ffi_require_nonnull_word`
  wrapper checks. `--unsafe-report` now counts FFI
  contracts, uncontracted pointer/callback externs and
  task/Echo spawn sites per file and zone, tying the FFI
  surface to the Phase 4 trust zones. Measured before/after
  on Lysogen native (best of five, same machine): loop sum
  199ms -> 200ms, vec push 246ms -> 248ms, world churn
  1003ms -> 995ms, capsule loop 17ms -> 17ms, echo
  spawn/wait 99-109ms both sides across repeated runs — no
  regression, as Phase 6 is compile-time proof plus library
  code with no codegen change. ThreadSanitizer on the scope
  case reports no data races (two pre-existing thread-leak
  warnings from the task runtime). Honest limits:
  cancellation is cooperative (a child must poll its
  token), a panic in a child still exits the process, a
  closure forwarded through a parameter and foreign code
  behind a contract are trusted boundaries, and this is not
  yet a full Send/Sync or lifetime proof.

### Fixed

- Lysogen native: a bare `return` in a pulse returning a
  forge/enum (or `str`) now returns the type's default — a
  zeroed aggregate block (or empty string) — instead of a
  null word that panicked at the caller as an empty
  aggregate. Found by the Phase 6 backend-parity audit
  (the golden `bare_return` case); fixed on both the
  x86_64 and AArch64 emitters.

## [0.2.8] - 2026-12-15

### Added

- Lysogen Memory Model, Phase 5 (Layout and Check
  Elimination): the compiler now controls physical layout
  visibly and removes checks only with proof. Native
  aggregates stay one 8-byte word per field/payload in
  declaration order on every backend — fields are never
  reordered, so a forge crossing an `extern` boundary keeps a
  stable C layout contract and serialization formats cannot
  drift. `Vec<T>` gained small-vector inline storage on the
  native/LLVM runtime: header plus the first 8 elements in
  one allocation, the element stream 16-byte aligned
  (SIMD-friendly), growth moving to its own block and clone
  as a single allocation; `str` already kept header and
  inline buffer in one allocation (capacity at least 16) and
  is now documented as that contract. Flat scalar
  forge/enum blocks clone and free by word copy instead of
  descriptor recursion. `xphage --layout-report <files...>`
  prints each forge/enum layout (bytes, cache lines, field
  offsets with the program's own access counts), hot/cold
  split candidates for large forges with cold fields,
  array-of-structs to struct-of-arrays column candidates
  where a `Vec<Forge>` is swept, the FFI C-layout contract
  (size, alignment, field offsets) of extern-crossing
  forges, and the check-elimination count. Bounds-check
  elimination is proof-based: a middle-end must-analysis
  proves `0 <= i < v.len()` from a dominating guard, a
  counted loop, a non-negative index, or an earlier checked
  access of the same pair, and any intervening call or
  shrink kills the proof — an unproven index keeps its exact
  panic contract on every backend (for example
  `world_get`'s slot read is proven by its own guard, while
  the generations read stays checked because no proof covers
  that column). Fresh single-use aggregate values move
  instead of cloning on the Lysogen native backend (store,
  return, container push/set, spawn payload, closure
  capture), preserving value-copy semantics for named values.
  Measured before/after on Lysogen native (best of five, same
  machine): world churn 1465ms -> 996ms, vec push 251ms ->
  253ms, loop sum 203ms -> 200ms, capsule loop 17ms -> 17ms,
  string build 15ms -> 16ms, map ops 145ms -> 152ms (the
  last three within run-to-run noise; the win is where
  aggregate copies and small Vecs dominate). Honest limits:
  no automatic hot/cold split or SoA transform yet (the
  report proves the candidate; `World<T>` is already SoA),
  no automatic SIMD vectorization (layout and alignment are
  ready), sized-integer overflow wraps by design, and
  generation checks stay until a proof can remove them.

## [0.2.7] - 2026-12-15

### Added

- Lysogen Memory Model, Phase 4 (Tri-Modular Trust Zone): the
  tri-modular file types are now capability zones the compiler
  verifies. `.xh` (Logic) and `.xui` (UI) are restricted —
  declaring or calling user `extern` pulses is XP3010,
  `unsafe` blocks and raw pointers (`*mut T`/`*const T`, `&x`,
  `*p`) are XP3011, ambient authority (`bypass`/`proc` shell,
  `env`, `glob`, `ether`) is XP3012, top-level execution or a
  UI declaration in the wrong layer is XP3013 (the coded form
  of the old layer warnings, now also covering single-file
  builds), and a mutable alias crossing the boundary
  (`mut_ref` returned from Logic/UI, `mut_ref` parameter into
  UI) is XP3014. `.xp0` (Engine) holds the full capability —
  FFI, raw buffers, `unsafe`, platform shell — behind safe
  pulse signatures; data crosses zones by value copy, `own`
  transfer, immutable `ref` share, generational handle, or an
  Engine-zone FFI capsule, and a `mut_ref` parameter into
  Logic remains a declared lend. `.xp` (Beginner) keeps every
  capability in one file. Migration is deliberately gentle:
  findings are warnings by default and silent in `.xp`/`.xp0`,
  so no existing project breaks; `--zone=strict` promotes
  every finding (including `.xp`) to an error when a project
  is ready to enforce the boundary, and `--zone=off` silences
  them. `xphage --unsafe-report <files...>` prints the
  per-file, per-zone unsafe surface (extern declarations and
  calls, `unsafe` blocks, raw pointers, ambient authority,
  `flux`, zone-crossing calls, cross-zone flux writes) for
  audit; standard-library modules are the trusted
  implementation layer, counted there and never warned about,
  and calling a stdlib extern API (e.g. math `sqrt`) is
  ordinary API use. Each code has `--explain XP301x`, the LSP
  surfaces Logic/UI findings in the editor, and the check is
  syntactic and identical before every backend, so generated
  code and runtime performance are unchanged. Measured
  before/after: Lysogen native world churn 1490ms -> 1478ms, capsule loop 18ms -> 18ms, loop sum 200ms -> 202ms, vec push 246ms -> 251ms (best of three, same machine; differences are run-to-run noise, the zone check is compile-time only and generated code is unchanged); LLVM world churn 244ms, capsule loop 8ms; compile time for a clean tri-modular program is identical with zone checking on, off and strict (50ms / 50ms / 49ms best of five).
  This is capability placement, not yet a lifetime/aliasing
  proof: a safe signature can still wrap a wrong FFI contract
  inside Engine, and Echo/FFI contracts are a later phase.

### Fixed

- LLVM backend: an `unsafe { ... }` block inside a pulse body
  now lowers transparently, matching transpiler, XIL and
  Lysogen. It previously threw "statement kind 43 is not
  supported by the LLVM backend yet" — found by the Phase 4
  trust-zone golden tests, which exercise `unsafe` on every
  backend.

### Changed

- `world` handle lookup is single-pass: `world_get`,
  `world_remove`, `world_set` and `world_update` inline the
  tag/bounds/generation checks instead of calling
  `world_alive` and re-reading the slot. Measured churn
  (`benchmarks/world_churn.xp`): Lysogen 1967ms -> 1548ms
  (get-only loop 592ms -> 311ms), LLVM 309ms -> 246ms,
  transpiler 714ms -> 619ms. The native backend's remaining
  handle overhead is the non-inlined pulse call plus the
  `Option` copy and checks (a raw Vec index loop of the same
  shape runs in 24ms on Lysogen); inlining and proof-based
  generation-check elimination are Phase 5 work.

## [0.2.6] - 2026-12-15

### Added

- Lysogen Memory Model, Phase 3 (Generational Handle): a new
  standard-library module, `~link "world"`, for graph, scene,
  entity and UI-node data that tree ownership cannot express.
  `World<T>` is a dense slot table with free-list reuse and
  `Handle<T>` a copyable value carrying slot index, generation
  and a unique world tag — no lifetime annotations, no raw
  pointers, no GC, no reference counting. `world_add` returns
  the handle; `world_get` returns `Option<T>`; `world_require`
  panics naming the handle; `world_remove` returns the removed
  value as `Option<T>`; `world_set`/`world_update` write
  through a live handle; `world_alive`, `world_len`,
  `world_is_empty`, `world_clear`, `world_handles`,
  `handle_null<T>()`, `handle_is_null` and `handle_eq`
  complete the surface. Removing a value bumps its slot's
  generation, so every older handle is stale forever, even
  after the slot is reused: a stale handle never reads the new
  occupant (no use-after-free, no silent wrong object), and a
  handle presented to a different world is rejected the same
  way through its tag. `Handle<Player>` passed where
  `Handle<Enemy>` is expected is a compile-time error
  (XP2013). Values are read by copy, so two handles never
  yield two mutable aliases of one slot. The module is
  ordinary XPhage source compiled by every backend, so
  semantics are identical on transpiler, XIL, LLVM and
  Lysogen, verified by golden tests (basic, graph cycle,
  foreign/null, stale/foreign panic, type mismatch) and
  ASan/UBSan/LSan. Measured churn (200k rounds of
  add/get/remove x8, `benchmarks/world_churn.xp`): LLVM
  309ms, transpiler 714ms, Lysogen 1967ms run time. This is
  not yet a lifetime/aliasing proof: handle fields are
  visible (XPhage has no field privacy yet), a World is
  single-threaded aggregate state like a Vec, and check
  elimination for generation checks is a later phase.

### Fixed

- Transpiler: `Vec`/`Map`/`Set` `len()`/`size()` now emit a
  signed `(long long)` cast. `len()` is XPhage `int`, but the
  bare unsigned `.size()` made an untyped countdown binding
  (`shadow j = v.len() - 1; while j >= 0`) underflow and loop
  forever instead of terminating; the other backends already
  treated the result as signed.

## [0.2.5] - 2026-12-15

### Added

- Lysogen Memory Model, Phase 2 (Capsule Ownership): explicit
  `capsule [name] { ... }` lexical arena regions. Aggregates
  allocated inside a capsule bump-allocate from a runtime arena
  on the LLVM and Lysogen backends and are released in bulk at
  capsule exit (fallthrough, `break`, `continue`, scalar
  `return`); the transpiler and XIL backends free the same
  values deterministically at the capsule scope boundary, with
  identical semantics on every backend and no lifetime
  annotations in ordinary code. The checker proves no aggregate
  escapes its capsule — assignment, return or yield to outer
  storage, storing into an outer container, a callee whose
  summary stores the parameter (by-value parameters included),
  an `extern` argument, `task_spawn`, and `quantum`/`absorb`
  inside a capsule are the new diagnostic XP3009, with an
  `--explain` entry; scalars, output and compound `str` append
  cross the boundary freely, and capsules nest. Automatic
  escape inference classifies every aggregate binding
  (no-escape, capsule, caller-escape, global-escape,
  thread-escape, ffi-escape) and `xphage --allocation-report`
  prints the classification with the allocation strategy that
  follows. This is not yet a lifetime/aliasing proof, and
  automatic arena placement beyond an explicit capsule is not
  applied yet: inferred no-escape values keep deterministic
  scope-exit freeing.

## [0.2.4] - 2026-12-15

### Added

- Lysogen Memory Model, Phase 1 (Proof Foundation): alias,
  provenance and escape analysis with per-pulse summaries
  (return-borrow sources naming the exact parameter/`self`/
  global/local, parameters mutated/stored/moved, method
  self-mutation, and a recorded Echo thread-share class),
  computed by fixpoint iteration with no new syntax and no
  lifetime annotations. Summary-precise provenance removes
  false positives (`pick(a, b)` returning `b` borrows only `b`;
  a pulse returning a global borrows nothing from its
  arguments) and method provenance now resolves the receiver
  type instead of guessing from same-named methods. New
  diagnostics: XP3008 (mutating/moving a container while
  iterating it, including Map `keys()`/`values()`, and using a
  borrow after its origin moved) and XP2078 (`for` over a
  Map/Set/`str`/scalar, suggesting `keys()`/`values()`/
  `to_vec()`/a range), both with `--explain` entries; XP3001
  now carries a secondary "moved here" span.

### Fixed

- Closures capturing a `ref`/`mut_ref` parameter now snapshot
  the value (the qualifier no longer leaks into the capture
  encoding, which stored a reference to the caller's storage
  on the transpiler), and moves inside a closure body no
  longer poison the outer local with a false XP3001.
- The qualifier lattice is enforced at every boundary:
  `own`/`mut_ref` may downgrade to `ref`, but a `ref` passed
  to a `mut_ref` parameter, returned as `mut_ref`, bound to a
  `mut_ref` name, or assigned to a `mut_ref` target is XP3003
  instead of a raw backend error or silent copy; calling a
  mutating method (self-field assignment or a mutating builtin
  on a self field, per the summary) on a `ref` receiver is
  XP3003, and an index element (`vv[0]`) as `mut_ref` is
  XP3003 because element reads are copies.
- Move sinks are complete: an `own` binding moves its source
  (XP3001 on reuse, XP3004 for a loop-external source), `own`
  forge fields (spawn and assignment), `own` enum payloads and
  `own` container elements reject borrowed storage with
  XP3006, partial moves (`take(h.items)`, `take(vv[0])`) make
  only that place XP3001 to reuse while other fields stay
  usable and a fresh assignment reinitialises it, and a move
  in a `while` condition is XP3004. Borrowed aliases are
  detected through `ref` bindings of a parameter (XP3002) and
  for a method receiver aliased by a `mut_ref`/`own` argument
  (`c.add_other(c)`). `probe` payload and `for` element
  bindings carry borrowed provenance (own sink is XP3006, not
  XP3004), a returning branch no longer poisons the moved
  state after a branch/probe, a generic `own T` instantiated
  with a scalar copies instead of moving, `beam` accepts
  `ref` scalars, and diagnostic de-duplication includes the
  column so two same-message faults on one line both report.
- Globals and `flux` state referenced from a closure are live
  on every backend (not snapshot captures), including forge
  field-default closures; `for` over a `flux` Vec works on the
  transpiler, a non-mutating method on a `ref` receiver
  compiles instead of leaking a raw backend error, and the
  driver now returns the program's real exit status (panic is
  101, signal death is 128+signal) instead of masking it as 0.

### Known gaps

- Lysogen Phase 1 is provenance analysis, not yet a
  lifetime/aliasing proof, and is not claimed as one: capsules,
  generational handles, tri-modular trust zones, compiler data
  layout, proof-based check elimination and Echo/FFI contract
  capsules are later phases. Echo thread-sharing is recorded
  in pulse summaries but not yet checked, so sharing a value
  across tasks is not yet a compile-time error.

## [0.2.3] - 2026-12-14

### Fixed

- Explicit stdlib files plus `~link` merge once on Windows too:
  the already-loaded check now normalises backslash span paths
  (`D:\...\library\crypt\crypt.xh`) and relative paths
  (`library/os/os.xh`) before matching, instead of merging a
  second copy and failing with XP2010 duplicate definitions.
  This unblocks building XPM (and any explicit-stdlib build) on
  Windows with the released compiler.

## [0.2.2] - 2026-12-14

### Added

- `.xui` professional vocabulary, XPhage-style (not a Compose
  clone): `forge` components with props, `probe`/`diverge`
  conditional rendering, `repeat` list rendering, `BeamBar`
  (app bar), `NavOrbit` (tabs/bottom navigation), `Stream`
  (lazy virtualised list), `Veil` (dialog), `Rise` (bottom
  sheet), `Fan` (menu), `Tick` (checkbox), `Choice` (radio),
  `PulseBar` (progress), `Tag` (chip), `Halo` (avatar),
  `Beacon` (badge), `Probe` (search field), `Glyph` (vector
  icon), and weave modifiers `.type(caption|body|subtitle|
  title|headline|display, regular|medium|semibold|bold)`,
  `.font_size()`, `.font_weight()`, `.letter_spacing()`,
  `.theme(surface|primary|background|border|error|success)`,
  `.shadow()`, `.elevation()`, `.alpha()`, `.rotate()`,
  `.scale()`, `.translate()`, `.disabled()`, `.keyboard()`
  and `.multiline()`. `Divider` now lowers to the real engine
  divider. Golden-covered with a stub engine (`tests/golden/xui/pro.xui`).

- Lysogen linker: **AArch64 executables for Linux glibc/musl,
  Android, FreeBSD, NetBSD and OpenBSD** are now linked by
  XPhage's own linker — no cross toolchain (x86_64 own-linking
  covers Linux glibc/musl). The architecture is taken from the
  input objects (mixed-architecture inputs are a hard error);
  AArch64 PLT/GOT, copy relocations, TLS local-exec (`TPREL`)
  and initial-exec GOT slots, and `JUMP26`/`LDST128`
  relocations are supported, and outline-atomic helpers
  (`__aarch64_cas8_acq_rel` and friends) are synthesized by
  the linker so no libgcc archive is needed, so e.g.
  `xphage build --backend=lysogen --target=aarch64-unknown-freebsd`
  cross-links from an x86_64 host given a target-platform
  `libxprt.a` (`XPHAGE_CROSS_XPRT`) and the target sysroot lib
  dir via `-L` for copy-relocation sizing. Each platform gets
  its real loader, `DT_NEEDED` sonames, `EI_OSABI`, BSD
  identity notes and synthesized `_start`
  (`__libc_start_main` / `__libc_init` / `__libc_start1` /
  NetBSD CRT / `_csu_finish`), with `.preinit_array` /
  `.init_array` / `.fini_array` run exactly once (Linux
  walkers, dynamic-linker arrays elsewhere). `xphage link`
  gains `--platform=`, `--needed=SONAME` and `--interp=PATH`;
  OpenBSD's versioned libc/libm sonames are taken from
  `--needed` or discovered in the sysroot `-L` dir, never
  invented. Undefined data symbols whose copy size cannot be
  found, and GOT relocations to local symbols, are hard errors
  naming the symbol. macOS/Windows/DragonFly and x86_64
  BSD/Android builds still use the system linker driver.
  Proof levels: Linux execution is harness/CI-verified; the
  musl/Android/BSD AArch64 legs are structural checks in
  `tests/native/run_aarch64.sh` until run on target systems.
- Memory safety: **stored borrows are rejected (XP3007)** and
  moving a local `ref`/`mut_ref` binding into `own` is now
  XP3006 on every backend. `ref`/`mut_ref` are boundary/binding
  qualifiers only: forge fields, enum payloads, globals,
  generic arguments (`Vec<ref int>`, `Map<K, ref V>`), tuple
  elements, spawn/cast types and nested parameter/return types
  cannot store them — previously these leaked raw backend
  errors or compiled inconsistently across backends. Stored
  `own`, boundary `ref`/`mut_ref`, local ref bindings and
  function types taking/returning `ref` remain allowed.
  `--explain XP3007` documents the rule. This is still not a
  full lifetime/aliasing proof, and is not claimed as one.
- Benchmarks: **C++ twins** (`std::vector` /
  `std::unordered_map` / `std::string`, `c++ -O2`) join C,
  Rust and Kotlin for every program including `big_program`,
  with identical checksums required and measured results in
  `benchmarks/RESULTS.md`. Generated Map/Set containers cache
  the hash seed per table and use the runtime's one-multiply
  hash finalizer (see RESULTS.md for the measured effect).
- Vulkan (`gfx` module): **custom SPIR-V shaders and offscreen
  rendering**. `gfx_vk_compute_spirv_file` runs a caller-supplied
  `.spv` compute shader over a compute buffer (documented
  binding/push-constant contract), and render targets
  (`gfx_vk_target_new`/`clear`/`triangle`/`render`/`pixel`)
  draw colored triangles through a real graphics pipeline —
  embedded vertex/fragment shaders, or a caller-supplied SPIR-V
  fragment shader via `gfx_vk_target_fragment_file` — with
  exact pixel readback. Missing or invalid shader files fail
  loudly with a named error. No window surface/swapchain yet:
  presentation is not claimed.

### Known gaps

- Memory safety is deeper but still not a full lifetime/aliasing
  proof, and is not claimed as Rust-level yet.
- Lysogen own-linking proof levels: Linux execution is
  harness/CI-verified; the AArch64 musl/Android/BSD legs are
  structural checks until run on target systems. macOS, Windows,
  DragonFly and x86_64 BSD/Android builds still use the system
  linker driver.
- Vulkan has no window surface/swapchain yet (offscreen rendering
  and compute only), and PhageUI has no release yet — it ships
  when a stable version builds real Android and web apps.
- `.xui` vocabulary outside the lowering (for example `strand`,
  Canvas/Layer, Toggle/Slider flux bindings) remains a hard
  `XP2100` error naming the construct.

## [0.2.1] - 2026-12-14

### Added

- Lysogen: the native backend formerly called xil-native is
  renamed **Lysogen** (`--backend=lysogen`; the old spelling
  remains an alias). It now emits **XCU**, XPhage's own
  relocatable object format (`--emit=xcu`, spec in
  `docs/xcu-format.md`), and the **Lysogen linker**
  (`xphage link`) links XCU objects with ELF objects/archives
  into a Linux x86_64 executable itself — PLT/GOT, copy
  relocations, TLS and archive pulling included, no cc/ld.
  `--emit=obj` still writes an ELF object for interop.
  AArch64 linking still needs a cross toolchain (stated
  limit); AArch64 XCU emission works.

- Benchmarks now include Kotlin (JVM) equivalents of every
  program plus a big-program log-analytics benchmark
  (300k records; XPhage + Kotlin twins, identical checksum),
  measured in `benchmarks/RESULTS.md` with JVM startup
  included in the Kotlin wall times and stated there.
- File-scope realm declaration (package style): a file may
  start with `realm AeonCoreX::Capsid` (no block) and every
  declaration in the file belongs to that nested realm, as if
  wrapped in `realm AeonCoreX { realm Capsid { ... } }`.
  `~link` lines may precede or follow it. A `pulse main`
  inside a realm is the program entry point when the build
  has no top-level main (more than one realm main is an
  error naming them); `realm AeonCoreX::Capsid { ... }` is
  also accepted as the block spelling. Ships with a Capsid
  project template (`templates/capsid/`) using the form.
- WebAssembly target: `xphage build --backend=llvm
  --target=wasm32-wasi app.xp` cross-builds a WASI module
  (needs wasi-sdk via `XPHAGE_WASI_SDK` and the wasm32 runtime
  archive, `make xprt-wasm` or the `wasm32-wasi` release
  archive). Programs run under any WASI host (Node, wasmtime,
  browsers with a WASI shim) with stdout, exit codes and
  preopened-directory file IO; declarative `.xui` + flux apps
  build and run the same way. Wasm builds default to -O2.
  Sandbox limits are explicit errors, never silent stubs:
  networking reports IoError kind 8, and subprocesses /
  dlopen-backed TLS, crypt and gfx fail loudly. Threads use
  wasi-libc's emulated pthread (spawn does not create real
  threads). The `wasm32-wasi` release archive ships the
  runtime + stdlib source only — no compiler binary, stated
  in its BUILD-INFO; a host compiler does the cross-build.
- Compiler-native declarative `.xui` lowering with a flux
  reactive observer. A `.xui` file with `fusion Name { ... }`
  screens (Orbit/OrbitH/Signal/Mesh/Scaffold, Vision/Trigger/
  Input/Toggle/Slider/Image/Spacer/Divider, weave() chains,
  atom styles, `flux` + `emit`/`absorb`) is lowered by the
  compiler itself to Fusion engine builder-API calls — no
  prototype tool in the build — so
  `xphage build examples/widgets.xui <Fusion engine modules>`
  builds directly on every backend, synthesizing a screenshot
  main only when the build has no main of its own. The
  compiler tracks which flux variables each bound
  `Vision(f"...{count}...")` template depends on and inlines a
  re-render of exactly the dependent bound nodes at each flux
  assignment in an absorb handler: bound views re-render on
  flux change with no hand-written or generated update pulse.
  Unlowerable vocabulary (strand, Canvas/Layer, `.elevation`,
  Toggle/Slider flux bindings, Image file paths) and a `.xui`
  build without the engine modules are hard `XP2100` errors
  naming the construct, never silent approximations.

- Android compiler archives and BSD aarch64 archives join the
  release matrix: `aarch64-linux-android` (phones) and
  `x86_64-linux-android` (emulator) cross-compiled with the
  NDK (`scripts/build_android.sh`, API 24+, transpiler+XIL+
  Lysogen codegen, no LLVM backend in that build — BUILD-INFO
  states it), and `aarch64-unknown-freebsd/openbsd/netbsd`
  built and smoke-tested in real BSD VMs like their x86_64
  twins. DragonFly stays x86_64-only; GhostBSD/HardenedBSD
  use the FreeBSD archive; CheriBSD remains audit-only.
  `scripts/install.sh` detects Android/Termux. Android
  execution proof on a real device is stated in the release
  notes at whatever level was reached, never implied.

### Fixed

- Android/Termux: generated programs no longer link the
  GCC-only `-lstdc++fs`, which Android clang/libc++ does not
  ship — `xphage run hello.xp` on a phone failed at the final
  link with `ld.lld: unable to find library -lstdc++fs`.
  `__ANDROID__` now joins the macOS/BSD exclusion in the
  transpiler and LLVM link lines and in CMake platform libs.

- Android archives now link libc++ statically: the v0.2.1
  Android compiler dynamically needed `libc++_shared.so`,
  which is neither an Android system library nor shipped in
  the archive, so it could not start on a device or in
  Termux. The Android build now fails if the binary needs
  any non-system library, and `install.sh` prints the real
  loader error when the installed binary does not run.

- macOS linking of generated programs: extern asm labels now
  carry the Mach-O leading underscore on Apple platforms
  (`_xprt_sys_pid`), where the bare ELF spelling left every
  `xprt_*` reference undefined at link time. Verified by
  cross-compiling the generated declaration to a Mach-O
  object and checking the undefined symbol spelling.

- A build that lists stdlib module files explicitly (as xpm
  does) alongside a program that also `~link`s them no longer
  merges each module twice: explicit `library/<mod>/<mod>.xh`
  files seed the loaded-module set, so `~link "os"` +
  `~link "net"` with both files listed compiles instead of
  failing with duplicate definitions.

- Ownership moved-state is now branch-aware: `if c { take(xs) }
  else { xs.len() }` compiles (the linear walk reported a false
  XP3001 in the else branch), while use after a move on any
  reachable path — both branches, a `probe` arm, or a loop body —
  is still XP3001, and reassigning in the moving branch clears
  it. This is a deeper proven subset, still not a full
  lifetime/aliasing proof.
- Vec element slots are fixed 8-byte words on every target.
  The runtime allocated `sizeof(void*)` per slot, which is
  half the slot width on 32-bit targets (wasm32): Vec growth
  wrote out of bounds. Codegen now uses word-sized runtime
  entry points (`xprt_vec_push_word` etc.) so int/float
  elements are never truncated through a 32-bit pointer.
- DragonFly BSD: connecting to a closed loopback port could
  report success and reset immediately after, so a refused
  HTTP connect surfaced as `connection_closed` (12) instead
  of `connection_refused` (9). Connect now checks SO_ERROR
  and the pending reset, and a reset at connect time maps
  to kind 9 on every POSIX platform.
- Negative literal global initializers (`shadow x: int = -1`,
  likewise `atom`/`const`) now agree on every backend: the IR
  lowering kept only the operator text, so XIL emitted
  `= -;` and xil-native hard-errored while the transpiler and
  LLVM backends worked. Surfaced by the .xui lowering's
  bound-node globals.
- Bitwise/shift operator precedence: `&`, `^`, and `|` now bind
  tighter than `==`/`!=` (with `&` tighter than `^` tighter than
  `|`), and shifts bind looser than `+`/`-`, so `a & 1 == 0` is
  `(a & 1) == 0` on every backend instead of `a & (1 == 0)`.
  The `split` re-serialiser now parenthesises operator
  expressions so explicit grouping survives a split round-trip.
- `~link` now resolves in every file of a multi-file build, not
  only a single-file entry: a library module (or `.xh` logic
  layer) can link the standard library module it uses itself,
  modules still load at most once per compile, and a stdlib
  typo in a non-entry module is XP2071 like anywhere else.

### Changed

- Map/Set hot path: single seeded splitmix hash with 50% load
  growth. Measured `map_ops` (median of 5, same machine,
  checksum identical): 113 ms transpiler against C 41 ms,
  Rust 98 ms and Kotlin 401 ms in the rerun recorded in
  `benchmarks/RESULTS.md` — improved, still behind C/Rust,
  stated plainly.

### Known gaps

- No Rust-level lifetime/aliasing proof yet: ownership
  checking is a deeper proven subset (branch-aware moved
  state, forwarded-ref and borrowed-to-`own` diagnostics),
  not a full proof.
- The Lysogen linker targets Linux x86_64; AArch64 XCU
  emission works but AArch64 linking still needs a cross
  toolchain. Android archives are NDK cross-compiled
  (transpiler+XIL+Lysogen codegen, no LLVM backend in that
  build) and real-device execution proof is stated at the
  level reached, never implied. CheriBSD remains audit-only.
- `datetime` has no time-zone database (UTC + fixed offset),
  regex has no grapheme clusters, `EchoAgg` needs an explicit
  type, and FFI is C-shape only. WASM sandbox limits
  (networking, subprocesses, dlopen-backed TLS/crypt/gfx) are
  explicit errors.

## [0.2.0] - 2026-12-14

### Added

- Performance core. String append
  is amortized on every backend: `s += rhs` and `s = s + rhs`
  (identifier, forge field, and Vec element targets) grow the
  target's buffer geometrically instead of copying the whole
  string each time, with value semantics unchanged — a copy
  taken before an append never observes it. A string-literal
  right-hand side appends straight from read-only data with no
  temporary allocation on the LLVM/native backends.
- Map and Set are insertion-ordered hash tables on every
  backend (transpiler, XIL, LLVM, xil-native x86_64 and
  AArch64), including composite keys with `str` fields or
  payloads. Enumeration (`keys()`, `values()`, `to_vec()`) is
  insertion order everywhere: overwriting a key keeps its
  position, remove + reinsert moves it to the end, and sorted
  order is available only through the explicit collections
  helpers (`map_keys_sorted`, `set_to_sorted_vec`). This
  replaces the previous split (sorted on the C++ backends,
  hash-table order on LLVM/native), so code that relied on
  sorted enumeration must call the sorted helpers. The hash
  seed is per-process, so precomputed collision sets do not
  transfer between runs; this is hash-flooding resistance, not
  a SipHash-grade guarantee.
- Vec hot paths: the C++ backends generate a realloc-growing
  Vec for trivially-copyable elements (the C/Rust growth path),
  and the LLVM/native backends inline Vec push/get/len with
  the same bounds-panic contract.
- Native optimizer, first pass (x86_64 and AArch64, shared IR
  level): block-local integer constant propagation and
  folding, algebraic identities, dead pure-instruction
  elimination, temp-destination forwarding, compare-and-branch
  fusion, immediate arithmetic, signed division/modulo by a
  constant via magic multiplication (zero and `INT64_MIN / -1`
  still panic by contract), and selective frame-slot zeroing.
  It is a bounded pass, not an SSA rewrite, and does not claim
  LLVM -O3-class code generation.
- Language gaps closed. `EchoAgg<T>`
  carries an aggregate result (forge, `Vec`, `Map`, `Set`,
  enum, tuple) back across the task boundary with the same
  spawn/cancellable/poll/wait/cancel/free contract as the
  typed Echo variants: `echo_agg_spawn<Vec<str>>(...)` (the
  explicit type argument is required; generic inference does
  not read `T` back out of a closure return type), the result
  is boxed in runtime-owned storage, `echo_agg_wait` copies
  out so waiting twice yields two independent values, and
  `echo_agg_free` destroys the boxed original. Identical on
  transpiler, XIL, LLVM, and xil-native.
- FFI struct-by-value: a forge whose fields are recursively
  sized integers, `int`/`float`/`f32`, `bool`, `char`, raw
  pointers, or nested forges can now be passed to and
  returned from `extern "C"` pulses by value on every
  backend, with the equivalent C struct's layout classified
  per target ABI (SysV AMD64 eightbytes, AAPCS64 HFA and
  register/stack rules, Windows x64 size classes; by-pointer
  with sret/byval past the register classes). A forge with
  `str`/`Vec`/`Map`/`Set`/enum/closure fields, an empty
  forge, or a container/tuple extern parameter or return is
  the new hard error `error[XP2077]` (see `--explain
  XP2077`). Guarded by golden cases against libc
  `div`/`ldiv`/`cabs`.
- Regex is Unicode: matching is over codepoints in UTF-8
  text, so `.`, literals, classes and ranges see whole
  characters; `\d` is Unicode category Nd, `\w` is
  L/M/N/Pc plus `_`, `\s` is Unicode whitespace (Unicode
  15.0 tables), with `\uXXXX` / `\u{XXXXXX}` escapes and
  `\b`/`\B` word boundaries. Match and group offsets stay
  byte offsets. Invalid UTF-8 bytes are distinct units that
  only `.`, negated classes, and literal bytes match; POSIX
  classes stay ASCII. The Thompson NFA/Pike VM and its
  linear-time guarantee are unchanged.
- Tooling and platforms. The
  language server (`xphage lsp`) now does incremental document
  sync, document and workspace symbols, formatting, and
  hover/definition across tri-modular siblings and `~link`
  stdlib modules. Capsid, the official IDE, ships its editor
  core in its own repository (xphage-lang/capsid): Tauri +
  Monaco shell, compiler/LSP/XPM brain, tri-modular explorer,
  backend selector, Run/Build, with an Astro docs site.
  BSD support: separate CI workflow and README badge per
  platform — FreeBSD, OpenBSD, and NetBSD (x86_64 + aarch64)
  and DragonFly BSD (x86_64) build and run in real QEMU VMs
  (x86_64 runs the full golden suite); GhostBSD and
  HardenedBSD are verified on their FreeBSD base (hardening
  flags for the latter) without claiming execution on those
  systems themselves; CheriBSD is a Morello hybrid
  cross-compile gate with a purecap audit report, no
  execution claimed. `os_platform()` names the BSDs, and the
  LLVM backend targets BSD triples.

### Changed

- Map/Set hot path (Stage 1c, measured on map_ops, checksum
  unchanged 4999970): a single seeded splitmix per operation
  instead of two (raw key hash + seeded finalizer), and the
  index grows at 50% load instead of 70% (twice the index
  memory for shorter probe chains). Transpiler backend
  map_ops median 160ms -> 115ms locally; the same fix in the
  xprt runtime (XIL/Lysogen/LLVM) measures 121ms/152ms.
  Still behind C/Rust on this benchmark; stated plainly.

- Regex `\xHH` now means codepoint U+00HH, not a raw byte,
  and case-insensitive matching folds simple swap-case for
  ASCII, Latin-1, Greek, and Cyrillic. Patterns that relied
  on byte semantics for non-ASCII text will match
  differently; ASCII patterns are unchanged.
- On the LLVM/native backends, copying a `str` (assignment,
  parameter, return, container insertion, closure capture) now
  copies the buffer, matching `std::string` value semantics on
  the C++ backends, instead of sharing a refcounted buffer.
  This is what makes in-place append sound; the cost is that
  string copies are O(n) there, as they already were on the
  C++ backends.

### Fixed

- LLVM backend: mutating a default-constructed container field
  (`bag.items.push(x)`, `bag.m.set(k, v)`, `bag.s.add(x)` on a
  forge spawned without that field) now materialises the
  container in place instead of segfaulting or silently
  dropping the entry, matching the other backends. String
  `+=` also works on LLVM now; it previously hard-errored.
- Runtime aggregate clone/free for Map/Set now walks the
  table's dense entries directly. The previous snapshot-based
  walk freed borrowed key words the table still compared
  against once str copies became independent buffers
  (use-after-free under ASan); clone also preserves insertion
  order by construction now.
- LLVM backend: a void closure with a block body no longer
  asserts inside LLVM 23 (`getTerminator` on an unterminated
  block); the missed site now uses the same nullable
  terminator query as the rest of the backend.
- Realm-qualified types on the native backend: a forge or enum
  declared in a realm (`Geometry::Vector2`, `Geometry::Shape`)
  now resolves in parameter, return, field, local,
  generic-argument and `mut_ref` positions on `xil-native`
  (x86_64 and AArch64), matching the other backends instead of
  hard-erroring as an unsupported construct; guarded by the new
  native regression case `48_realm_qualified`. An
  `impl Geometry::Vector2 { ... }` receiver outside the realm
  also parses now — it previously sent the parser into a
  no-progress loop that exhausted memory.
- Same member name in two different realms (`Geo::Vec2` /
  `Geo::make` and `Physics::Vec2` / `Physics::make`) no longer
  reports a duplicate definition: declaration collection,
  duplicate detection and call resolution key on the
  realm-qualified name, unqualified calls inside a realm
  resolve to that realm's own member, and a genuine duplicate
  inside one realm still errors. Guarded by the new golden
  case `realm_test/same_name.xp` on every backend.
- Memory safety depth. Realm
  siblings are fully qualified on every backend: same-name
  `const`, forge, and `impl` methods in two realms resolve to
  their own realm (native previously returned the second
  realm's const for both, XIL generated a C++ redefinition),
  qualified enum construction and probe patterns work outside
  the realm (`Geo::Shape::Circle(2)`, `Geo::Shape.Square(3)`,
  `Geo::Shape::Flat`), `impl Geo::Vec2` outside the realm
  attaches to Geo's forge on the transpiler too, and a bare
  sibling type inside its realm (`pulse make() -> Bag`) now
  resolves on XIL, native, and LLVM, not only through C++
  namespaces. Aggregate `flux` globals work on every backend:
  `flux items: Vec<int> = spawn Vec<int> {}` and forge-valued
  flux can be mutated from pulses and read through qualified
  names inside and outside their realm, and computed scalar
  flux initializers (`flux total: int = 40 + 2`) run in
  declaration order before `main` on the IR backends.
  Guarded by the new golden cases under `tests/golden/memory/`
  and native case `50_memory_safety`.
- Borrowed-to-`own` moves are rejected with the new
  `error[XP3006]` (see `--explain XP3006`): passing a `ref` /
  `mut_ref` parameter, its field or element, a binding rooted
  at one, or a `ref`-returning call into an `own` parameter,
  `own` binding, or `own` return previously stole the
  caller's storage (the LLVM backend segfaulted on the
  double-free). Binding a copy first and moving the copy
  remains allowed, as do the value-copy escapes: storing a
  `ref` into a field or `flux` global, capturing it in a
  closure, and passing it by value all copy, and returning a
  `ref` to a field of a `ref` parameter is proven sound
  (XP3005 still rejects returning a `ref` to a local's field).
- LLVM deterministic free reaches native parity for
  temporaries: statement temporaries (discarded `set`/`get`
  result clones, method-receiver clones, string literals and
  concatenations, fresh arguments, condition and probe-subject
  temporaries) are destroyed at statement end instead of
  living to process exit, Map keys are deep-cloned and
  destroyed with their map (clone, `remove`, and `clear`
  included — the Stage 1 Map-key leak), and `Set.remove`
  destroys the stored element. A 100-iteration churn program
  mixing forge returns, `Map<str, Vec<str>>`, `Set<str>`, and
  `Vec<Vec<str>>` went from 94,000 leaked bytes in 2,000
  allocations to LeakSanitizer-clean under ASan/UBSan.
- Native deterministic free: string-literal temporaries are
  released at the end of the instruction that materialised
  them (x86_64 and AArch64), and fresh string results
  (concatenation, call returns, slice/`xp_to_string`) transfer
  into their slot without an orphaning clone. The same churn
  program went from 34,300 leaked bytes in 700 allocations to
  LeakSanitizer-clean. Collection method receivers that are
  call/index results now mutate a copy on the IR backends
  (`m.get(k).push(x)` no longer mutates the stored Vec on
  native, matching the C++ and LLVM backends), and XIL
  returning a `ref` to a field emits the real place instead of
  a dangling scratch register. LLVM `probe` on a directly
  constructed enum subject (`probe Shape.Circle(2)`) compiles
  now, matching the other backends.
- FFI libc name collisions on the C++ backends: declaring
  e.g. `labs` or `getenv` in `extern "C"` at XPhage widths
  no longer redeclares the libc symbol at a conflicting width
  in generated C++; extern declarations are emitted under an
  `_xp_extern_` alias bound to the real symbol by asm label,
  matching LLVM/native. Guarded by the golden case
  `numeric/ffi_libc_collision.xp`.
- xil-native scalar `f32` extern parameters and returns now
  convert between the native double word and single
  precision at the C boundary (x86_64 and AArch64); they
  previously crossed unconverted and read back as garbage.
- An explicit generic type argument naming the enclosing
  type parameter (`f<T>(x)` inside a generic body) is
  substituted during monomorphisation instead of mangling
  to `f__T`.

### Removed

- `println` and `eprintln` are removed from the `io`
  module: `beam` is the one canonical newline output,
  `print`/`eprint` write an exact `str` with no trailing
  newline, and calling the removed names errors with a help
  line naming the replacement. The official `cli`, `test`,
  and `log` packages and the XPhage Book were updated to
  match (package patch releases to follow; existing package
  releases are immutable).

### Known gaps

- Ownership provenance is a proven subset, not a full
  lifetime/aliasing proof: a `ref` stored into a container or
  field and read back loses its provenance, and unprovable
  shapes are allowed rather than rejected. XPhage does not
  yet claim Rust-level memory safety.
- Aggregate closure captures still leak with their
  environment on the native backend. Panic and `?`
  early-return paths may leak temporaries on
  the LLVM backend; normal paths are deterministic.
- `datetime` still has no timezone database and no
  local-time guessing: fixed UTC offsets only where explicit.
  A named zone needs embeddable, updatable tzdata with the
  same behaviour on every platform; reading the host's
  zoneinfo would break Windows parity, so this stays
  deferred rather than half-shipped.
- Regex has no grapheme clusters and no normalization
  (precomposed and decomposed forms do not match each
  other), and case folding is simple swap-case for
  ASCII/Latin-1/Greek/Cyrillic only — no multi-codepoint
  folds such as ß→ss.
- `echo_agg_spawn` needs its explicit type argument
  (`echo_agg_spawn<Vec<str>>(...)`); generic inference does
  not yet read a type parameter back out of a closure
  return type.

## [0.1.3] - 2026-12-13

### Added

- Tooling subcommands in the compiler binary: `xphage fmt`
  (idempotent formatter, semicolon-less stdlib style, `--check`
  for CI), `xphage doc` (API HTML + `index.json` from `///`
  doc comments, with `--check-examples` compiling and running
  fenced examples against pinned `// expect:` output), and
  `xphage lsp` (Language Server Protocol over stdio: live
  diagnostics from the real semantic analyzer, completion,
  hover, go-to-definition). They live in the compiler because
  each needs compiler internals; ecosystem tools remain
  separate repositories treating the compiler as an external
  binary, and the docs output is static files a registry can
  fetch as-is. The old unbuilt `tools/xphage-lsp` and
  `tools/xphage-doc` stubs are removed. See `docs/tooling.md`.

- Benchmark suite in `benchmarks/`: fib, loop sum, Vec push/sum,
  Map ops, string build, and HTTP keep-alive throughput, each
  with equivalent C and Rust programs printing an identical
  checksum. `run_benchmarks.py` builds every backend variant,
  verifies the checksums agree, and reports median wall times;
  measured results and methodology are in
  `benchmarks/RESULTS.md`, including the Rust column measured
  with rustc 1.100.1 (stable) on the same machine and run as
  the XPhage and C numbers. Scalar backends are in the C/Rust
  range; the ordered-Map and string-append-copy gaps are
  documented plainly in `benchmarks/README.md`.

- WebSocket client and server in `net` (RFC 6455): `ws_connect` /
  `wss_connect` and `ws_server_accept` / `wss_server_accept` over
  the existing TCP/TLS transports (TLS is OpenSSL, the handshake
  SHA-1 and masking randomness come from `crypt`; no hand-rolled
  crypto). Text/binary messages, fragmentation reassembly,
  ping/pong (ping is answered automatically), close handshake,
  and protocol violations (unmasked client frames, masked server
  frames, bad opcodes, fragmented/oversized control frames) as
  `Err(invalid_input)`. Messages up to 64 MiB.
- HTTP keep-alive and cookies in `net`: `http_connect` /
  `https_connect` open a persistent `HttpConnection` whose
  requests are framed by Content-Length/chunked encoding (never
  EOF), with leftover bytes buffered for the next response and a
  server close reported as `connection_closed` on reuse. A
  `CookieJar` stores `Set-Cookie` headers and sends the matching
  `Cookie` header (RFC 6265 domain/path/secure/expiry rules;
  `cookie_parse`, `cookie_jar_store`, `cookie_header`, and the
  server-side `http_set_cookie_header` / `http_respond_keep_alive`
  are public).
- Typed Echo results in `task`: `EchoStr`, `EchoFloat`, and
  `EchoBool` beside the int `Echo`, with the same
  spawn/cancellable/poll/wait/cancel/free contract. Str results
  cross the thread boundary as exact bytes through a
  generation-checked runtime result slot. Aggregate results are
  not carried directly (return a handle/index or an encoded str).
- Graphics text, images, and audio in `gfx`: `gfx_text` draws a
  built-in 6x9 bitmap font (ASCII printable, integer scales; no
  TrueType/Unicode shaping), `gfx_image_load_bmp` /
  `gfx_image_draw` load and blit uncompressed 24/32-bit BMP
  images, and `gfx_audio_load_wav` / `gfx_audio_play` play PCM
  8/16-bit WAV through SDL's audio queue. All over the existing
  runtime-loaded SDL2; PNG/JPEG/MP3/OGG decoders are not claimed.

- Tri-modular signature/body split works as one definition: a
  signature-only pulse in `.xh` plus its body in `.xp0` merges
  instead of failing as a duplicate (`XP2010`). A signature that
  disagrees with the definition on async-ness, type parameters,
  parameter types, or return type is the new `error[XP2021]`
  (see `--explain XP2021`). Two bodies remain a duplicate, and a
  signature with no body remains declared-only.
- Aggregate ordering comparisons (`<`, `<=`, `>`, `>=`) work on
  every backend for forge, enum, tuple, `Vec`, `Map`, and `Set`
  values: lexicographic by field/variant payload/element, the
  same order the C++ backends' generated operators define. The
  native backends previously hard-errored on aggregate ordering
  and the LLVM backend could not compile it; the C++ backends
  were also missing `>`, `<=`, and `>=`.

### Fixed

- `io_write` / `io_append` / `io_write_bytes` no longer truncate
  at the first NUL byte, and `io_read` / `io_read_bytes` return
  the file's exact bytes: both directions are length-aware now.

- The Docker image build is guarded against version drift: the
  root `Dockerfile` `XPHAGE_VERSION` defaults and header
  examples track the release version, the build-stage smoke
  test runs the XIL native backend on AArch64 as well as
  x86_64 and exercises the `regex`, `datetime` and Echo
  (`task`) modules on every backend, and
  `scripts/cut-release.sh` fails release preflight when a
  Dockerfile `XPHAGE_VERSION` default disagrees with the
  release tag.

- Returning a `ref`/`mut_ref` forwarded through another call is
  now `error[XP3005]` when the borrow ultimately roots at a
  local: `return ident(xs)`, returning a binding initialised
  from such a call, and returning a ref to a by-value/`own`
  parameter copy all previously compiled and dangled at runtime.
  Provenance is tracked through calls returning `ref`/`mut_ref`
  and through bindings; a ref rooted at a `ref`/`mut_ref`
  parameter, `self`, or a global remains fine. This is a
  provenance check, not a lifetime system: a ref stored into a
  container or field and read back loses its provenance.
- The native backend (x86_64 and AArch64) now frees displaced
  aggregate/str values deterministically instead of leaking
  them: `Vec.set`/`clear`, `Map.set` overwrite (including the
  duplicate incoming key), `Map.remove`/`clear`, duplicate
  `Set.add`, `Set.remove`/`clear`, and field, global and
  closure-capture overwrites. `Vec.pop`/`remove_at` transfer
  ownership to the receiving slot. Verified by the ASan/UBSan/
  LeakSanitizer runtime test (`make check-xprt`) and a native
  churn case checked against the transpiler oracle. The LLVM
  backend still uses process-lifetime allocation for aggregates.

- Composite `Map` keys and `Set` elements containing a `str`
  (a forge field, an enum payload, nested inside either) now
  hash and compare by content on the LLVM and native backends.
  They previously compared the string pointer word, so an equal
  key built from a different string object was not found
  (`Map.get: key not present`). The runtime hash tables gained a
  descriptor-aware blob mode for this.
- `error[XP2074]` now covers the whole key type: a float,
  container, closure, or raw pointer anywhere inside a
  forge/enum/tuple `Map` key or `Set` element is diagnosed, as
  is a generic key that instantiates to one of those
  (`put<Vec<int>>` with a `Map<K, int>` inside). Previously such
  keys hashed by identity on some backends and by content on
  others.
- A mutating method call on a call result mutates a copy on
  every backend: `v.get(0).bump()` no longer mutates the element
  stored in `v` on the native backends (the C++ backends already
  copied). Chained calls such as `make().dup().get()` are
  covered by golden tests on all backends.
- An enum named `Tag` compiles on the C++ backends; the
  generated discriminant type/field are now `XpTag`/`xp_tag`
  and cannot collide with user type names.

### Changed

- Borrow diagnostics teach place paths: `error[XP3002]` names
  both aliased places (`h.c`, `v[i]` — identical name indices
  now count as the same place) and suggests binding a copy of
  the exact place; a binding holding a forwarded ref counts as
  borrowing its origin. `--explain XP3002`/`XP3005` updated.

### Known gaps

- Ownership checking is a provenance check, not a lifetime
  system: there is no full lifetime or aliasing proof, and a
  ref stored into a container or field and read back loses its
  provenance. Rust-level memory safety remains the goal, not a
  claim made for this release.
- Echo results carry `int`, `str`, `float`, or `bool`;
  aggregate results are returned as a handle, index, or encoded
  `str`.
- Graphics text uses a built-in bitmap font, images are
  uncompressed BMP, and audio is PCM WAV; TrueType/Unicode
  shaping and PNG/JPEG/MP3/OGG decoding are not included.
- Repeated string append (`s = s + "x"`) copies the string and
  is quadratic; `Map` is an ordered map, not a hash map. Both
  costs are measured in `benchmarks/RESULTS.md`.
- The XIL native backend has no optimization pass yet and
  hard-errors on unsupported constructs, naming the construct.
- The language server uses full document sync; hover and
  go-to-definition resolve declarations in the current file.

## [0.1.2] - 2026-12-12

### Added

- The XIL native backend (`--backend=xil-native`) now compiles
  aggregate values: `Vec`/`Map`/`Set` collections with their
  methods, forge values with fields and impl methods, enum
  construction and `probe` payload extraction, and tuples, with
  the same value-copy semantics as the other backends
  (assignment, parameter passing, returns, closure captures and
  container insertion all copy). Structural equality (`==`/`!=`)
  works on aggregates. The native harness covers the aggregate
  surface case by case, each checked against the transpiler oracle.
- Readiness-based async IO in the `net` module:
  `tcp_set_nonblocking`/`tcp_wait`, the listener twins
  `tcp_listener_set_nonblocking`/`tcp_listener_wait`, and
  `udp_set_nonblocking`/`udp_wait`. A nonblocking accept,
  receive or send that would block reports `Err(timed_out)`
  instead of waiting, so a single task can multiplex sockets
  by polling readiness; the thread-per-connection model is
  unchanged.
- Borrow checking now sees place paths and loops: passing the
  same field or element (`h.c`, `v[0]`) to both a `ref` and a
  `mut_ref` parameter of one call is `error[XP3002]`, and
  moving a value declared outside a loop to an `own` parameter
  inside the loop is the new `error[XP3004]` (with
  `--explain XP3004`), since the move would repeat every
  iteration.
- The native backend now frees aggregate values
  deterministically: a slot the frame uniquely owns (a binding,
  a non-`self` parameter, a call/probe result) is deep-freed
  with the new runtime `xprt_agg_free` — the exact inverse of
  the descriptor clone — when it is overwritten and before
  return. Aliasing shapes (field/index reads, method `self`,
  container `get` results, closure captures) are never freed
  by the frame, so there is no double-free path; the honest
  remainder is that field/global/capture overwrites and
  container `clear`/`remove` still leak the displaced value.
  Verified by an ASan/UBSan/LeakSanitizer C-level runtime test
  (`make check-xprt`) and a native harness churn case.
- Returning a `ref`/`mut_ref` to a local value (or a field or
  element of one, or a spawn temporary) is the new
  `error[XP3005]` with `--explain XP3005`: the borrow would
  dangle when the pulse returns (it previously reached the
  transpiler as a C++ reference to a dead local). Returning a
  ref to a parameter or a global remains fine. This is one
  teaching check, not a lifetime system — refs forwarded
  through other calls are not tracked yet.
- Echoes in the `task` module — named for how the result
  echoes back when the pulse finishes: `echo_spawn` /
  `echo_spawn_cancellable` return an `Echo` handle with
  `echo_poll`, `echo_wait` (safe to wait twice or from
  several tasks) and cooperative cancellation
  (`echo_cancel` + `echo_cancelled(token)` inside the
  work), plus `echo_free`. An Echo is an OS thread plus
  shared atomic state — there is still no event loop, no
  async I/O and no timeout wait, and cancellation cannot
  preempt running code or interrupt a blocking call.
  Identical output on the transpiler, XIL and native backends
  (golden `tests/golden/task/task_echo.xp`, native case 36).
- The XIL native backend now emits AArch64 objects at parity
  with x86_64 (`--backend=xil-native
  --target=aarch64-linux-gnu`): scalars, str, aggregates
  (`Vec`/`Map`/`Set`, forge, enum `probe`, tuples), closures,
  `ref`/`mut_ref` parameters, `flux` and other globals,
  control flow, calls and `beam`, as real ELF64 relocatables
  (EM_AARCH64, AAPCS64 calling convention, R_AARCH64
  relocations) reusing the same descriptor clone/eq/free
  runtime as x86_64. The AArch64 harness
  (`make check-aarch64`) runs the full 42-case native list:
  object/disassembly/link and encoding-regression checks on
  any host, and build-and-run execution against the transpiler
  oracle on a real AArch64 host (the Linux ARM64 CI job).
  Cross-linking from another host uses
  `$XPHAGE_CROSS_CC`/`$XPHAGE_CROSS_XPRT` or an
  `aarch64-linux-gnu-*` driver, and `--emit=obj` takes the
  object alone.
- New `regex` standard-library module (`~link "regex"`),
  written in XPhage: a Thompson NFA engine (Pike VM
  simulation) with linear-time matching and no catastrophic
  backtracking, identical on every backend including
  xil-native. `regex_compile`/`regex_compile_flags` (flags
  `i`/`m`/`s`) return `Result<Regex, str>`; `regex_find`,
  `regex_find_all`, `regex_replace_all` (`$0`..`$9`, `$$`),
  `regex_split` and `regex_escape` cover the usual surface,
  with capture groups, character classes (including POSIX
  `[:alpha:]`), alternation and greedy/lazy quantifiers.
  Backreferences and lookahead are compile errors naming the
  construct — the stated price of the linear-time guarantee.
  Byte-oriented indices; ASCII classes and case folding.
  Golden-checked against Python's `re` for the shared subset.
- New `datetime` standard-library module
  (`~link "datetime"`), written in XPhage over the `os` clock:
  UTC `DateTime`/`Duration`, validated construction
  (2023-02-29 is an error, never a rollover), ISO 8601
  parsing and formatting with fixed UTC offsets,
  strftime-style `datetime_format`, weekday/day-of-year, and
  duration arithmetic/formatting. There is no timezone
  database and no local-time guessing; offsets are explicit.
  Golden-checked against Python's `datetime` (UTC).

### Fixed

- Beaming an aggregate (`beam v` where `v` is a `Vec`, `Map`,
  `Set`, forge, enum or tuple) is now the compile-time
  diagnostic `error[XP2073]` with a help line on every
  backend, instead of a raw C++ compiler error from the
  transpiler.
- `Vec.first()` and `Vec.last()` now work on the transpiler
  and XIL backends (they previously leaked a raw C++ error);
  an empty Vec panics with a named message, matching the
  native backend.
- The native backend no longer extracts an enum payload
  before checking the variant tag, which could clone a
  different variant's payload as the wrong type (for example
  probing `Result<Listener, MyErr>` for `Err` first).
- Three more raw backend failures are now named diagnostics
  with `--explain` entries on every backend: an unsupported
  Map key / Set element type (float, or a `Vec`/`Map`/`Set`
  container key, which previously hashed by pointer on the
  LLVM/native tables while the C++ backends compared by
  content) is `error[XP2074]`; a tuple index out of range
  (`t.5` on a 2-tuple, previously a raw C++ `tuple_element`
  error) is `error[XP2075]`; and a closure shape that cannot
  cross an `extern "C"` boundary (only a `pulse() -> int`
  parameter crosses, as a task box) is `error[XP2076]`,
  reported at the declaration.
- The XIL backend now stores a `ref T` call result in a value
  register instead of declaring it `const T&`, which made
  binding a ref-returning pulse's result a raw C++ error.
- The native backend now aliases `ref`/`mut_ref` parameters to
  the caller's storage on every type (scalar, `str`, closure,
  aggregate): mutation through a `mut_ref` parameter reaches
  the caller, as on the other backends. It previously cloned
  aggregate parameters and copied scalars, so a parser state
  forge passed by `mut_ref` never advanced for its caller
  (the `json` module could not parse natively).
- `flux` module-level mutable state now compiles on the native
  backend (int/str/u64 globals with initialisers, mutated from
  any pulse); `emit`/`absorb` remain hard errors there.
- The native standard-library surface is complete: every
  `tests/golden/stdlib` program builds and runs natively with
  output matching its expected file or the transpiler oracle
  (error-expected programs fail with their named diagnostic).
  Fixes behind this: the `?` operator now extracts its payload
  natively (it silently yielded 0); a parameter named `err` no
  longer collides with an IR lowering placeholder; `Map.set`
  retains/clones its key as well as its value (a `keys()` vec
  could double-release str keys); field-reference slots are
  classified before emission, so a return reached through a
  loop back edge no longer releases a field address as a
  `str`; and `result_map`/`result_map_err`/`result_and_then`/
  `result_or_else` no longer carry an unreachable
  `cast(0, E)`/`cast(0, T)` default (not a value for `str`).
  The native harness grows to 43 checks (42 cases plus the
  unsupported-construct hard error).
- `ref`/`mut_ref` aliasing is now correct on every backend
  and argument shape: LLVM previously copied scalar/`str`/
  handle `mut_ref` parameters (mutations never reached the
  caller), XIL bound field arguments (`f(p.v)`) to a copy of
  the field, and closure `mut_ref` parameters were by-value
  on XIL and xil-native. A mutating collection method through
  a `ref` field (`p.v.push(x)` where `p: ref P`) is now
  `error[XP3003]` instead of a raw C++ const error.


## [0.1.1] - 2026-12-12

This release builds on v0.1.0, the first stable release, with
the language's biggest gap closed — closures and function
values — a new native codegen backend that needs neither LLVM
nor a C++ compiler for the programs it supports, a real `crypt`
module, OS-thread concurrency (`task`), a basic graphics
binding (`gfx`), stronger memory-safety checking, and
diagnostics that teach. The honest limits are stated under
Known gaps; nothing below is claimed beyond what the test
suites verify.

### Added

- **Closures and function values.** Lambda expressions
  (`|x: int| x * 2`, `|| -> int { ... }`) and named pulses are
  first-class values of type `pulse(T) -> U`: they can be bound,
  passed to and returned from pulses (including generic pulses),
  stored in `Vec`/`Map`/forge fields/enum payloads, called
  through index/field expressions, and used with the pipeline
  operator. Captures are by value (a snapshot at closure
  creation); a mutated captured `shadow` persists inside the
  closure and is shared between copies of it, without touching
  the outer binding — no dangling references. Identical on the
  transpiler, XIL and LLVM backends (golden `tests/golden/closures/`).
- **XIL native backend (`--backend=xil-native`).** XIL IR lowers
  directly to an x86_64 ELF64 object — no LLVM, no generated
  C++ — and links against `libxprt.a`. It covers scalars,
  strings, control flow, calls/recursion, closures over scalar
  captures, `probe` patterns, `char` methods, chained `str`
  calls and the `crypt` hash surface, verified by a dedicated
  harness (`tests/native/`, 29/29) against the transpiler as
  independent oracle. Unsupported constructs (collections,
  forges/enums as values, non-x86_64-Linux targets) are a hard
  error naming the construct — never a silent fallback to
  another backend.
- **Real `crypt` module** (`~link "crypt"`), written in XPhage
  over OpenSSL's EVP layer loaded at runtime by xprt — never
  hand-rolled, no link-time OpenSSL dependency, and a loud panic
  naming what to install when OpenSSL 3/4 is absent: SHA-256/512
  (SHA-1/MD5 legacy-only), HMAC-SHA256, streamed file SHA-256,
  AES-256-GCM, RSA 2048–8192 (OAEP-SHA256 encryption,
  PSS-SHA256 signatures, PEM keys), Ed25519 sign/verify,
  X25519 shared secret, secure random bytes/int/token
  (rejection-sampled, no modulo bias), UUID v4/v7, and
  hex/base64/base64url/base32 encoding. Binary values are hex
  strings; `str` payloads truncate at NUL like `io`/`net`.
  Verified against published hash/HMAC/encoding vectors and
  RFC 8032 / RFC 7748 vectors on all three main backends.
  The old stub's `argon2_*`/`bcrypt_*`/`hash_blake3` were
  removed, not declared (see `library/README.md`).
- **`xphage --explain XPxxxx`** (and `--explain` alone to list
  codes): long-form, `rustc --explain`-style explanations —
  what the error means, a minimal example, and the fix — for
  the diagnostic codes, including the new ownership codes
  XP3001–XP3003.
- **Memory-safety checking, medium curve preserved.** Passing a
  value to an `own` parameter now moves it: using it afterwards
  is error XP3001 with a teaching help line. Borrowing the same
  variable twice in one call with a `mut_ref`/`own` borrow is
  XP3002; mutating through a read-only `ref` parameter (directly,
  through a field, or through a `Vec` method) is XP3003.
  Scalars copy and never move. Container bindings have value
  semantics on every backend (no aliasing surprises), and
  runtime boxes are freed deterministically rather than leaked.
  This is a step toward Rust-level guarantees, not a claim of
  parity: there is no lifetime/aliasing proof yet.
- **Diagnostics coverage.** Parser and codegen failures that
  used to surface as raw or silent errors now carry
  `error[XPxxxx]` codes with spans, carets and help lines;
  silent failures became hard errors (including `=>` probe arms,
  which now work or are rejected loudly, never dropped).
- **Concurrency: the `task` module** (`~link "task"`), OS-thread
  tasks built on closures — `task_spawn(f: pulse() -> int)` /
  `task_join`, bounded int channels (`task_channel`/`task_send`/
  `task_recv` -> `Option`/`task_close`, backpressure included),
  an atomic int (`task_atomic`/`get`/`set`/`add`/`swap`/`cas`),
  a closure-guarded mutex (`task_mutex`/`task_with_lock`, the
  unlock cannot be forgotten), `task_map_int`, `task_current_id`
  and `task_yield`. Written in XPhage over `xprt_task_*`
  primitives (pthread on POSIX, Win32 CreateThread/SRWLOCK/
  condition variables on Windows — no winpthread dependency);
  identical on the transpiler, XIL and LLVM backends and on
  xil-native for the scalar surface (golden `tests/golden/task/`,
  native case `24_task`). Handles are generation-checked:
  double-join, self-join, send-after-close, recursive lock and
  use-after-free panic by name. This is threads, not async/await:
  no event loop, echos, cancellation or async I/O (see Known
  gaps). Runtime thread-safety that came with it: string and
  closure-environment refcounts are atomic, the io/os/net/crypt
  result slots are per-task (thread-local), and OpenSSL loading
  is once-only under a lock, so concurrent stdlib calls do not
  corrupt each other.
- **Graphics: the `gfx` module** (`~link "gfx"`), a window +
  basic 2D/3D drawing binding over SDL2 and OpenGL loaded at
  runtime by xprt (the OpenSSL pattern — no link-time
  dependency; without SDL2, `gfx_available()` is false and
  `gfx_last_error()` names what to install): packed-int colors,
  `gfx_open`/`gfx_poll`/`gfx_close`, clear/rect/line/point/
  circle/present with pixel readback, keyboard/mouse state,
  `gfx_open_3d` with immediate-mode colored GL triangles, and
  perspective-projection helpers. Golden tests draw headlessly
  through SDL's dummy video driver and assert exact pixels where
  SDL2 is present (honest absent path where it is not); the GL
  triangle is verified under Xvfb. Not an engine and not Fusion
  UI: one window, main task only, no text/images/audio/shaders
  yet.
- **Vulkan in `gfx`** (`gfx_vk_*`): the Vulkan loader
  (`libvulkan.so.1` / `vulkan-1.dll` / MoltenVK) is loaded at
  runtime like SDL2 — no link-time dependency, and a missing
  loader or driver/ICD is a clear `gfx_vk_init() == false` plus
  a named `gfx_vk_last_error()`, never a crash. Honest subset:
  instance creation, physical-device enumeration
  (`gfx_vk_device_count`/`_name`/`_type`, `gfx_vk_api_version`),
  and a compute buffer (`gfx_vk_buffer_new`/`_set`/`_get`) whose
  elements are multiplied on-device by an embedded SPIR-V shader
  (`gfx_vk_compute_mul`). No swapchain/rendering or custom
  shaders yet. Verified headlessly against SwiftShader locally
  (exact compute results) and in CI against lavapipe software
  Vulkan; the golden check accepts the honest absent path where
  no driver exists.
- **Android cross-compile CI job**: xprt and a hello program
  using it are built for `aarch64-linux-android24` with the
  runner's Android NDK clang and verified to be an ARM64 Android
  ELF. Cross-compilation only — no emulator/device execution,
  and the compiler itself is not built for Android.
- **Binary-safe networking + URL/redirect/concurrent server.**
  `net` payloads are no longer truncated at NUL bytes: sends pass
  explicit lengths to the runtime and receives reconstruct the
  exact bytes, so binary data round-trips whole over TCP, UDP,
  TLS and HTTP bodies (build payloads with the new
  `str_from_byte` in `string`; inspect with `.len()`/`.byte_at`).
  The LLVM runtime's `str` slice/trim/case/replace are likewise
  length-aware now. New in `net`: `url_parse` (http/https,
  IPv6 hosts, fragments stripped), `http_get_url` /
  `https_get_url`, `http_request_follow` (301/302/303/307/308,
  absolute or relative `Location`, caller-set limit), and
  `http_server_serve_concurrent` (one OS task per exchange,
  bounded serve loop). Golden `tests/golden/stdlib/net_binary.xp`
  verifies all of it identically on the transpiler, XIL and LLVM
  backends. Still not here: WebSocket, cookies, keep-alive /
  connection reuse, and async I/O.
- **FFI fix + verified status:** the LLVM backend now forwards
  `-L`/`-l` user-library flags like the other backends (an
  `extern "C"` call into a user library previously failed to
  link only on LLVM). The verified extern-"C" matrix — what
  works on transpiler/XIL/LLVM/xil-native, including the libc
  name-collision limit on the C++ backends — is documented in
  `library/README.md`.
- **Standard library expansion.** A new `csv` module
  (`~link "csv"`): RFC 4180 parsing to `Result<Vec<Vec<str>>, str>`
  (quoted fields, embedded newlines, doubled quotes; malformed
  input is a named `Err`, never a partial parse), stringifying
  with quoting exactly when required, header records as
  `Vec<Map<str, str>>`, and delimiter variants for TSV/semicolon
  data — written in XPhage, no native code, checked against
  Python's `csv` module. Higher-order helpers now that closures
  are first-class: `vec_map`/`vec_filter`/`vec_fold`/`vec_reduce`/
  `vec_any`/`vec_all`/`vec_find`/`vec_position`/`vec_take`/
  `vec_drop`/`vec_take_while`/`vec_drop_while`/`vec_partition`/
  `vec_zip`/`vec_enumerate`/`vec_sort_by`/`vec_sorted_desc`/
  `vec_min_by`/`vec_max_by`/`vec_chunk`/`vec_flatten`/
  `vec_flat_map`/`vec_unique`/`vec_binary_search`/
  `map_map_values` in `collections`, and `option_map`/
  `option_and_then`/`option_filter`/`option_or_else`/
  `option_flatten`/`result_map`/`result_map_err`/
  `result_and_then`/`result_or_else` in `core` (when a closure
  changes the element type, annotate its return type and the
  binding). Plus: `str_split_once`/`str_rsplit_once`,
  `str_strip_prefix`/`str_strip_suffix`, `str_common_prefix`,
  `str_capitalize`, `str_url_encode`/`str_url_decode`,
  radix parse/format (bases 2-36) and `str_levenshtein` in
  `string`; `path_is_absolute`, `path_with_extension`,
  `io_write_lines`, `io_append_line` in `io`;
  `os_is_leap_year`, `os_weekday`/`os_weekday_name`,
  `os_format_duration_ms` in `os`; `json_at_path` and
  `json_merge` in `json`; `float_is_nan`/`float_is_infinite`/
  `float_is_finite`, `hypot`, `math_isqrt` and `gcd_all` in
  `math`. Identical on the transpiler, XIL and LLVM backends
  (golden `tests/golden/stdlib/stdlib_expansion.xp` and
  `csv_basic.xp`, Python-oracle expected output). Regular
  expressions remain a package, not language core, as before.
- **Raw-pointer FFI.** `*mut T` / `*const T` now work in extern
  signatures, locals and returns on every backend (transpiler,
  XIL, LLVM and xil-native): implicit conversion to
  `*mut void`/`*const void` and `*mut T` to `*const T`,
  explicit `cast` between pointers and integers and between
  pointer types, pointer comparison, `&variable` address-of for
  out-parameters (`sqlite3_open(name, &db)`), and `*p`
  dereference for reading a typed pointer. The unsafe edges are
  hard errors, never silent: pointer arithmetic and
  pointer-to-float/str/bool casts are XP2064 (offset through an
  explicit integer cast), dropping const or typing a `void*`
  needs a cast, and address-of takes a plain variable only.
  This fixes three backend bugs the work exposed: XIL spliced
  the XPhage pointer spelling into generated C++ (extern pointer
  signatures did not compile there at all), LLVM cast
  pointer-to-int emitted an invalid bitcast and segfaulted, and
  LLVM `p == q` on raw pointers was emitted as a string content
  compare over foreign memory. Golden
  `tests/golden/numeric/ffi_pointers.xp` (libc
  malloc/memset/memcpy/memcmp) plus native case
  `26_extern_pointers` verify identical behaviour everywhere.
  Still not here: assignment through a dereference,
  address-of fields/indices/temporaries, structs by value in
  extern signatures, and any lifetime tracking — a raw pointer
  is as unsafe as in C.
- **`pulse() -> int` closures cross `extern "C"`** as a refcounted
  box `{ fn(env) -> int, env }` — the C ABI the task primitives
  are built on, available to user FFI too. Every other closure
  shape in an extern signature remains a hard compile-time error
  on every backend, now naming the shape that does cross.

### Fixed

- XIL backend: top-level statements separated by a pulse
  declaration (`beam "hi"`, a `pulse` definition, then more
  statements) lowered to two functions both named `main`, and
  the generated C++ did not compile. They now form one implicit
  main, matching the transpiler and LLVM backends.
- Transpiler backend: chained `Map.get` on a temporary receiver
  (`rows.get(0).get(key)`) silently returned a wrong value — the
  generated C++ took an iterator from one temporary map and
  compared it with another temporary's `end()`. The receiver is
  now bound once in both transpiler emission paths; XIL and LLVM
  were already correct.
- LLVM backend printed a spurious module-verify error for
  `pulse main() -> int` despite a correct exit code; the
  generated `main` now returns `i32` properly.
- Bare `return` in `main` behaves identically on every backend
  (exit 0), and statements after a bare `return` are handled
  instead of rejected by the parser.
- Generic `option_unwrap_or` / `result_unwrap_or` now
  instantiate for composite types such as `Json`.
- Stdlib math `abs` no longer collides with macOS libc++
  `std::abs` in generated C++.
- `char`-receiver instance methods, chained method calls on
  call results, `str` method calls on `probe` bindings, the
  LLVM single-expression `probe` arm whose body is a user-pulse
  call, enum/forge `==` on LLVM, f-string `Map` keys and `Set`
  identity now work identically across the transpiler, XIL and
  LLVM backends.

### Changed

- Golden suite grown to **294 / 295 / 294 checks**
  (transpiler / LLVM / XIL), all passing, plus the 32-check
  xil-native harness; `make test` now runs the native harness
  on x86_64 Linux (loudly skipped elsewhere).
- The Docker image ships OpenSSL 3 at runtime so `crypt` and
  TLS work in the container, and its smoke test also exercises
  `--backend=xil-native` on amd64.

### Removed

- **macOS x86_64 (Intel) support dropped.** GitHub's macOS
  Intel runners are heading for retirement and Apple has moved
  on from Intel Macs; keeping the Intel leg cost disproportionate
  build time/compute and ongoing maintenance for a shrinking
  platform, so macOS support now focuses on arm64. No Intel CI
  job and no `x86_64-apple-darwin` release archive from this
  release — five platform archives (Linux x86_64/ARM64, macOS
  arm64, Windows x86_64/ARM64). `install.sh` refuses Intel Macs
  with a clear message. (The v0.1.0 Intel archive remains
  available in that release; Intel users can also build from
  source.)

### Known gaps

- **xil-native is x86_64 Linux (ELF64) only** and supports a
  subset of the language (see Added): collections, forge/enum
  values and most of the stdlib are hard errors there today —
  use `--backend=xil` or `--backend=llvm` for those programs.
  ARM64 native codegen is echo work.
- **`ai` and `solver` remain declared-only stubs** (calling one
  is a compile-time error, XP2072 for `ai`); `crypt` is the
  module that became real in this release. PhageUI (`.xui`)
  remains roadmap.
- **No async/await runtime or borrow-checker/lifetime proof
  yet** (concurrency is OS threads via `task`, see Added);
  ownership checking covers moves and the borrow rules above,
  not full aliasing analysis.
- **Registry signing is not in this compiler release's
  ecosystem yet:** the Ed25519 primitive ships in `crypt`;
  XPM/Spore signing that builds on it follows after this
  release (see RELEASING.md, release order), and existing
  packages are re-signed at their next versions.
- Password hashing (`argon2`/`bcrypt`) and BLAKE3 are not in
  `crypt` (not in OpenSSL's EVP surface); they belong in a
  package with a dedicated dependency.
- Concurrency is OS threads only: no async/await scheduler,
  echos, cancellation, structured concurrency, or async I/O;
  blocking calls block their task's thread. Channels and atomics
  carry `int` only. A panic in any task exits the whole process
  (101); unjoined tasks are terminated unspecifiedly at process
  exit, so join before `main` returns. Shared mutable captures /
  globals are unsynchronized data races unless guarded by a task
  mutex/atomic/channel.
- Graphics is a basic SDL2/OpenGL binding: one window, main task
  only, no text rendering, image loading, audio, or
  matrices/camera/shaders/textures; PhageUI remains roadmap.
  Raw pointers (see Added) carry no lifetime tracking and do
  not support assignment through a dereference or structs by
  value in extern signatures (see the FFI matrix in
  `library/README.md`).

## [0.1.0] - 2026-12-11

**XPhage v0.1.0 is the first workable, stable release of the XPhage
compiler** — the first version in which the language, all three compiler
backends, the standard library, and the ecosystem tools work together as
one verified whole.

Reaching this milestone required far more than adding features. Behind
this release sits a long programme of bug fixing and architectural
decision-making: silent wrong-answer bugs hunted down backend by
backend, a redesign of how composite values are stored inside
collections, the standard library rewritten module by module in XPhage
itself, declared-only functions that did not actually work removed
honestly instead of shipped, and every behaviour checked against
independently computed expected values. That work cannot be fully
described in a single changelog, and this document does not try. What
follows describes only what **this version** is: its features, and —
just as plainly — its gaps.

Version numbers that appeared in earlier project documents (the 1.x–4.x
labels) were internal stub milestones from before the compiler was
stable. They were never shipped releases. v0.1.0 is where XPhage
actually begins.

### Added

#### The compiler

- **One binary, three backends.** A single `xphage` executable contains
  a C++17 transpiler backend (the default), a native **LLVM** backend,
  and the **XIL** IR backend, selected with `--backend=`. The same
  program produces the same observable behaviour on all three — this is
  enforced by a golden test suite of **208 / 209 / 208 checks**
  (transpiler / LLVM / XIL) that must pass in full on every change.
  The LLVM backend builds against a range of LLVM versions through
  version guards, and is verified on both **LLVM 18.1.3** and the
  latest **LLVM 23.1.7**.
- **Two file architectures, by design.** Single-file `.xp` programs are
  the beginner on-ramp. The tri-modular architecture — `.xh` (Logic),
  `.xui` (UI), `.xp0` (Engine) — is there as projects grow, with
  AST-based sibling discovery, layer validation warnings, and a `split`
  command that separates a `.xp` file into its layers.
- **Static typing with generics.** Typed `Vec<T>`, `Map<K, V>`, `Set<T>`,
  `Option<T>`, and `Result<T, E>`; generic pulses and forges;
  monomorphisation across all backends.
- **The language core:** `atom` / `shadow` / `const` bindings, `forge`
  structs, `nexus` traits with `impl`, enums with payloads, `probe` /
  `diverge` pattern matching, ownership parameters (`own` / `ref` /
  `mut_ref`), the `?` error-propagation operator, f-strings, the
  pipeline operator, `flux` / `emit` / `absorb` events, sized numeric
  types, and `extern "C"` FFI.
- **Composite values are first-class.** Forges, enums, and nested
  collections can be stored in, retrieved from, mutated inside, and
  passed through collections with value semantics — identically on all
  three backends. (This was an architectural change, not a patch: the
  old one-machine-word-per-element storage limit is gone.)
- **Honest failure.** Unsupported behaviour is a hard compile-time
  error, never a silent `0` or empty string. Runtime bounds violations
  panic with the same message and exit code on every backend.
- **CLI:** compile-and-run, `build` (with `-O` levels and `-o`),
  `split`, `repl`, `--emit=`, `--backend=`, `--libs`, `--version`.

#### The standard library

The standard library was expanded and rewritten for this release.
Implemented modules are written in XPhage itself and verified on all
three backends:

- **`core`** — ordering and comparison, `Cmp` / `Default` / `Clone` /
  `Display` / `Debug` nexuses, checked arithmetic returning `Option`,
  formatting helpers.
- **`string`** — the full string API.
- **`math`** — libm-backed functions, helpers (clamp, lerp, gcd/lcm,
  bit operations, vec2/vec3), `Vec<float>` statistics returning
  `Option`, and an explicit-state seeded RNG.
- **`io`** — file and console I/O returning `Result<T, IoError>` with
  typed error kinds, instead of silent failures.
- **`os`** — environment, paths, process execution (`os_exec`), and
  command-line arguments (`os_args`).
- **`collections`** — typed map/set operations with sorted variants;
  missing-key access returns `Option` through the module API.
- **`json`** — a complete JSON parser and deterministic serializer:
  `Result<Json, JsonError>` with byte-position errors, sorted keys,
  native `Vec<Json>` / `Map<str, Json>` representation.
- **`net`** — TCP client and server, UDP, a full HTTP client
  (GET/POST/PUT/DELETE/PATCH, custom headers, request bodies,
  chunked response decoding) and a blocking HTTP server
  (`http_server_listen` / `http_server_accept` / `http_respond*`,
  query + header helpers), built on the TCP layer in pure XPhage,
  with typed connection errors
  (refused / timed out / host not found / closed / TLS error).
  TLS/HTTPS is provided by OpenSSL loaded at runtime (never
  hand-rolled crypto): `https_get` / `https_post` /
  `https_request_full` with certificate verification on by
  default (system CAs, SNI, hostname check), an explicitly named
  insecure opt-in, and `https_server_accept` for TLS servers.
  Windows archives bundle the OpenSSL DLLs; Linux uses the system
  OpenSSL 3/4, macOS expects Homebrew `openssl@3`/`openssl@4`.

#### The ecosystem

The tools around the language ship with this release, each in its own
repository — and each **written in XPhage itself**, which is the
strongest proof the language is workable:

- **XPM** — the package manager: `new`, `build`, `run`, `check`, `add`,
  `remove`, `list`, `lock`, `publish`. Lockfiles pin exact commits and
  SHA-256 tree checksums; transitive dependencies resolve.
- **Spore** — the package registry: a sparse TOML index with a strict
  validator, CI validation with auto-merge for index-only pull
  requests, and a static package site.
- **xforge** — the toolchain manager: rustup-style
  `install` / `use` / `list` / `remove` / `doctor`, with per-project
  version pinning via `.xphage-version`.

#### Distribution

- **Multiplatform release archives** built by GitHub Actions on free
  runners for Linux x86_64, Linux ARM64 (Googlebook and ARM Linux),
  macOS arm64, macOS x86_64, Windows x86_64, and Windows ARM64,
  published as GitHub Releases with SHA-256 checksums.
- Each archive is self-contained: the compiler binary (all backends
  where LLVM is available for the platform), the standard library
  source, and the platform runtime library binary. The Windows
  archives (`x86_64-pc-windows-gnu`, UCRT64/GCC via MSYS2, and
  `aarch64-pc-windows-gnullvm`, CLANGARM64 clang/libc++ via MSYS2)
  also bundle the runtime DLLs the compiler needs, so they run
  with no MSYS2 installed.
- A rustup-style **install script** detects your platform, verifies the
  checksum, and installs into the xforge layout. Building from source
  remains fully supported.
- Produced programs require a system C++ compiler/linker, stated
  plainly in the release documentation.
- **Licensing**: XPhage and the ecosystem tools are AGPL-3.0, with a
  runtime library exception — programs you compile with XPhage may be
  distributed under terms of your choice. Spore index metadata is CC0.

### Known gaps

These are real limitations of this version, documented rather than
hidden:

- **No closures or function values yet** — and therefore no callbacks,
  threads, signals, or event handlers that need them. No concurrency.
- **Networking is blocking:** no async I/O; the HTTP/HTTPS server
  handles one connection at a time. TLS needs an OpenSSL library
  present at runtime (bundled on Windows). Strings truncate at NUL
  bytes. (Sockets themselves are cross-platform: POSIX on
  Linux/macOS, Winsock2 on Windows.)
- **`crypt`, `ai`, and `solver` are declared-only stubs.** They are
  labelled as such everywhere (`--libs` included) and are not usable
  in this release. Package signatures (Ed25519) are likewise not yet
  implemented; checksums and commit pins are the enforced integrity.
- **PhageUI is not built yet.** The `.xui` layer is real in the
  compiler today; the GPU UI framework that fills it is roadmap.
- **Smaller known issues:** instance methods on a `char` receiver do
  not compile; chained method calls on call results must be split
  through a variable; user-level `==` / `!=` on enum/forge values
  crashes LLVM code generation; a signature-only declaration in `.xh`
  with its body in `.xp0` is a duplicate-definition error (`.xh`
  carries full definitions in this version).
- **Platform verification:** Linux x86_64 is verified first-hand,
  including the full golden suite. Linux ARM64, macOS and Windows
  builds are produced by CI; the macOS x86_64 archive contains the transpiler and
  XIL backends only, and Windows program linking is not yet verified
  end-to-end.

#### What this release is for

v0.1.0 is ready for CLI tools, scripts, data processing, and offline
utilities — the workloads the ecosystem tools themselves are built
from. It is a stable core with an early ecosystem: small, honest, and
verified. Everything beyond that is roadmap, and the roadmap starts
from solid ground.

*From Silicon to the Stars.*

<!--
## [X.Y.Z] - YYYY-MM-DD

### Added
### Changed
### Fixed
### Removed
### Security
-->
