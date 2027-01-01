# XPhage Language Reference

Status: v0.3.4. This reference lists only what the current
compiler implements and the golden suite (`tests/golden/`) tests. Anything
not listed here is not part of the working language today.

## Keywords and constructs

| Keyword | Syntax | Description |
|---------|--------|-------------|
| `pulse` | `pulse name(args) -> T { ... }` | Declare a function |
| `atom` | `atom id: T = value` | Immutable binding |
| `shadow` | `shadow id: T = value` | Mutable binding |
| `flux` | `flux id: T = value` | Module-level mutable state (the only kind) |
| `global` | `global id = "text"` | Module-level string constant |
| `const` | `const id: T = value` | Constant |
| `forge` | `forge Name { field: T ... }` | Struct type (fields separated by whitespace/newlines, not commas) |
| `nexus` | `nexus Name { method() -> T ... }` | Trait; methods may have default bodies |
| `impl` | `impl Nexus for Type { ... }` | Implement a nexus (also for primitive types); methods are written without `pulse`, `self` is implicit |
| `enum` | `enum Name { A  B(T)  C(T, U) }` | Enumerated type with payload variants |
| `spawn` | `spawn Type { field: value }` | Construct a forge (or builtin container) value |
| `probe` / `diverge` | `probe expr { diverge Pattern -> ... }` | Pattern matching |
| `beam` | `beam expr` | Print a value to stdout |
| `~link` | `~link "<module>"` | Import a standard library module (see below) |
| `extern` | `extern "C" { pulse f(...) -> T }` | Declare a C-ABI function (FFI) |
| `cast` | `cast(x, T)` | Explicit conversion (rules in `docs/NUMERIC_TYPES.md`) |
| `sizeof` | `sizeof(T)` | Size of a type in bytes |
| `proc` | `proc "cmd"` | Run a shell command, capture its stdout as `str` |
| `env` | `env.NAME` | Read an environment variable |
| `bypass` | `bypass "cmd"` | Run a shell command (`std::system`) |
| `chronos` | `chronos ms` | Sleep for milliseconds |
| `emit` / `absorb` | `emit "name" {}` / `absorb "name" { ... }` | Event bus (golden-tested in `tests/golden/events/`) |
| `own` / `ref` / `mut_ref` | `param: mut_ref T` | Ownership qualifiers on parameters |
| `capsule` | `capsule request { ... }` | Lexical arena region (Lysogen Phase 2) |
| `vortex` / `finally` | `vortex { ... } finally { ... }` | Cleanup block that runs on every exit path — fallthrough, `return`, `break`, `continue`, `?` — on every backend; the return value is computed before it runs, and a transfer escaping it is XP2079. `panic` exits the process and does not run it. An optional `catch (e) { ... }` may sit between the two blocks, but catch is transpiler-only today (it catches C++ exceptions; every other backend rejects it loudly with XP2080 instead of dropping it). `quantum` is likewise transpiler-only (XP2080 elsewhere, never run inline), and `yield` is rejected on every backend (XP2080) until generator lowering lands |
| `?` | `expr?` | Propagate `Err`/`None` from a `Result`/`Option`-returning pulse |
| `\|>` | `x \|> f \|> g` | Pipeline: `g(f(x))` |
| lambda | `\|x: int\| x * 2`, `\|\| -> int { ... }` | Closure value of type `pulse(int) -> int`; captures by value (snapshot; mutated captured `shadow` persists inside the closure, shared between copies) |
| function type | `pulse(int) -> int` | Type of a closure / named pulse value: bindable, passable, returnable, storable in `Vec`/`Map`/forge fields/enum payloads |

Not working today (they appeared in older documents): **`yield`**
(generators; emits unsupported
code), **`quantum`** (threads), **`ether`**, **`synapse`**,
**`matrix`**, **`fusion`** (PhageUI is an unimplemented roadmap package),
and **`scan`** as a statement (console input is `io`'s `input()`).

## Data types

- `int` (64-bit, = `i64`), `float` (64-bit, = `f64`), `bool`, `str`
  (UTF-8), `char` (Unicode scalar value), `void`
- Sized numerics: `i8 i16 i32 i64 isize`, `u8 u16 u32 u64 usize`, `f32 f64`;
  `byte` = `u8`. Full rules: `docs/NUMERIC_TYPES.md`
- Builtin containers: `Vec<T>`, `Map<K, V>`, `Set<T>` (methods and
  contracts in `library/README.md`, `collections` row)
- Generic enums from `core`: `Option<T>`, `Result<T, E>`

Bindings: `atom` is immutable, `shadow` is mutable, `flux` is module-level
mutable state, `global` is a module-level string constant. (Older documents
described `atom`/`shadow` as "stack-like/heap-like" and `global` as a
general registry variable; neither is accurate.)

## Standard library imports

The only import form is `~link "<module>"` with one of the 31 module
names. There are no path-style imports: `~link io/file`, `~link core/types`,
`~link net/http` and similar do not exist and never did in the working
compiler.

```xphage
~link "core"         // Option/Result, cmp, Default/Clone, fmt (XPhage source)
~link "string"       // str_* helpers (XPhage source)
~link "math"         // libm + helpers (XPhage source)
~link "io"           // files/console/paths, Result<_, IoError> (XPhage source)
~link "os"           // platform/process/env/UTC time (XPhage source)
~link "collections"  // typed helpers over Vec/Map/Set (XPhage source)
~link "json"         // JSON parse/serialize, Result<Json, JsonError> (XPhage source)
~link "net"          // TCP/UDP, HTTP client+server, TLS (XPhage source)
~link "crypt"        // hashing/HMAC/AES-GCM/RSA/Ed25519/X25519/random/UUID/encoding (XPhage source over runtime-loaded OpenSSL)
~link "task"         // OS-thread tasks/channels/atomic/mutex (XPhage source; threads, not async/await)
~link "gfx"          // window + 2D/GL drawing, Vulkan enumeration/compute/offscreen rendering with custom SPIR-V shaders (XPhage source over runtime-loaded SDL2/OpenGL/Vulkan; no window swapchain yet)
~link "agent"        // capability-scoped tools, budgets, traces
~link "algo"         // graph/search algorithms
~link "bytes"        // byte buffers, LEB128, CRC32/FNV
~link "clock"        // monotonic/wall clock helpers
~link "csv"          // CSV parse/serialize
~link "datetime"     // date/time arithmetic
~link "diagnostics"  // structured diagnostic values
~link "ffi"          // stored-callback lifetime guards
~link "filelock"     // advisory file locking
~link "glob"         // glob matching
~link "mmap"         // memory-mapped files
~link "proptest"     // property-based testing with shrinking
~link "regex"        // regular expressions
~link "semver"       // semantic-version parsing/comparison
~link "signal"       // OS signal handling
~link "toml"         // TOML parse/serialize
~link "world"        // World<T>/Handle<T> slot tables
~link "ai"           // DECLARED ONLY — no implementation yet (XP2072)
~link "solver"       // DECLARED ONLY — placeholder
```

Full measured status per module: `library/README.md`.

## Example program

```xphage
~link "core"
~link "io"

pulse greet(name: str) -> str {
    return f"Hello, {name}!"
}

pulse main() {
    beam greet("World")
    probe io_read("notes.txt") {
        diverge Result.Ok(text) -> beam text
        diverge Result.Err(e) -> beam f"err {e.kind}: {e.message}"
    }
}
```

## Backends, ownership checks, diagnostics

- Backends: transpiler (default), `--backend=xil`,
  `--backend=llvm`, and `--backend=lysogen` (XIL IR →
  x86_64/AArch64 ELF64 directly, no LLVM/C++; Linux, full
  language and standard-library surface, unsupported constructs
  are a hard error naming the construct — never a silent
  fallback).
- Ownership (Lysogen Memory Model, Phase 1 — Proof Foundation:
  alias/provenance/escape analysis and per-pulse summaries,
  no new syntax, no lifetime annotations): `own` moves at a
  parameter, binding, field, enum payload or element sink
  (use-after-move is XP3001, including partial field/element
  moves; other fields stay usable and a fresh assignment
  reinitialises the place). The qualifier lattice only
  downgrades (`own`/`mut_ref` to `ref`); `ref` to `mut_ref` is
  XP3003 (call argument, binding, assignment, return, mutating
  method on a `ref` receiver, index element as `mut_ref`) and
  `ref`/`mut_ref` to `own` is XP3006. A double mutable borrow
  in one call is XP3002 (including through a borrow binding and
  a receiver aliased by an argument), moving a loop-external
  value in a loop or `while` condition is XP3004, returning a
  borrow of a local/temporary is XP3005 (summary-precise:
  return sources name the exact parameter/self/global/local),
  moving a borrowed value (including a local `ref`/`mut_ref`
  binding, `probe` payload or `for` element) into `own` is
  XP3006, and storing a borrow is XP3007: `ref`/`mut_ref` are
  boundary/binding qualifiers only, so forge fields, enum
  payloads, globals, generic arguments and tuple elements
  cannot hold them (`own` storage and function types
  taking/returning `ref` remain allowed). Mutating/moving a
  container while iterating it (including Map
  `keys()`/`values()`) and using a borrow after its origin
  moved are XP3008. A local `ref`/`mut_ref` binding is a
  loan over its origin place set, live until its last use on
  each path (Polonius-style loan liveness, branch joins and
  loop fixpoints, conditional origins from summary return
  sources); mutating/reassigning the origin while the loan
  is live afterwards, or mutating through a local `mut_ref`
  loan (a snapshot, so the write would be lost), is XP3020
  (a straight-line `mut_ref` loan reassignment issues a
  fresh loan judged against the new origin only; a
  branch/loop reassignment joins as the union of old and
  new origins, both judged at the join);
  a lambda body is its own liveness region (loans declared
  inside it are judged at mutation points inside it, while
  mutating a captured snapshot does not invalidate an outer
  loan). A local loan flowing into a placeholder origin
  (parameter, `self`, borrow return) is XP3021 (illegal
  subset).
  `for` over a Map/Set/`str`/scalar is
  XP2078 (use `keys()`/`values()`/`to_vec()`/a range).
  Closures capture by snapshot, including `ref`/`mut_ref`
  parameters. Scalars copy and never move. This is not yet a
  lifetime/aliasing proof, and Echo thread-sharing is recorded
  in summaries but not yet checked.
- Capsules (Lysogen Phase 2 — Capsule Ownership):
  `capsule [name] { ... }` is a lexical arena region.
  Aggregates allocated inside are bulk-released at capsule
  exit (fallthrough, `break`, `continue`, scalar `return`);
  on LLVM/Lysogen they bump-allocate from the runtime arena,
  on transpiler/XIL the scope frees C++ values
  deterministically — identical semantics on every backend.
  An aggregate escaping the capsule is XP3009 (assignment,
  return or yield to outer storage, storing into an outer
  container, a storing callee per its summary, a callee with
  no inferred region summary such as a closure forwarded
  through a parameter, an `extern` argument, `task_spawn`,
  `quantum`/`absorb` inside); scalars, output, compound
  `str` append and outer-region values cross freely.
  Capsules nest. Pulses, let-bound lambda literals (never
  reassigned) and closure-typed fields initialised from a
  lambda literal in a `spawn` (field never reassigned) are
  region-polymorphic by inference
  (per-parameter regions, inferred result region and storing
  effects, no annotation);
  `xphage --allocation-report` prints the inferred region
  signatures plus the escape class (no-escape/capsule/
  caller-escape/global-escape/thread-escape/ffi-escape),
  strategy and capsule region/depth of every aggregate
  binding.
- Generational handles (Lysogen Phase 3, `~link "world"`):
  `World<T>` is a dense slot table and `Handle<T>` a copyable
  (index + generation + world tag) value naming a stored
  object, for graph/scene/entity data that tree ownership
  cannot express. `world_add` returns the handle;
  `world_get` returns `Option<T>` (None for a stale, foreign
  or null handle — a removed slot's generation is bumped, so
  an old handle never reads the slot's new occupant);
  `world_require` panics naming the stale/foreign handle;
  `world_remove` returns the removed value as `Option<T>`;
  `world_set`/`world_update` write through a live handle and
  report `false` otherwise; `world_alive`, `world_len`,
  `world_is_empty`, `world_clear`, `world_handles`,
  `handle_null<T>()`, `handle_is_null`, `handle_eq` complete
  the surface. Values are read by copy. No lifetime
  annotation; identical semantics on every backend (the
  module is XPhage source).
- Trust zones (Lysogen Phase 4 — Tri-Modular Trust Zone):
  each file extension is a capability zone. `.xh` (Logic) and
  `.xui` (UI) are restricted: declaring or calling user
  `extern` pulses is XP3010, `unsafe` blocks and raw pointers
  (`*mut T`/`*const T`, `&x`, `*p`) are XP3011, ambient
  authority (`bypass`/`proc` shell, `env`, `glob`, `ether`)
  is XP3012, top-level execution or a UI declaration in the
  wrong layer is XP3013, and a mutable alias crossing the
  boundary (`mut_ref` returned from Logic/UI, `mut_ref`
  parameter into UI) is XP3014. `.xp0` (Engine) holds the
  full capability — FFI, raw buffers, `unsafe`, platform
  shell — behind safe pulse signatures. Data crosses zones by
  value copy, `own` transfer, immutable `ref` share,
  generational handle, or an Engine-zone FFI capsule; a
  `mut_ref` parameter into Logic is a declared lend and stays
  legal, as does `flux` state in UI. `.xp` (Beginner) keeps
  every capability in one file. Findings are warnings by
  default and silent in `.xp`/`.xp0`, so no existing project
  breaks; `--zone=strict` promotes every finding (including
  `.xp`) to an error, `--zone=off` silences them, and
  `xphage --unsafe-report <files...>` prints the per-file,
  per-zone unsafe surface (extern declarations/calls, unsafe
  blocks, raw pointers, ambient authority, flux, zone-crossing
  calls). Standard-library modules are the trusted
  implementation layer: their extern surface is counted in
  the report, never warned about, and calling a stdlib extern
  API (e.g. math `sqrt`) is ordinary API use. The check is
  syntactic, runs before every backend, and adds no runtime
  cost.
- Layout and check elimination (Lysogen Phase 5): the
  compiler controls physical layout; the programmer writes
  meaning. Native aggregates are one 8-byte word per
  field/payload in declaration order on every backend — fields
  are never reordered, so a forge crossing an `extern`
  boundary keeps a stable C layout (declaration order, C
  alignment/padding) and serialization formats do not drift.
  `Vec<T>` has small-vector inline storage (header + first 8
  elements in one allocation, element stream 16-byte aligned;
  growth moves to its own block, clone is one allocation) and
  `str` keeps its header and inline buffer in one allocation
  (capacity at least 16). `World<T>` is a struct-of-arrays
  slot table (slots/generations/free_list columns).
  `xphage --layout-report <files...>` prints each forge/enum
  layout (bytes, cache lines, per-field offsets and access
  counts), hot/cold split and AoS-to-SoA candidates where the
  program's own accesses prove them, the FFI layout contract
  of extern-crossing forges, and the check-elimination count.
  Bounds checks are eliminated only with proof: a dominating
  guard against `v.len()`, a counted loop, a non-negative
  index, or an earlier checked access of the same pair —
  killed by any intervening call or shrink, so an unproven
  index keeps its panic contract on every backend. Fresh
  single-use aggregate values move instead of cloning on the
  native backend. Overflow wraps for sized integers by
  design, and generation checks stay (no proof removes them
  yet).
- Echo and FFI safety (Lysogen Phase 6): `EchoScope`
  (`~link "task"`) is the structured-concurrency nursery —
  `echo_scope_spawn(scope, work)` adds a cancellable child,
  `echo_scope_join(scope)` waits for every child in spawn
  order, frees each one and returns the results, and
  `echo_scope_cancel_join(scope)` signals cooperative
  cancellation to all children first, then joins and frees
  them deterministically; no child outlives its parent scope.
  The compiler derives a two-bit Send/Sync summary per type
  (fields, elements, generic arguments and closure captures
  recurse; no annotation): a task/Echo child touching a
  mutable global or `flux`, also via a method, is XP3015;
  capturing a non-Send value or a `ref`/`mut_ref` alias is
  XP3016; sharing a non-Sync value (mutated closure
  environment, concurrently invoked work closure mutating a
  capture, closure-typed field) is XP3019. Snapshot captures,
  read-only shared closures, immutable globals/consts,
  channels, atomics, mutexes and generational handles cross
  freely. An `extern` pulse may
  declare its boundary with a contract clause —
  `contract { nonnull(p) length(p, n) owner(caller)
  free(none) thread(safe) callback(scoped) }` (also
  `nullable`, `encoding(utf8|bytes|ascii)`,
  `callback(stored)`) — a malformed contract or a call site
  that provably violates it (literal null into `nonnull`,
  negative length, `thread(main|unsafe)` called from a child
  task) is XP3017, and a pointer/callback extern
  with no contract warns XP3018. `~link "ffi"` provides the
  runtime side: `ffi_callback_new`/`ffi_callback_fn`/
  `ffi_callback_revoke`/`ffi_callback_free` guard a stored
  callback's lifetime (a late call after revoke returns -1
  without touching the work), plus `ffi_require_len` /
  `ffi_require_nonnull_word` wrapper checks.
  `--unsafe-report` counts FFI contracts, uncontracted
  pointer/callback externs and task/Echo spawn sites per
  file and zone. Honest limits: cancellation is cooperative
  (a child must poll its token), a panic in a child still
  exits the process, a closure forwarded through a parameter
  and foreign code behind a contract are trusted boundaries;
  the Send/Sync derivation is structural relative to those
  leaves, not a mechanized proof.
- Formal core and PGO (Lysogen Phase 7): a small formal core
  (`docs/formal-core.md`) defines typing/ownership rules and a
  small-step semantics for `int`/`bool`/`Vec<int>`/`unit`,
  `probe`, `capsule` and `own`/`ref`/`mut_ref` calls;
  `make check-formal` steps generated well-typed programs on
  the abstract machine (progress/preservation invariant after
  every step) and differentially checks every backend against
  it. It is a subset with a proof sketch, not a mechanized
  proof, and no Rust-level proven-safety claim is made.
  Profile-guided optimization: build a training binary with
  `--pgo-generate=<profile>`, run a representative workload
  (the profile is written on exit), then rebuild with
  `--pgo-use=<profile>` for semantics-preserving Vec presize
  (`reserve(avg)` after spawn), hot-first literal probe-arm
  order, and hot-first pulse layout — applied on the shared
  AST, so all backends agree. `--pgo-use=<profile>
  --layout-report` prints the allocation/cache report (hot
  pulses, allocation counters, capsule peak cache lines,
  presize costs). `Vec.reserve(n)` is available directly on
  every backend (exact-fit hint; non-positive or below-length
  is a no-op). Limits: counters count `xprt` allocations
  only, training pays counter overhead, presize needs one
  spawn site, arm reorder is literal-arms only, and a stale
  profile leaves unmatched sites un-guided.
- Diagnostics: `error[XPxxxx]` with span/carets/help;
  `xphage --explain XPxxxx` prints the long-form explanation,
  `xphage --explain` lists the codes.
