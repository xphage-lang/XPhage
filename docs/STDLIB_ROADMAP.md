# XPhage standard library roadmap

> **Status note (v0.1.1):** this roadmap is kept as the
> historical prerequisite record — the tables below describe the
> tree as it was when they were measured, not as it is now. Since
> then, `net`, `crypt`, `task` (OS-thread concurrency) and `gfx`
> (basic SDL2/OpenGL + Vulkan binding) became real modules,
> closures/function values landed, and XPM/Spore/xforge were built
> and released. Current measured status lives in
> `library/README.md`; `ai` and `solver` remain declared-only, and
> there is still no async/await runtime.
>
> Historical measurement at the time of writing: golden suite
> transpiler 171/171, llvm 172/172, xil 171/171 — all green.

## 1. Layering (modelled on Rust's `library/`)

Rust splits its standard library into `core` (no heap, no OS), `alloc` (heap
types) and `std` (OS services), with the OS-specific code isolated in a
platform-abstraction layer under `std/src/sys`. XPhage follows the same split:

| layer | needs | contents |
|---|---|---|
| `core` | nothing | numerics, `char`, `Option`/`Result`, `cmp` (Ordering, min/max), `ops`, `clone`/`default`/`convert`, `fmt` (Display/Debug), `iter`, `str`/`slice`, `hash`, `mem`, `time::Duration`, `panic` |
| `alloc` | allocator | `Vec`, `String`, `Box`, `Rc`/`Arc`, `VecDeque`, `BinaryHeap`, `BTreeMap`/`BTreeSet`, `format` |
| `std` | OS | `HashMap`/`HashSet` (needs OS randomness), `io`, `fs`, `path`, `env`, `process`, `thread`, `sync`, `time::Instant`, `net`, `error::Error`; `sys/` = the only place with `extern "C"` |
| packages (`xpm`) | - | `net` protocols, `crypt`, `ai`, `solver`, regex, json, http, async runtime - kept out of `std`, as Rust keeps them out |

## 2. Production-ready gate (every module)
1. Written in XPhage (no C++ inlined in the transpiler).
2. Value-level golden tests on all three backends.
3. Failure is a `Result`, never a silent empty/false/0.
4. Docs + a runnable example.
5. No string-handle API (`vec_push(v: str, ...)`) left behind.

## 3. Phase 0 - language prerequisites (measured blockers)
| # | item | state |
|---|---|---|
| 0.1 | nexus: contracts, implicit `self`, default methods, `Self`, multi-bound, conformance | **done** (this delivery) |
| 0.2 | receiver-less nexus functions (`Default::default`, `From::from`), `Type::fn()` / `T::fn()` call syntax, explicit type arguments `f<T>()` | **done** |
| 0.3 | impls on primitives (`impl Ord for int`), methods on primitive receivers | **done** (receiver type must be statically known; `int::f()` cannot yet be written directly in source, only reached through `T::f()`) |
| 0.4 | generic nexus (`From<T>`), associated types (`Iterator::Item`) | open |
| 0.5 | numeric types `u8 i32 u64 f32 usize` ..., byte, `char` | **done** (`docs/NUMERIC_TYPES.md`) |
| 0.6 | function values / closures (`\|x\| x * 2` parses; analyzer rejects `x`) | **done** (v0.1.1: `pulse(T) -> U` values, by-value snapshot captures) |
| 0.7 | iterator protocol (`for-in` on Map yields a raw pair; XIL/LLVM lack `for-in` over Vec) | open |
| 0.8 | FFI: C-ABI integer widths, no clash with libc header declarations | **done** for integer/float widths and `str` marshalling; raw pointers done; forge structs by value done for C-representable fields (XP2077 otherwise); libc name collisions fixed on the C++ backends via asm-label aliases (see library/README.md FFI matrix) |
| 0.9 | dynamic dispatch (`dyn`) | open, needs design |
| 0.10 | backend parity: XIL (2 known failures: multi-field variants; several Option/Result instantiations in one program), LLVM Map/Set, forge-payload enums, Vec ownership | **done** (XIL failures fixed; LLVM Map/Set runtime shipped; forge-payload enums work on LLVM; suite fully green on all three backends) |
| 0.11 | `string` module written in XPhage on the `str`/`char` primitives (replaces the C++ prelude and sema whitelist; all backends) | **done** (`library/string/string.xh`, ~416 value-checked cases) |
| 0.12 | `core` (Option/Result, `?`, `panic`) written in XPhage | **done** (`library/core/core.xh`), including `cmp` (Ordering, min/max), `Clone`/`Default`, minimal `fmt` (Display/Debug) and checked numeric helpers (708 oracle cases) |
| 0.13 | known string gaps: no Unicode case/class tables (ASCII only), no regex (moved out of the language core), `str_parse_float` exact only for <=15 digits and |exp| <= 22 | documented in the module header |

## 4. Module order after Phase 0
`core` complete (**done**) -> typed collections over the builtin Vec/Map/Set
(**done** — the string-handle API was replaced, not the builtin types) ->
`io`/`os` with `Result` (**done**) -> `sync`/`thread` (**done** as the
`task` module, once closures landed) -> `net` (**done** — blocking
TCP/UDP, HTTP/HTTPS client and server) -> packages (XPM/Spore/xforge,
**built and released**). `crypt` and `gfx` also landed after this
roadmap was written. Current module-by-module status:
`library/README.md`.
