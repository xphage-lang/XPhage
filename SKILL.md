# XPhage skill for coding agents

You are writing **XPhage** — a general-purpose, LLVM-backed
programming language built on three non-negotiables: performance,
memory safety, and a medium learning curve. Ownership and borrowing
are checked at compile time with **no garbage collector and no
lifetime syntax in ordinary code**. The compiler teaches rather
than blocks: diagnostics carry stable `XPxxxx` codes and explain
the fix.

This file is version-matched to the compiler in this repository
(v0.3.4 + unreleased). If a construct below fails to compile, the
compiler is right and this file has drifted — fix this file in the
same change. Never claim a feature works until you have compiled
and run it.

## File kinds (tri-modular by design)

| Extension | Role |
|---|---|
| `.xp` | Beginner on-ramp / single-file programs and examples |
| `.xh` | Logic modules (the standard library is `.xh`) |
| `.xui` | UI screens for PhageUI, the own-GPU UI framework |
| `.xp0` | Engine-level code |

`flux` is the built-in reactive-state keyword used by `.xui`.
PhageUI is a separate repository (`xphage-lang/PhageUI`); its
internal `fusion_*`/`flux` vocabulary is deliberate and stays.

## First program

```xp
pulse main() -> int {
    atom name = "world"
    beam "Hello, {name}!"
    return 0
}
```

- `pulse` declares a function. `pulse main() -> int` sets the
  process exit code; `os_exit(code)` ends the program anywhere.
- `atom` declares a variable. `atom x: int = 1` annotates the type.
- `beam` is the **only** canonical output form — there is no
  `println`. One way to do a thing, not three.
- Semicolons are fully optional. Do not add them.
- String interpolation is `"{expr}"` inside a string literal.

## Types

- Integers: `i8 i16 i32 i64 isize`, `u8 u16 u32 u64 usize`, and
  plain `int` for everyday code.
- Floats: `f32`, `f64`. Also `bool`, `char`, `str`.
- Containers: `Vec<T>`, `Map<K, V>`, `Set<T>`, tuples,
  `Option<T>`, `Result<T, E>`.
- User types: `forge` (struct-like), `probe` (enum with payloads),
  `nexus` (trait-like interface) with `impl` blocks.
- References are `ref T` (shared) and `mut_ref T` (exclusive).
  There is no lifetime annotation syntax — do not invent one.

Container behaviour that surprises newcomers (all verified against
the stage-0 compiler):

- `Vec`: `push get at set pop first last remove_at len size
  is_empty clear reserve`; bounds-checked indexing `v[i]`,
  `v[i] = x`, `v[i] += x`. Out-of-range panics with
  `panic: Vec.get: index out of range`, exit code 101.
- `Map`: `set get get_or has remove len size is_empty clear keys
  values`. There is no `contains_key`. `set` returns the assigned
  value; `get_or`'s default is lazy; `remove` returns 0/1;
  `keys()`/`values()` are insertion-ordered; missing-key `get`
  panics (`Map.get: key not present`, exit 101). No `m[k]`
  indexing and no direct `for` over a map — iterate `keys()`.
- `Set`: `add has remove len size is_empty clear to_vec`; `add`
  returns `bool`; `to_vec()` is insertion-ordered.
- Float or container map/set keys are rejected.

## Ownership rules you must respect

- Values move by default; containers have copy semantics where the
  language defines them — check before assuming a move.
- A `mut_ref` borrow is exclusive; a `ref` borrow is shared and
  read-only. Mutating through `ref` is an error.
- Borrows cannot be stored in a struct field or returned pointing
  at a local. Restructure instead of fighting the checker.
- Diagnostics `XP3001`–`XP3021` are the ownership/FFI family.
  Run `xphage --explain XP3010` (any code) for the full teaching
  text before changing code to silence an error.
- `unsafe` and raw pointers exist for FFI, but foreign code is a
  trusted boundary: an `extern` crossing raw pointers or C
  callbacks needs a contract (`nonnull`, `length`, `owner`,
  `thread`, …) or the compiler rejects it (`XP3017`/`XP3018`).

## Error handling

```xp
vortex {
    risky()
} catch (e) {
    beam "failed: {e}"
} finally {
    cleanup()
}
```

- `finally` runs on every exit path (return, break, fallthrough).
- Honest limit: `catch` currently lowers on the transpiler backend
  only; `panic` exits the process (code 101) and skips `finally`.
  Do not write code that depends on catching a panic.

## Modules and the standard library

Link a module with `~link "<name>"` at the top of the file.
Modules live in `library/<name>/<name>.xh`. There are 31:

`agent ai algo bytes clock collections core crypt csv datetime
diagnostics ffi filelock gfx glob io json math mmap net os
process proptest regex semver signal solver string task toml
world`

Useful facts:

- `net`: pure-XPhage HTTP client/server; TLS via runtime-loaded
  OpenSSL with verification **on** by default. SSE, retry, rate
  limiter, circuit breaker included. No HTTP/2 or HTTP/3 yet.
- `crypt`: OpenSSL EVP only — never hand-roll primitives. SHA3,
  BLAKE2b, AES-256-GCM, ChaCha20-Poly1305, HKDF, scrypt, TOTP,
  JWT HS256. No Argon2/bcrypt/BLAKE3 yet.
- `proptest`: property-based testing with shrinking; seed your
  runs so failures reproduce.
- `diagnostics`, `glob`, `toml`, `semver`, `bytes`: compiler-grade
  utilities (the bootstrap compiler depends on them).
- `ai` and `solver` are **declared-only** today — signatures exist,
  calls fail. Do not generate code that calls them.

## Writing agent code

XPhage has a dedicated agent layer that does not change the
language's general-purpose nature (`docs/agent-language.md`):

```xp
~link "agent"

pulse main() -> int {
    atom cap: Capability = capability_new("fs.read", "docs/")
    atom budget: Budget = budget_new(10, 100000)
    if capability_allows(cap, "fs.read", "docs/guide.md") && budget_can_spend(budget, 500) {
        beam("allowed")
        return 0
    }
    beam("denied")
    return 1
}
```

- `Capability` — opaque token (`fs.read`, `fs.write`, `net`,
  `proc`, `llm`) with a scope prefix. No ambient authority: code
  without the token cannot perform the effect through this module.
- `Tool` — name, required capability, JSON input/output schemas.
  Validate model output against the schema **before** binding it
  to typed code.
- `Budget` — hard step/token contract. Check **before** spending,
  never after.
- `Trace` — append-only deterministic log; replaying a trace
  reproduces a run as a test with no new model calls.
- Honest limit: capability checking is value-based in the library
  today, not yet tracked by the type checker; there is no built-in
  LLM client, sandbox runtime, or JSON-diagnostics flag yet.

## Toolchain commands

```sh
xphage --version            # one line: xphage 0.3.4
xphage --version --verbose  # host, backends, LLVM version
xphage build app.xp         # native build (LLVM-backed)
xphage fmt app.xp           # formatter (idempotent)
xphage lsp                  # language server (diagnostics,
                            # completion, hover, go-to-def)
xphage --explain XP3010     # teaching text for a diagnostic
```

Backends: transpiler (C++), XIL, Lysogen (own backend/linker +
memory model), LLVM. One command builds native, WebAssembly and
Android targets. Known parity gaps to respect: `catch` is
transpiler-only, `yield`/generators and `async`/`await` are
experimental, wasm64 final link waits on an upstream wasi-libc
sysroot. Unsupported constructs must fail loudly by name — never
emit a silently wrong binary.

## Working rules for agents in this repo

- **Modular always.** Never build anything huge in a single file;
  split by responsibility from the start.
- **No stubs, no demos.** Real, production-grade implementation
  only. If a construct is unsupported, fail loudly by name.
- **Verify before claiming.** Build, run the relevant tests
  (`scripts/check_examples.sh`, golden suite, `make check-formal`
  for proof work), and state the proof level honestly: compiled,
  run, CI-green, or human-tested are different claims.
- **Examples are the contract.** `examples/01_hello.xp` …
  `09_toml_semver.xp` and `samples/` must compile and run with the
  latest compiler; if your change breaks one, fix the example or
  the compiler — never leave a stale example.
- **Changelog discipline.** New work goes under `[Unreleased]` →
  `Added` (fixes under `Fixed`, behaviour changes under
  `Changed`). Never put a release version in the changelog before
  the release is cut.
- **Name is XPhage everywhere** — never "X-Phage" in docs.
- **Proof honesty.** The Lean formalisation (100k+ lines, no
  `sorry`) is a large mechanised fragment, differentially tested
  against the real analyser — not a whole-language proof.
  `limitations` stays until earned away.
- **Research first.** Before implementing a phase/feature, read
  the primary papers and official docs, cite sources in the
  design doc, and implement ideas in XPhage's own modular style.
  Never copy another project's code.

## Where to look

- `docs/manual.md`, `docs/reference/`, `docs/guide/` — language.
- `docs/agent-language.md` — agent layer design + research.
- `docs/formal-core.md` — what the Lean proof does and does not
  cover.
- `bootstrap/PARITY.md` — xpcompiler (self-hosting bootstrap)
  scoreboard against the stage-0 compiler.
- The XPhage Book: https://xphage-lang.github.io/book
- Ecosystem: XPM (package manager), Spore (registry with
  mandatory signing), Capsid (official IDE), PhageUI (UI).
