# XPhage — notes for coding agents

XPhage is a general-purpose, LLVM-backed programming language:
performance, memory safety, and a medium learning curve are the
non-negotiable trio. Ownership and borrowing are checked at
compile time with no garbage collector and no lifetime syntax in
ordinary code; the compiler teaches rather than blocks. It is an
official AeonCoreX project, AGPL-3.0 (runtime + standard library
carry a GCC-style runtime exception).

Read `SKILL.md` first for how to write XPhage code. This file is
about how to work **on** the compiler and repository.

## Repository map

| Path | What lives there |
|---|---|
| `compiler/xphage_lexer`, `xphage_parse`, `xphage_ast` | Front end |
| `compiler/xphage_sema`, `xphage_middle`, `xphage_generics` | Analysis, ownership/borrow checking, monomorphisation |
| `compiler/xphage_codegen_transpiler` | AST → C++ backend |
| `compiler/xphage_codegen_llvm` | LLVM backend |
| `compiler/xphage_codegen_lysogen`, `xphage_lysogen`, `xphage_linker` | Lysogen: own backend/linker + memory model |
| `compiler/xphage_driver`, `xphage_interface` | CLI, LSP, formatter, doc generation |
| `library/<name>/<name>.xh` | Standard library (31 modules), linked with `~link "<name>"` |
| `bootstrap/` | xpcompiler, the self-hosting bootstrap compiler written in XPhage |
| `tests/golden`, `tests/run-pass`, `tests/compile-fail` | Behaviour, acceptance and diagnostic suites |
| `tests/formal/` | Lean formalisation + differential linkage checks |
| `examples/`, `samples/` | Runnable contract examples (must pass `scripts/check_examples.sh`) |
| `docs/` | Manual, reference, design docs (`agent-language.md`, `formal-core.md`, …) |

Ecosystem repositories (separate, same org): XPM (package
manager), Spore (registry, mandatory signing + sparse index),
PhageUI (own-GPU `.xui` framework; internal `fusion_*`/`flux`
vocabulary is deliberate), Capsid (official IDE), the books and
the website. A change here that alters user-facing behaviour
usually needs a matching docs/book/website sweep — audit sibling
surfaces before declaring done.

## Non-negotiable working rules

- **Modular always.** Never build anything huge in a single file;
  split by responsibility from the start. (A Lean file once hit
  82,680 lines before splitting — never repeat that.)
- **No stubs, no demos, no placeholder behaviour.** Production-
  grade real implementation only. Unsupported constructs fail
  loudly by name; never emit a silently wrong binary, and never
  let a backend quietly change semantics (e.g. sequential
  execution where concurrency was written).
- **Backend parity is a correctness issue.** The same program
  must mean the same thing on transpiler, XIL, Lysogen and LLVM.
  Known gaps are tracked honestly (e.g. `catch` transpiler-only,
  experimental `yield`/`async`, wasm64 link waiting on upstream
  wasi-libc) — shrink them, never paper over them.
- **One canonical way per thing.** `beam` is output; there is no
  `println`. Remove confusing duplicates everywhere rather than
  documenting both.
- **Research before implementing.** Read primary papers and
  official docs first, cite sources in the design doc, implement
  ideas in XPhage's own modular style. Never copy another
  project's code (Blood, GPUI and friends are lessons, not
  sources).
- **xpcompiler parity.** The bootstrap compiler must match the
  stage-0 C++ compiler's features, behaviour and ownership design
  exactly. Before adding anything to xpcompiler, check how the
  main compiler does it; the gate per construct is byte-identical
  stdout/stderr/exit against stage-0. A stdlib gap found during
  bootstrap work gets fixed in the stdlib immediately.
  `bootstrap/PARITY.md` is the scoreboard — update it in the same
  change.
- **Incremental checking must not compromise** the performance or
  memory-safety philosophy.

## Language facts agents get wrong

- `pulse` declares a function; `pulse main() -> int` sets the
  exit code. `atom` declares a variable. Semicolons optional.
- File kinds: `.xp` on-ramp, `.xh` logic, `.xui` PhageUI screens,
  `.xp0` engine-level. `flux` is the reactive-state keyword.
- `forge` = struct-like, `probe` = enum with payloads,
  `nexus`/`impl` = trait-like interface. `vortex`/`catch`/
  `finally` = error handling; `finally` runs on every exit path,
  `panic` (exit 101) skips it.
- References are `ref T` / `mut_ref T`. No lifetime syntax —
  never invent annotations the parser does not accept.
- Containers: `Vec`/`Map`/`Set` method sets are exact (see
  `SKILL.md`); there is no `contains_key`, no `m[k]` map indexing,
  no direct `for` over maps. Panic messages and exit code 101 are
  part of the contract.
- Diagnostics carry stable `XPxxxx` codes; `XP3001`–`XP3021` is
  the ownership/FFI family. `xphage --explain XPxxxx` prints the
  teaching text. New diagnostics need a code, a span, an
  explanation, and a compile-fail test.
- FFI: an `extern` crossing raw pointers or C callbacks needs a
  contract (`nonnull`, `length`, `owner`, `thread`, …) or it is
  rejected (`XP3017`/`XP3018`). Foreign code is a trusted
  boundary — say so in docs, never overclaim safety across it.
- Standard library: 31 modules under `library/`. `ai` and
  `solver` are declared-only (calls fail) — do not build on them.
  Crypto goes through OpenSSL EVP; never hand-roll primitives.
  TLS verification is on by default and stays that way.
- Agent layer: `~link "agent"` gives `Capability` tokens, `Tool`
  JSON schemas, `Budget` (check before spending) and replayable
  `Trace`. Capability checking is value-based today, not yet
  type-checker tracked; no built-in LLM client, sandbox or
  JSON-diagnostics flag yet. Design: `docs/agent-language.md`.

## Build, test, verify

```sh
xphage --version            # xphage 0.3.4 (one line, parseable)
xphage --version --verbose  # host, backends, LLVM version
scripts/check_examples.sh   # examples + samples must run
make check-formal           # Lean build + differential linkage
```

- After editing, build and run the relevant tests **before**
  claiming success. Compiled ≠ run ≠ CI-green ≠ human-tested:
  state the proof level you actually reached.
- Golden outputs are byte-exact contracts. Regenerate a golden
  only deliberately, inspect the diff yourself, and update its
  checksums in the same change.
- Examples and samples must compile and run with the latest
  compiler at all times; stale example code is a bug.
- Benchmarks compare against C/C++ and Rust only, with measured
  numbers. Never invent statistics, prices or benchmark results.
- Docs-only changes do not wait for CI. Code changes do.

## Documentation and release discipline

- Name is **XPhage** everywhere — "X-Phage" must not appear in
  docs. Public docs carry no internal decision/dating wording.
- `CHANGELOG.md`: work lands under `[Unreleased]` in the correct
  section (`Added` / `Changed` / `Fixed` / `Removed`). Never put
  a release version in the changelog before the release is cut;
  release notes are capped under GitHub's size limit with a link
  to the full changelog.
- Pre-tag audit covers changelog, all docs, the `Dockerfile`
  (header examples, every `ARG XPHAGE_VERSION=` default, smoke-
  test architecture assumptions) **and** sibling repositories'
  version examples (e.g. setup-xphage pins) together.
- README voice/structure stays as written; only factual fixes
  (version, library, examples, features, licence) and explicitly
  approved banner/logo changes.
- The website footer is not touched except for explicitly ordered
  link/version changes elsewhere on the page.
- Books document verified working features only, with numbering
  on; unimplemented capability stays roadmap, never presented as
  working.

## Honesty rules (claims)

- The Lean formalisation (100k+ lines, no `sorry`) is a large
  mechanised **fragment**, differentially tested against the real
  analyser. It is not a whole-language or refinement proof, and
  XPhage is not yet Rust-level proven. The limitations document
  stays until earned away.
- Whole-language still needs, among others: closure type
  inference coverage, place-suffix and declaration collection,
  module/realm path and method/field/type resolution, parser
  grammar completion, backend/runtime full coverage, refinement
  proof, `select/from/where`, `solve`, and the remaining vision
  annotations.
- Bootstrap still needs: declared-only runtime pulses,
  vortex/catch/finally and decimal/bigint/SIMD codegen,
  borrowck `XP3009`–`XP3021`,
  Lysogen/LLVM codegen, driver parity, and the stage-2
  self-compile proof. xpcompiler does not replace stage-0 yet.
- Public introduction states definition, philosophy and features
  only. Version numbers, names, release scope and branding are
  maintainer decisions — propose with tradeoffs, then follow the
  decision.
