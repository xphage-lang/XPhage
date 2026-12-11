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
- **Fusion UI is not built yet.** The `.xui` layer is real in the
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
