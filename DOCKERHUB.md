<div align="center">

<img src="https://raw.githubusercontent.com/xphage-lang/XPhage/main/assets/banner-dark.png" alt="XPhage — From Silicon to the Stars" width="100%">

<br>

**[GitHub](https://github.com/xphage-lang/XPhage) · [Book](https://xphage-lang.github.io/book) · [Packages](https://xphage-lang.github.io/Spore) · [Releases](https://github.com/xphage-lang/XPhage/releases) · [Changelog](https://github.com/xphage-lang/XPhage/blob/main/CHANGELOG.md)**

</div>

---

## What is XPhage?

**XPhage** is a compiled, statically-typed, multi-paradigm programming language with **backends that must all agree** — a C++17 transpiler, an IR-based code generator (XIL), Lysogen, XPhage's own native backend (`--backend=lysogen`, x86_64/AArch64 Linux, no LLVM or C++ compiler for supported programs), and a native **LLVM** backend. The same program produces the same observable behaviour on each; the golden test suite enforces it on every change.

v0.3.4 widens the Lean 4 mechanized formal core further (analyser loan/placeholder ∀-theorems and emitter/backend linkage, no `sorry` — still a fragment, not whole-language). v0.3.3 deepens the Lysogen proof and checker: Send/Sync structural inference, inference-first region polymorphism, Polonius-style loan liveness (XP3020/XP3021), orphan-rule enforcement across package boundaries (XP2022/XP2023), backend rejection fixes (emit/absorb, closure shapes, non-constant globals, nested tuple and Vec element access), and a much widened Lean 4 mechanized formal core (memory model, RC11 weak-memory core, DRF-SC, IEEE 754, SysV ABI, emitter subsets) checked with no `sorry` — still a mechanized fragment, not a whole-language proof, and no Rust-level proven-safety claim. v0.3.2 deepens the Lysogen Memory Model: automatic capsule placement for loops whose aggregates provably never escape the iteration (`--allocation-report`, `--no-auto-capsule`), linear-scan register allocation in Lysogen native, cheap integer-id PGO counters (probe_dispatch training 2229 ms to 227–337 ms measured), deepened bounds-check elimination, a widened formal core, and a container round-trip provenance fix (XP3005) — still a subset with a proof sketch, not a mechanized proof, and no Rust-level proven-safety claim. v0.3.1 fixes a PGO arm-reorder bug found live-verifying the v0.3.0 archive (arms after a wildcard probe arm could be sorted back into reach under `--pgo-use`; first-match semantics is now preserved). v0.3.0 ships Phase 7 of the Lysogen Memory Model (Formal Core and PGO), completing the seven-phase plan: an executable formal core (`docs/formal-core.md`, `make check-formal`) with progress/preservation invariant checking and differential testing against every backend, profile-guided layout/allocation (`--pgo-generate`/`--pgo-use`: Vec presize, hot-first probe arms and pulses, allocation/cache report), `Vec.reserve` on every backend, and a frontend fuzz campaign under ASan/UBSan. Honest limits: the core is a subset with a proof sketch, not a mechanized proof, and no Rust-level proven-safety claim is made. v0.2.9 ships Phase 6 of the Lysogen Memory Model (Echo and FFI Safety): EchoScope structured-concurrency nurseries, compile-time data-race proof (XP3015/XP3016), extern FFI contract clauses (XP3017/XP3018), and a new `ffi` module guarding stored-callback lifetimes. v0.2.8 ships Phase 5 of the Lysogen Memory Model (Layout and Check Elimination): small-vector inline storage, flat scalar blocks cloning by word copy, proof-based bounds-check elimination, move elision for fresh aggregates, and `--layout-report` with hot/cold and struct-of-arrays candidates; declaration-order layout is the stable FFI/serialization contract. v0.2.7 ships Phase 4 of the Lysogen Memory Model (Tri-Modular Trust Zone): `.xh` Logic and `.xui` UI are restricted capability zones (XP3010–XP3014 warnings by default, `--zone=strict` errors, `--unsafe-report` audit), `.xp0` Engine holds FFI/`unsafe`/ambient authority behind safe signatures, and `.xp` Beginner projects are untouched. v0.2.6 shipped Phase 3 of the Lysogen Memory Model (Generational Handle): a new `world` standard-library module — `World<T>` slot table plus `Handle<T>` (slot index + generation + world tag) for graph/scene/entity data, stale and foreign handles rejected through `Option` or a named panic, identical on every backend, no lifetime annotations and not yet a lifetime proof. v0.2.5 shipped Phase 2 (Capsule Ownership: explicit `capsule` arena regions, escape inference with `--allocation-report`, XP3009). v0.2.4 shipped Phase 1 of the Lysogen Memory Model (Proof Foundation): alias, provenance and escape analysis with per-pulse ownership summaries and diagnostics XP3008/XP2078, with no new syntax and no lifetime annotations — provenance analysis, not yet a lifetime proof. v0.2.3 fixes explicit-stdlib + `~link` merging on Windows (backslash and relative paths). v0.2.2 adds the professional `.xui` vocabulary (`forge` components, `probe`/`diverge`, `repeat`, `BeamBar`, `NavOrbit`, `Stream`, `Veil`, `Tick`, `Choice`, `PulseBar`, `Tag`, `Halo`, `Beacon`, `Probe`, `Glyph` and typography/theme weave modifiers), Lysogen AArch64 own-linking for Linux glibc/musl, Android, FreeBSD, NetBSD and OpenBSD, stored-borrow rejection (XP3007), C++ benchmark twins, and Vulkan custom SPIR-V shaders with offscreen rendering. v0.2.1 adds compiler-native declarative `.xui` lowering with a flux reactive observer, the `wasm32-wasi` target, Lysogen/XCU with its own linker, file-scope realms, Android and BSD aarch64 archives, and branch-aware ownership checking. v0.2.0 builds on v0.1.3, v0.1.2, v0.1.1 and v0.1.0, the **first real stable release**. It brings amortized string append, insertion-ordered hash Map/Set, deeper memory safety, EchoAgg aggregate results, FFI struct-by-value, Unicode regex, Capsid the official IDE, and BSD support. v0.1.3 added WebSocket client and server, HTTP keep-alive and cookies, typed Echo results (`EchoStr`/`EchoFloat`/`EchoBool`), graphics text, BMP images and WAV audio, the `xphage fmt` / `doc` / `lsp` tooling subcommands, a tri-modular signature/body split, chained method calls on call results, composite `Map` key fixes, forwarded-ref borrow checking (`XP3005`), deterministic freeing of displaced aggregate values on the native backend, and measured benchmarks against C and Rust. v0.1.2 added aggregate values and deterministic aggregate freeing on the Lysogen backend, an AArch64 native target at parity with x86_64, the complete standard library on the native backend, new `regex` (linear-time Thompson NFA) and `datetime` (ISO 8601 UTC) modules written in XPhage, readiness-based async IO, Echoes with cooperative cancellation, and stronger borrow/lifetime diagnostics. v0.1.1 added closures and function values, the Lysogen backend, a real `crypt` module (hashing, AES-256-GCM, RSA, Ed25519/X25519 via OpenSSL), OS-thread concurrency (`task`), a basic graphics binding (`gfx`), stronger memory-safety checking, an expanded standard library (a new RFC 4180 `csv` module plus higher-order collections, string and core helpers), raw-pointer FFI (`*mut T`/`*const T` in `extern "C"` signatures, `&variable` out-parameters and `*p` reads on every backend), and `xphage --explain XPxxxx` diagnostics — with its limitations stated openly below. It ships the verified core of the vision: generics, pattern matching, typed collections, a standard library written in XPhage itself, and a complete ecosystem (package manager, registry, toolchain manager) also written in XPhage.

> Version numbers before v0.1.0 (the old v3.x images included) were internal stub milestones, never shipped releases. This image replaces them.

This image contains the full compiler — all backends in one binary — plus the standard library source and the runtime, on Ubuntu 24.04. Nothing else to install: the C++ toolchain programs link with is already inside.

---

## Quick start

```bash
docker pull aeoncorex/xphage:0.3.4
docker run --rm aeoncorex/xphage:0.3.4 --version
```

Write a program:

```xphage
// main.xp
pulse main() {
    beam "From Silicon to the Stars"
}
```

Compile and run it in the container, with your current directory mounted at `/workspace`:

```bash
docker run --rm -v "$PWD":/workspace aeoncorex/xphage:0.3.4 /workspace/main.xp
```

Choose a backend — same program, same behaviour:

```bash
docker run --rm -v "$PWD":/workspace aeoncorex/xphage:0.3.4 --backend=transpiler /workspace/main.xp
docker run --rm -v "$PWD":/workspace aeoncorex/xphage:0.3.4 --backend=llvm /workspace/main.xp
docker run --rm -v "$PWD":/workspace aeoncorex/xphage:0.3.4 --backend=xil /workspace/main.xp
docker run --rm -v "$PWD":/workspace aeoncorex/xphage:0.3.4 --backend=lysogen /workspace/main.xp  # x86_64/AArch64 native codegen, no LLVM/C++
```

Build a native binary inside the container:

```bash
docker run --rm -v "$PWD":/workspace aeoncorex/xphage:0.3.4 build /workspace/main.xp
```

Or open the REPL:

```bash
docker run --rm -it aeoncorex/xphage:0.3.4 repl
```

The container runs as a non-root user (`xphage`) with `/workspace` as the working directory and mount point for your code.

---

## A taste of the language

```xphage
~link "collections"
~link "json"

forge User {
    name: str = ""
    level: int = 1
}

pulse rank(level: int) -> str {
    if level >= 40 { return "Expert" }
    if level <= 1 { return "Beginner" }
    return "Learning..."
}

pulse main() {
    shadow user = spawn User { name: "Developer", level: 42 }
    beam f"{user.name}: {rank(user.level)}"

    shadow scores: Map<str, int> = spawn Map<str, int> { }
    scores.set("Developer", 100)
    probe map_get(scores, "Developer") {
        diverge Option.Some(s) -> beam f"score: {s}"
        diverge Option.None -> beam "no score yet"
    }
}
```

```
Developer: Expert
score: 100
```

Identical output on the transpiler, LLVM, and XIL backends.

---

## Why XPhage?

Every language forces you to choose. XPhage refuses.

| What You Need | What Others Force You To Use | XPhage |
|--------------|------------------------------|--------|
| C++ speed | C++ (unsafe, complex) | ✅ LLVM native backend |
| Memory safety | Rust (borrow checker complexity) | ✅ `own`/`ref`/`mut_ref` — simpler model |
| Python expressiveness | Python (slow, no types) | ✅ f-strings, pipeline `\|>`, pattern matching |
| Bash system power | Bash (not a real language) | ✅ `os_exec`, `os_env_get`, argv built in |
| Errors without exceptions | try/catch everywhere | ✅ `Result` + `?` propagation |
| One UI codebase | Compose + SwiftUI + HTML (3 languages) | 🔜 Fusion UI — on the roadmap |
| AI/ML built-in | Python + C++ bindings | 🔜 `ai` module — declared, roadmap |
| Reactive state | Redux + MobX + hooks chaos | ✅ `flux` + `emit`/`absorb` — one keyword |

The design goal is a **medium learning curve** with **Rust-level performance and memory safety** as the long-term bar — ownership without the pain, and compiler diagnostics that teach rather than block. v0.2.4 is an honest step on that road, not the destination.

---

## Tags and architectures

| Tag | Architectures | Meaning |
|-----|---------------|---------|
| `0.2.4` | `linux/amd64`, `linux/arm64` | The v0.2.4 release, pinned |
| `0.2.3` | `linux/amd64`, `linux/arm64` | The v0.2.3 release, pinned |
| `0.1.2` | `linux/amd64`, `linux/arm64` | The v0.1.2 release, pinned |
| `0.1.0` | `linux/amd64`, `linux/arm64` | The v0.1.0 release, pinned |
| `latest` | `linux/amd64`, `linux/arm64` | The newest stable release |

Pin the version tag in your own Dockerfiles (`aeoncorex/xphage:0.3.4`) so a future release never changes your build underneath you. Every image is smoke-tested before it is pushed: the workflow runs the built image, checks `--version`, and compiles-and-runs a program — nothing is published unless that passes. Images carry provenance and SBOM attestations.

Native archives — Linux x86_64/ARM64, macOS arm64 (Intel macOS support was dropped 2026-12-12), Windows x86_64/ARM64, FreeBSD/OpenBSD/NetBSD x86_64 and aarch64, DragonFly BSD x86_64, Android aarch64/x86_64, and a `wasm32-wasi` runtime archive — are on [GitHub Releases](https://github.com/xphage-lang/XPhage/releases) if you would rather install the compiler directly.

---

## Ecosystem

The compiler in this image is v0.3.4; the ecosystem tools are in their own repositories under the [xphage-lang](https://github.com/xphage-lang) organisation — and the ecosystem tools are **written in XPhage itself**.

| Tool | Description |
|------|-------------|
| [`xphage`](https://github.com/xphage-lang/XPhage) | Compiler v0.3.4, backends (transpiler / XIL / Lysogen / LLVM), standard library — this image |
| [`xpm`](https://github.com/xphage-lang/XPM) | Package manager — written in XPhage |
| [`Spore`](https://xphage-lang.github.io/Spore) | Package registry — decentralised, git-based index; every entry pinned by commit and SHA-256, maintainer-approved |
| [`xforge`](https://github.com/xphage-lang/xforge) | Toolchain installer + version manager — written in XPhage |
| [`vscode-xphage`](https://open-vsx.org/extension/xphage-lang/vscode-xphage) | VS Code extension — highlighting, diagnostics, completion and formatting via `xphage lsp` / `xphage fmt` |
| [`book`](https://xphage-lang.github.io/book) | The official book — always tracks the latest compiler, every example tested |

---

## Using the ecosystem tools with this image

This image contains the compiler only. The ecosystem tools — XPM, xforge, the VS Code extension — run **outside** the container, on your host, and the shared project folder is the bridge between them: mount the same directory at `/workspace` and every tool sees the same files. Sources, `xpm.toml` and `xpm.lock` edited on the host are visible to the compiler in the container immediately, and build outputs the container writes into `/workspace` appear on the host.

```bash
# On the host: resolve and lock dependencies with XPM
xpm add <package>        # writes xpm.toml + xpm.lock, fetches into ~/.cache/xpm/pkg

# In the container: build the same project, with the XPM cache mounted read-only
docker run --rm \
  -v "$PWD":/workspace \
  -v "$HOME/.cache/xpm":/home/xphage/.cache/xpm:ro \
  aeoncorex/xphage:0.3.4 build /workspace/main.xp
```

Tool by tool:

- **XPM** runs on the host. It resolves packages from the Spore index (or direct git / local path dependencies), pins exact commits in `xpm.lock`, and caches fetched checkouts immutably under `~/.cache/xpm/pkg` (move the cache root with `XPM_CACHE_DIR`). Mount that cache read-only as above so container builds use the exact dependency set you locked. Fetching happens on the host, with your credentials — never mount tokens or SSH keys into the container just to build.
- **Spore** needs no container setup at all: it is a decentralised, git-based index you browse on the web, and publishing is a pull request to the index repository, approved by a maintainer. Nothing about Spore runs locally, and no port is involved.
- **xforge** is the host-side alternative to this image: it installs and switches compiler versions on your machine. Use xforge when you want a native compiler on the host, and this image when you want a pinned, reproducible build (CI, or matching a teammate's exact version). Pick one compiler per build — do not mount an xforge-installed toolchain into the container; paths and libc assumptions differ.
- **VS Code extension** runs on the host. Syntax highlighting works with no compiler at all. Diagnostics, completion, hover, go-to-definition and formatting drive `xphage lsp` / `xphage fmt` from a compiler binary, pointed to by the `xphage.path` setting. If your only compiler is this image, two options:
  1. **Recommended:** install a host compiler with xforge for the editor, and keep Docker for pinned builds. The language server then sees real host paths.
  2. **Best-effort wrapper:** point `xphage.path` at a small script that forwards to the container —

     ```sh
     #!/bin/sh
     exec docker run --rm -i -v "$PWD":/workspace -w /workspace aeoncorex/xphage:0.3.4 "$@"
     ```

     Be aware of the path mismatch: inside the container your project is `/workspace`, so diagnostics and go-to-definition locations may not map back to host paths cleanly.

**Permissions.** The container runs as the non-root `xphage` user. On Linux, if build outputs come back owned by the wrong user, or the container cannot write into your mounted folder, run it as yourself:

```bash
docker run --rm --user "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$PWD":/workspace aeoncorex/xphage:0.3.4 build /workspace/main.xp
```

(`HOME=/tmp` because your host uid has no home directory inside the image; anything that wants a cache directory then still works.) On macOS and Windows, Docker Desktop maps file ownership for you and this is rarely needed.

**Ports.** The compiler and the ecosystem tools need no published ports — they are command-line tools and files. Publish a port only for a program *you* built that listens on one, and make sure it binds `0.0.0.0` inside the container:

```bash
docker run --rm -p 8080:8080 -v "$PWD":/workspace aeoncorex/xphage:0.3.4 /workspace/server.xp
```

---

## Honest limitations

XPhage is a stable, workable compiler — not claimed as full production-ready. Stated plainly:

- **Concurrency is OS threads, not async/await.** The `task` module (v0.1.1) spawns real threads running closures, with bounded channels, an atomic int and a closure-guarded mutex; Echoes add cooperative cancellation, readiness-based async IO shipped in v0.1.2, and typed Echo results in v0.1.3; there is still no event loop or async/await runtime, and blocking calls block their task. Closures and function values are in, so callbacks and higher-order helpers work.
- **Graphics is a basic binding.** `gfx` is one window with 2D drawing and basic OpenGL triangles over runtime-loaded SDL2/OpenGL, plus Vulkan device enumeration and a compute buffer. v0.1.3 adds bitmap-font text, BMP image loading and PCM WAV audio — no TrueType/Unicode shaping, PNG/JPEG/MP3/OGG, Vulkan swapchain/rendering, and not Fusion UI.
- **`ai` and `solver` are declared-only** roadmap modules, not implementations. `crypt` is real in v0.1.1 (OpenSSL EVP, loaded at runtime; the image ships OpenSSL 3), as is TLS/HTTPS networking (verification on by default). Password hashing (argon2/bcrypt) and BLAKE3 are not in `crypt`.
- **The Lysogen backend targets x86_64 and AArch64 Linux** (at parity since v0.1.2, including aggregates, closures and the standard library surface) and supports a subset of the language; unsupported constructs are a hard error naming the construct, never a silent fallback — use the transpiler, XIL or LLVM backend for those.
- **Fusion UI is roadmap** — the `.xui` layer exists in the compiler, the GPU UI framework does not yet.
- **Ownership is not yet Rust-level** — `own`/`ref`/`mut_ref` with value semantics, bounds panics, and (v0.1.1) use-after-move / double-mutable-borrow / mutate-through-`ref` errors; place-path borrow checks shipped in v0.1.2 and forwarded-ref provenance checking (XP3005) in v0.1.3, v0.2.4 adds Phase 1 alias/provenance/escape analysis with per-pulse summaries and XP3008, but there is still no full lifetime proof yet. Diagnostics carry stable codes with `xphage --explain XPxxxx` long-form help.
- **Programs link with the system C++ compiler** — inside this image that is already handled for you; outside it, `g++`/`clang++` is a prerequisite, the same position Rust is in with the system linker.

| Use Case | Status |
|----------|--------|
| CLI tools & automation | ✅ **Ready** — argv, env, process execution, file I/O |
| Data processing | ✅ **Ready** — typed collections, JSON, statistics |
| Backend / networking | 🟡 **Partial** — blocking TCP/UDP + HTTP/HTTPS client and server (OpenSSL), one OS-thread task per connection via `task`, readiness-based async IO, WebSocket, keep-alive and cookies; no event-loop async/await runtime yet |
| AI/ML inference | 🔜 Roadmap — `ai` module is declared-only |
| Desktop GUI / mobile / web | 🔜 Roadmap — Fusion UI |

---

## License

The compiler, runtime, and standard library are **AGPL-3.0** — see [LICENSE](https://github.com/xphage-lang/XPhage/blob/main/LICENSE).

Programs you compile with XPhage are yours: linking or embedding the XPhage runtime and standard library into your compiled program does not make your program AGPL — see [LICENSE-RUNTIME-EXCEPTION.md](https://github.com/xphage-lang/XPhage/blob/main/LICENSE-RUNTIME-EXCEPTION.md).

---

<div align="center">

**Built by [cybernahid-dev](https://github.com/cybernahid-dev) · Owned by AeonCoreX · Hosted at [xphage-lang](https://github.com/xphage-lang)**

<br>

*"From Silicon to the Stars"*

</div>
