<div align="center">

<img src="assets/banner-dark.png" alt="XPhage — From Silicon to the Stars" width="100%">

<br>

[![CI](https://github.com/xphage-lang/XPhage/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/xphage-lang/XPhage/actions/workflows/ci.yml)
[![FreeBSD](https://github.com/xphage-lang/XPhage/actions/workflows/freebsd.yml/badge.svg?branch=main)](https://github.com/xphage-lang/XPhage/actions/workflows/freebsd.yml)
[![OpenBSD](https://github.com/xphage-lang/XPhage/actions/workflows/openbsd.yml/badge.svg?branch=main)](https://github.com/xphage-lang/XPhage/actions/workflows/openbsd.yml)
[![NetBSD](https://github.com/xphage-lang/XPhage/actions/workflows/netbsd.yml/badge.svg?branch=main)](https://github.com/xphage-lang/XPhage/actions/workflows/netbsd.yml)
[![DragonFly BSD](https://github.com/xphage-lang/XPhage/actions/workflows/dragonflybsd.yml/badge.svg?branch=main)](https://github.com/xphage-lang/XPhage/actions/workflows/dragonflybsd.yml)
[![GhostBSD](https://github.com/xphage-lang/XPhage/actions/workflows/ghostbsd.yml/badge.svg?branch=main)](https://github.com/xphage-lang/XPhage/actions/workflows/ghostbsd.yml)
[![HardenedBSD](https://github.com/xphage-lang/XPhage/actions/workflows/hardenedbsd.yml/badge.svg?branch=main)](https://github.com/xphage-lang/XPhage/actions/workflows/hardenedbsd.yml)
[![CheriBSD](https://github.com/xphage-lang/XPhage/actions/workflows/cheribsd.yml/badge.svg?branch=main)](https://github.com/xphage-lang/XPhage/actions/workflows/cheribsd.yml)
[![Latest Release](https://img.shields.io/github/v/release/xphage-lang/XPhage?style=flat&label=release&color=6C63FF)](https://github.com/xphage-lang/XPhage/releases/latest)
[![License](https://img.shields.io/badge/license-AGPL--3.0-00B8D4?style=flat)](LICENSE)
[![Platform](https://img.shields.io/badge/platform-Linux%20%7C%20macOS%20%7C%20Windows%20%7C%20BSD%20%7C%20Android%20%7C%20WASM-E040FB?style=flat)](https://github.com/xphage-lang/XPhage/releases)
[![LLVM](https://img.shields.io/badge/LLVM-18%20%7C%2023%20verified-262D3A?style=flat)](RELEASING.md)
[![Backends](https://img.shields.io/badge/backends-transpiler%20%7C%20LLVM%20%7C%20XIL-F97316?style=flat)](CHANGELOG.md)

<br>

**[Documentation](docs/manual.md) · [Language Reference](docs/reference/language.md) · [Packages](https://xphage-lang.github.io/Spore) · [Releases](https://github.com/xphage-lang/XPhage/releases) · [Changelog](CHANGELOG.md)**

<br>

</div>

---

## What is XPhage?

**XPhage** is a compiled, statically-typed, multi-paradigm programming language with **three main backends that must all agree** — a C++17 transpiler, an IR-based code generator (XIL), and a native **LLVM** backend — plus Lysogen, XPhage's own native backend (`--backend=lysogen`, x86_64 and AArch64 Linux). The same program produces the same observable behaviour on the three main backends; the golden test suite (483 transpiler / 484 LLVM / 483 XIL checks) enforces it on every change, and the same suite runs on Lysogen (483 checks: 477 output-parity, 6 named-diagnostic allowlist for constructs Lysogen rejects explicitly — event emit/absorb, a non-constant global initializer, one closure conversion — plus a 58-check Lysogen native harness).

v0.1.0 is the **first real stable release**. v0.3.4 widens the Lean 4 mechanized formal core further (analyser loan/placeholder ∀-theorems XP3020/XP3021 and emitter/backend linkage layers, checked with no `sorry` — still a mechanized fragment, not a whole-language proof). v0.3.3 deepens the Lysogen proof and checker: Send/Sync structural inference, inference-first region polymorphism, Polonius-style loan liveness (XP3020/XP3021), orphan-rule enforcement across package boundaries (XP2022/XP2023), backend rejection fixes (emit/absorb, closure shapes, non-constant globals, nested tuple and Vec element access), and a much widened Lean 4 mechanized formal core (memory model, RC11 weak-memory core, DRF-SC, IEEE 754, SysV ABI, emitter subsets) checked with no `sorry` — still a mechanized fragment, not a whole-language proof, and no Rust-level proven-safety claim. v0.3.2 deepens the Lysogen Memory Model: automatic capsule placement for loops whose aggregates provably never escape the iteration (`--allocation-report` lists placements, `--no-auto-capsule` opts out; capsule_loop measured Lysogen 32 ms heap baseline to 18 ms auto-capsule, LLVM 19 ms to 7 ms), linear-scan register allocation in Lysogen native, cheap integer-id PGO counters (probe_dispatch training measured 2229 ms before to 227–337 ms per backend), deepened bounds-check elimination, a widened formal core, golden-suite parity evidence on the Lysogen backend (483 checks), and a container round-trip provenance fix (XP3005) — still a subset with a proof sketch, not a mechanized proof, and no Rust-level proven-safety claim. v0.3.1 fixes a PGO arm-reorder bug found live-verifying the v0.3.0 archive (arms after a wildcard probe arm could be sorted back into reach under `--pgo-use`, changing program meaning; first-match semantics is now preserved). v0.3.0 ships Phase 7 of the Lysogen Memory Model (Formal Core and PGO), completing the seven-phase plan: an executable formal core (`docs/formal-core.md`) — a small subset with typing/ownership rules and small-step semantics, progress/preservation invariant-checked on generated programs and differentially tested against every backend (`make check-formal`) — plus profile-guided layout/allocation (`--pgo-generate` training profile, `--pgo-use` guided rebuild: Vec presize, hot-first literal probe arms, hot-first pulse layout, allocation/cache report via `--layout-report`), `Vec.reserve` on every backend, and a frontend fuzz campaign under ASan/UBSan (`make check-fuzz`); the formal core is a subset with a proof sketch, not a mechanized proof, and no Rust-level proven-safety claim is made. v0.2.9 ships Phase 6 of the Lysogen Memory Model (Echo and FFI Safety): EchoScope structured-concurrency nurseries with deterministic join/cancel cleanup, compile-time data-race proof (XP3015 mutable global/flux in a child, XP3016 ref/mut_ref/raw-pointer capture), extern FFI contract clauses (XP3017 malformed/provably violated, XP3018 uncontracted warning), a new `ffi` module guarding stored-callback lifetimes, and `--unsafe-report` contract/spawn surface; v0.2.8 ships Phase 5 of the Lysogen Memory Model (Layout and Check Elimination): small-vector inline storage, flat scalar blocks cloning by word copy, proof-based bounds-check elimination (a check is removed only when the compiler proves the index in range; Map lookups are never rewritten), move elision for fresh single-use aggregates on Lysogen native, and `xphage --layout-report` showing forge layout, hot/cold and struct-of-arrays candidates and the FFI layout contract — declaration order is the stable layout, no new syntax; v0.2.7 ships Phase 4 of the Lysogen Memory Model (Tri-Modular Trust Zone): `.xh` Logic and `.xui` UI are restricted capability zones — user `extern` FFI (XP3010), `unsafe`/raw pointers (XP3011), ambient shell/env/filesystem/network authority (XP3012), wrong-layer declarations (XP3013) and mutable aliases crossing the boundary (XP3014) warn by default and error under `--zone=strict`, `--unsafe-report` audits the per-zone unsafe surface, and `.xp` Beginner projects are untouched; v0.2.6 shipped Phase 3 (Generational Handle): a new `world` standard-library module — `World<T>` slot table plus `Handle<T>` (slot index + generation + world tag) for graph/scene/entity data, stale and foreign handles rejected through `Option` or a named panic, identical on every backend, no lifetime annotations, and not yet a lifetime proof; v0.2.5 shipped Phase 2 of the Lysogen Memory Model (Capsule Ownership): explicit `capsule` arena regions with bulk deterministic release, automatic escape inference with `--allocation-report`, and XP3009 capsule-escape diagnostics with `--explain` — no lifetime annotations, and not yet a lifetime proof; v0.2.4 shipped Phase 1 (Proof Foundation: alias, provenance and escape analysis with per-pulse ownership summaries, qualifier-lattice enforcement, complete move sinks, XP3008/XP2078); v0.2.3 fixes explicit-stdlib + `~link` merging on Windows (backslash/relative paths, XP2010 duplicate definitions); v0.2.2 adds the professional `.xui` vocabulary (`forge` components with props, `probe`/`diverge` conditional rendering, `repeat`, `BeamBar`, `NavOrbit`, `Stream`, `Veil`/`Rise`/`Fan`, `Tick`, `Choice`, `PulseBar`, `Tag`, `Halo`, `Beacon`, `Probe`, `Glyph`, typography/theme weave modifiers; `Divider` lowers to the real engine divider), Lysogen AArch64 own-linking for Linux glibc/musl, Android, FreeBSD, NetBSD and OpenBSD, stored-borrow rejection (XP3007), C++ benchmark twins, and Vulkan custom SPIR-V shaders with offscreen rendering; v0.2.1 adds compiler-native declarative `.xui` lowering with a flux reactive observer, the `wasm32-wasi` target, Lysogen with the XCU object format and its own linker, file-scope realm declarations, Android and BSD aarch64 release archives, branch-aware ownership checking; v0.2.0 brings amortized string append, insertion-ordered hash Map/Set, deeper memory safety (XP3006, realm-sibling qualification, deterministic-free parity), EchoAgg aggregate results, FFI struct-by-value, Unicode regex, Capsid the official IDE (editor core), BSD platform support, and removes println/eprintln so beam is canonical; v0.1.3 adds WebSocket, HTTP keep-alive and cookies, typed Echo results, graphics text/image/audio, the `xphage fmt` / `doc` / `lsp` tooling subcommands, a tri-modular signature/body split, chained method calls on call results, and measured benchmarks against C and Rust. v0.1.2 brought aggregate values and deterministic aggregate freeing to the Lysogen backend, an AArch64 native target at parity with x86_64, readiness-based async IO, Echoes with cooperative cancellation, and stronger borrow/lifetime diagnostics; v0.1.1 added closures/function values, Lysogen codegen, a real `crypt` module, OS-thread concurrency (`task`) and a basic graphics binding (`gfx`) — see [`CHANGELOG.md`](CHANGELOG.md). The long-term vision reaches from CLI tools to AI inference to cross-platform GPU UI — this release ships the verified core of that vision: generics, pattern matching, typed collections, a standard library written in XPhage itself, and a complete ecosystem (package manager, registry, toolchain manager) also written in XPhage.

```xphage
// XPhage — one language, three backends that agree

~link "collections"
~link "json"
~link "string"

flux score: int = 0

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

    // Typed collections — composites included
    shadow party: Vec<User> = spawn Vec<User> { }
    party.push(user)
    party.push(spawn User { name: "Nahid", level: 7 })
    beam f"party size: {party.len()}"

    // Pattern matching on Option / Result
    shadow scores: Map<str, int> = spawn Map<str, int> { }
    scores.set("Developer", 100)
    probe map_get(scores, "Developer") {
        diverge Option.Some(s) -> beam f"score: {s}"
        diverge Option.None -> beam "no score yet"
    }

    // JSON is a first-class citizen
    atom doc = json_parse("{\"lang\": \"XPhage\", \"version\": \"0.1.0\"}")
    probe doc {
        diverge Result.Ok(j) -> beam json_stringify(j)
        diverge Result.Err(e) -> beam f"parse error: {e.message}"
    }

    // Pipeline + f-strings
    atom shout: str = "  from silicon to the stars  " |> str_trim |> str_upper
    beam shout

    // Reactive state + events
    absorb "score_updated" { beam f"score is now {score}" }
    score = score + 100
    emit "score_updated" {}
}
```

Output (identical on the transpiler, LLVM, and XIL backends):

```
Developer: Expert
party size: 2
score: 100
{"lang":"XPhage","version":"0.1.0"}
FROM SILICON TO THE STARS
score is now 100
```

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
| One UI codebase | Compose + SwiftUI + HTML (3 languages) | 🔜 PhageUI — on the roadmap |
| AI/ML built-in | Python + C++ bindings | 🔜 `ai` module — declared, roadmap |
| Reactive state | Redux + MobX + hooks chaos | ✅ `flux` + `emit`/`absorb` — one keyword |

---

## Core Design

```
XPhage = C++ Speed
       + Rust Safety Model (simpler)
       + Python Expressiveness
       + Bash System Power
       + Own Cross-Platform GPU UI (PhageUI, roadmap)
       + AI/ML First-Class (roadmap)
```

---

## Tri-Modular File System

XPhage enforces separation of concerns at the file level. The compiler validates layer discipline and warns when a file holds the wrong layer.

```
.xh   →  Logic Layer    →  declarations: types, constants, functions
.xui  →  UI Layer       →  PhageUI components (roadmap framework)
.xp0  →  Engine Layer   →  execution, entry point, everything
.xp   →  Single File    →  all layers in one file (beginner friendly)
```

```
my-app/
├── src/
│   ├── main.xp0        ← entry point + event handlers
│   ├── models.xh       ← forge structs, nexus interfaces
│   ├── logic.xh        ← function signatures (API contract)
│   └── screen.xui      ← PhageUI layout (roadmap)
├── xpm.toml            ← project manifest
└── xpm.lock            ← pinned dependencies (commit this)
```

Two architectures, deliberately: **`.xp`** is the beginner's door — one file, no ceremony — and internally the compiler classifies its declarations into the same three layers. As a project grows, the tri-modular split is there to help, and `xphage split main.xp` writes the `.xh` + `.xui` + `.xp0` files for you. A `.xp` file missing a layer can also pick up same-basename `.xh`/`.xui`/`.xp0` siblings automatically (AST-based discovery — it never guesses on symbol collisions).

---

## Language Features

### Variables

```xphage
atom   name  = "XPhage"      // immutable binding
shadow count = 0             // mutable binding
flux   score: int = 0        // module-level mutable state
```

### Functions

```xphage
pulse add(a: int, b: int) -> int {
    return a + b
}

// Generics — implemented and tested, with trait bounds
pulse largest<T>(a: T, b: T) -> T {
    if a > b { return a }
    return b
}

// Pipeline
~link "string"
atom shout: str = "  hello  " |> str_trim |> str_upper   // "HELLO"
```

> Closures and function values are supported (new in v0.1.1): `|x: int| x * 2` is a value of type `pulse(int) -> int`, captures are by value, and callbacks / higher-order helpers (`map`/`filter`-style pulses) are ordinary XPhage. Async/await remains on the roadmap.

### Types

```xphage
forge User {
    name:   str  = ""
    age:    int  = 0
    active: bool = true
}

nexus Drawable {
    draw() -> void
    area() -> float
}

impl Drawable for User {
    draw() -> void  { beam f"User: {self.name}" }
    area() -> float { return 0.0 }
}

shadow user = spawn User { name: "Nahid", age: 25 }
user.draw()   // User: Nahid
```

### Pattern Matching

```xphage
enum Shape { Circle(int)  Rect(int, int)  Dot }

pulse area(s: Shape) -> float {
    probe s {
        diverge Shape.Circle(r)  -> return 3.14159 * cast(r, float) * cast(r, float)
        diverge Shape.Rect(w, h) -> return cast(w * h, float)
        diverge Shape.Dot        -> return 0.0
    }
    return 0.0
}

beam area(Shape.Rect(3, 4))   // 12
```

`Option<T>` and `Result<T, E>` are ordinary generic enums from the `core` module, matched the same way.

### Reactive State + Events

```xphage
flux counter: int = 0

absorb "increment" { counter = counter + 1 }

emit "increment" {}
emit "increment" {}
beam counter   // 2
```

`flux` is the language's module-level mutable state; `emit`/`absorb` is its event bus. (Automatic UI re-rendering on assignment arrives with PhageUI.)

### System Power

```xphage
~link "os"
~link "string"

// Process execution — returns the exit code
atom code = os_exec("git rev-parse --abbrev-ref HEAD > /tmp/branch.txt")

// Environment variables — Option, never a silent default
probe os_env_get("HOME") {
    diverge Option.Some(h) -> beam f"home set: {str_len(h) > 0}"
    diverge Option.None    -> beam "no home"
}

// Program arguments (index 0 is the program name)
atom args = os_args()
beam os_argc() > 0
```

### Ownership

```xphage
pulse display(u: ref User)      { beam u.name }            // read-only borrow
pulse birthday(u: mut_ref User) { u.age = u.age + 1 }      // mutable borrow
```

`ref`/`mut_ref` parameters work for `Vec` and `forge` values on all three backends (forge parameters use copy-in/copy-out on LLVM). Collections have value semantics at element and parameter boundaries on every backend. Since v0.2.4 the checker tracks alias, provenance and escape with per-pulse summaries (XP3001–XP3008), since v0.2.5 `capsule` regions arena-allocate aggregates with XP3009 escape checking, since v0.2.6 generational handles (`~link "world"`) give graph data a stale-proof identity, since v0.2.7 tri-modular trust zones confine FFI, `unsafe` and ambient authority to the Engine zone (XP3010–XP3014, `--zone=strict`, `--unsafe-report`), since v0.2.8 layout is compiler-controlled with proof-based bounds-check elimination and `--layout-report`, since v0.2.9 Echo children are structured in scopes with compile-time data-race checks (XP3015/XP3016) and extern boundaries carry declared FFI contracts (XP3017/XP3018), and since v0.3.0 a formal core (`docs/formal-core.md`) states the typing/ownership rules and small-step semantics for a core subset, invariant-checked and differentially tested against every backend, with profile-guided layout/allocation (`--pgo-generate`/`--pgo-use`); this is provenance, region, handle, capability-placement and thread-sharing analysis with an executable core semantics, not yet a full lifetime or Send/Sync proof and not a mechanized proof.

### Error Handling

```xphage
~link "io"

// ? — propagate errors up, no exceptions
pulse load(path: str) -> Result<str, IoError> {
    atom raw: str = io_read(path)?
    return Result.Ok(raw)
}

probe load("config.txt") {
    diverge Result.Ok(text) -> beam text
    diverge Result.Err(e)   -> beam f"read failed: {e.message}"
}
```

Every fallible stdlib call returns `Result<_, IoError>` — never `""`/`false` for failure, never a panic for an ordinary filesystem or network error.

---

## Standard Library

All implemented stdlib modules are `.xh` files — written in XPhage, not C++ — and behave identically on all three backends. Full, measured status: [`library/README.md`](library/README.md).

```xphage
~link "core"         // Option/Result, Ordering/cmp, Default/Clone/Display/Debug, checked numerics, fmt
~link "string"       // search/slice/case/trim/split/join/replace, Result-returning parsing
~link "regex"        // linear-time Thompson NFA, captures, flags i/m/s
~link "datetime"     // UTC ISO 8601 parse/format, fixed offsets
~link "csv"          // RFC 4180 parse/stringify
~link "math"         // libm trig/exp/log/pow/sqrt, Vec2/Vec3, Vec<float> statistics, explicit-state Rng
~link "io"           // file/dir/path/console I/O — Result<_, IoError> everywhere
~link "os"           // platform, env, process, argv, UTC time (no signals yet)
~link "collections"  // typed generic helpers over builtin Vec/Map/Set
~link "json"         // full JSON parse/serialize, Result<Json, JsonError>
~link "net"          // TCP/UDP, DNS, HTTP/HTTPS, WebSocket, keep-alive, cookies, binary-safe
~link "task"         // OS-thread tasks, channels, atomic int, mutex, typed Echoes
~link "gfx"          // window, 2D/GL drawing, bitmap text, BMP images, WAV audio (SDL2)
~link "crypt"        // SHA/HMAC/AES-GCM/RSA/Ed25519/X25519 via runtime-loaded OpenSSL
```

On the roadmap, declared as signature-only stubs today: `ai` (needs a model runtime), `solver`. Calling them is a clean error, never silently wrong behaviour.

### io

```xphage
~link "io"
~link "os"

probe io_write("readme_demo.txt", "hello from io") {
    diverge Result.Ok(n)  -> beam f"wrote {n} bytes"   // wrote 13 bytes
    diverge Result.Err(e) -> beam f"write failed: {e.message}"
}

probe io_read("readme_demo.txt") {
    diverge Result.Ok(text) -> beam text                // hello from io
    diverge Result.Err(e)   -> beam f"read failed: {e.message}"
}

beam io_exists("readme_demo.txt")                       // true
atom name = input("Enter name: ")
probe os_env_get("HOME") {
    diverge Option.Some(h) -> beam path_join(h, "projects/myapp")
    diverge Option.None    -> beam "no home"
}
```

### math

```xphage
~link "math"

beam sqrt(144.0)                // 12
beam lerp(0.0, 100.0, 0.5)      // 50
beam clampf(150.0, 0.0, 100.0)  // 100

// Reproducible random numbers — explicit state, same stream everywhere
shadow rng = rng_new(42)
atom n = rng_int(rng, 1, 100)

// Statistics return Option — None on empty, never a silent 0
shadow xs: Vec<float> = spawn Vec<float> { }
xs.push(10.0)
xs.push(20.0)
xs.push(30.0)
probe stat_mean(xs) {
    diverge Option.Some(avg) -> beam avg   // 20
    diverge Option.None      -> beam "empty"
}

atom v1 = spawn Vec3 { x: 1.0, y: 0.0, z: 0.0 }
atom v2 = spawn Vec3 { x: 0.0, y: 1.0, z: 0.0 }
atom cross = vec3_cross(v1, v2)
beam f"cross z: {cross.z}"      // cross z: 1
```

### json

```xphage
~link "json"

probe json_parse("{\"lang\": \"XPhage\", \"tags\": [\"llvm\", \"generics\"]}") {
    diverge Result.Ok(doc) -> beam json_stringify_pretty(doc)
    diverge Result.Err(e)  -> beam f"parse error at {e.position}: {e.message}"
}
```

Composite `Json` values hold their children directly — `Arr(Vec<Json>)` / `Obj(Map<str, Json>)` — because composite collection storage (`Vec<enum>`, `Map<str, forge>`, `Set<enum>`, structural keys) works on all three backends.

### net

```xphage
~link "net"

// Blocking TCP with Result-based errors; this is a single-process
// loopback pair (listen, connect to self, accept, exchange).
pulse echo_once() -> Result<str, IoError> {
    atom listener = tcp_listen("127.0.0.1", 0)?
    atom port     = tcp_listener_port(listener)?
    atom client   = tcp_connect("127.0.0.1", port)?
    atom server   = tcp_accept(listener)?
    atom sent     = tcp_send_all(client, "ping")?
    atom msg      = tcp_recv(server, 64)?
    return Result.Ok(msg)
}

probe echo_once() {
    diverge Result.Ok(msg) -> beam f"server got: {msg}"   // server got: ping
    diverge Result.Err(e)  -> beam f"net failed: {e.message}"
}
```

Also included: UDP datagrams, `dns_resolve`, per-socket timeouts, a full HTTP client (`http_get`, `http_post`, `http_request_full` — methods, headers, bodies, chunked decoding), URL parsing and fetching (`url_parse`, `http_get_url`, `https_get_url`), redirect following (`http_request_follow`), a blocking HTTP server (`http_server_listen`, `http_server_accept`, `http_respond_json`) with a concurrent variant (`http_server_serve_concurrent` — one OS task per exchange), and TLS/HTTPS via OpenSSL loaded at runtime (`https_get`, `https_post`, `https_server_accept`; certificate verification on by default, `*_insecure` is explicit opt-in). Payloads are binary-safe: embedded NUL bytes round-trip whole over TCP, UDP, TLS and HTTP bodies. WebSocket client and server (`ws_connect` / `ws_server_accept`, RFC 6455, with `wss_*` TLS variants), persistent HTTP keep-alive connections (`http_connect` / `https_connect`), and a `CookieJar` with RFC 6265 domain/path/secure/expiry rules ship in v0.1.3.

### crypt — real in v0.1.1; ai — roadmap

The `crypt` module is implemented: SHA-256/512, HMAC-SHA256, AES-256-GCM, RSA (OAEP/PSS), Ed25519, X25519, secure random, UUID v4/v7 and hex/base64/base32 encoding, written in XPhage over OpenSSL's EVP layer loaded at runtime — never hand-rolled, and a loud panic naming what to install when OpenSSL 3/4 is absent. Password hashing (`argon2`/`bcrypt`) and BLAKE3 are not in OpenSSL's EVP surface and were removed rather than declared. The `ai` module remains a declared signature surface: tensors/LLM inference need a model runtime, and no example here pretends otherwise.

---

## PhageUI

PhageUI is XPhage's native cross-platform GPU UI framework, developed in its own repository ([xphage-lang/PhageUI](https://github.com/xphage-lang/PhageUI)) with desktop (Linux/macOS/Windows Vulkan), web (WebGPU) and Android backends; its stable release is held until Android and web are fully hardened. **The `.xui` layer is real in the compiler today** (layer classification, validation, `split`, sibling discovery, and compiler-native lowering of declarative `fusion` screens to the PhageUI engine builder API, with a flux dependency observer re-rendering bound `Vision` text on flux change). The declarative subset (`fusion`/`Orbit`/`Vision`/`Trigger`/`flux`/`emit`/`absorb`, weave chains) compiles today when the PhageUI engine modules are part of the build.

**Same `.xui` file → identical pixels everywhere** is the goal:

```
Same source →  Android  (Vulkan 1.2)
            →  iOS      (Metal 2)
            →  macOS    (Metal 2)
            →  Windows  (DirectX 12 / Vulkan)
            →  Linux    (Vulkan / OpenGL)
            →  Web      (WebGPU)
            →  Smart TV (Vulkan)
            →  WatchOS  (OpenGL ES)
```

**No Jetpack Compose. No SwiftUI. No HTML. No JVM. Own GPU engine.**

```xphage
// screen.xui — TARGET API (declarative subset compiles today;
// strand/elevation below are not lowered yet)

flux count:    int = 0
flux username: str = "Guest"

atom card = weave()
    .fill_width()
    .corner_radius(16)
    .elevation(3)
    .padding(20)
    .background("#1A1A2E")

fusion HomeScreen {
    Scaffold {
        top_bar: OrbitH(weave().background("#6C63FF").padding(16)) {
            Vision(f"Hello {username}")
            Spacer(weight: 1)
            Vision(f"Score: {count}")
        }

        content: Orbit(weave().padding(16)) {
            Signal(card) {
                Orbit {
                    Vision("Counter Demo")
                    Spacer(8)
                    OrbitH {
                        Trigger("-") { emit "decrement" }
                        Spacer(weight: 1)
                        Vision(f"{count}")
                        Spacer(weight: 1)
                        Trigger("+") { emit "increment" }
                    }
                }
            }
            Spacer(16)
            Mesh(cols: 2, gap: 12) {
                Signal(card) { Vision("Users: 1,234") }
                Signal(card) { Vision("Revenue: $5K") }
                Signal(card) { Vision("Orders: 890") }
                Signal(card) { Vision("Rating: 4.9") }
            }
        }

        fab: Trigger("+", weave().corner_radius(28)) {
            emit "create_new"
        }
    }
}
```

```xphage
// main.xp0 — TARGET API (roadmap); emit/absorb/flux themselves work today
absorb "increment" { count = count + 1 }
absorb "decrement" { if count > 0 { count = count - 1 } }
absorb "create_new" { navigate("create") }
```

### weave Modifier System (target API)

```xphage
weave().width(200).height(100)
weave().fill_width().fill_height()
weave().weight(1)               // flex
weave().padding(16)
weave().padding(8, 16)          // vertical, horizontal
weave().background("#1A1A2E")
weave().corner_radius(12)
weave().corner_radius(16, 16, 0, 0)  // tl, tr, br, bl
weave().elevation(4)
weave().alpha(0.8)
weave().rotate(45).scale(1.5)
weave().clip()
weave().scrollable_v()
weave().clickable { emit "tapped" }
```

### strand Animations (target API)

```xphage
strand fade_in { tween(alpha: 0.0 -> 1.0, duration: 300, easing: ease_out) }
strand slide_up { tween(offset_y: 100 -> 0, duration: 350, easing: ease_in_out) }
strand bounce { spring(scale: 0.6 -> 1.0, stiffness: 400, damping: 28) }
strand enter { spring(offset_y: 50 -> 0, preset: gentle) }
// presets: gentle | wobbly | stiff | snappy | slow
```

---

## XPM — Package Manager

Cargo-style developer experience + Go-style decentralized distribution. XPM is **written in XPhage itself** and lives in its own repository: [xphage-lang/XPM](https://github.com/xphage-lang/XPM). Packages resolve through the **Spore** registry index ([xphage-lang/Spore](https://github.com/xphage-lang/Spore), discovery site at [xphage-lang.github.io/Spore](https://xphage-lang.github.io/Spore)).

```bash
xpm new my-app            # scaffold a project (--lib for a library package)
xpm build                 # compile into target/<name>
xpm run -- hello world    # build + run; args after -- reach the program
xpm check                 # compile without keeping the binary
xpm add fusion-ui         # add from the Spore index (latest release)
xpm add fusion-ui@1.0     # minimum version (MVS)
xpm add fusion-ui@=1.0.0  # exact version
xpm add <git-url>         # direct git dependency
xpm remove fusion-ui      # remove a dependency
xpm list                  # list locked dependencies
xpm lock                  # resolve and (re)write xpm.lock
xpm publish               # publish to the configured Spore index
```

**xpm.toml**

```toml
[package]
name        = "my-app"
version     = "0.1.0"
description = "My XPhage application"
authors     = ["Your Name"]
license     = "MIT"
edition     = "2025"
repository  = "https://github.com/you/my-app"   # used by publish

[dependencies]
fusion-ui = "1.0"                                   # index, minimum version
exact-lib = "=1.0.0"                                # index, exact
git-lib   = { git = "https://example.com/lib", tag = "v1.0.0" }
local-lib = { path = "../local-lib" }                # local development only

[build]
entry = "src/main.xp"        # binary projects (default)

[lib]
path  = "src/lib.xh"         # library packages (default)
```

**Architecture:** Zero central code server. Git IS the distribution — the Spore index is one TOML file per package in a git repository, and package sources live in publishers' own repos. Every locked dependency pins an exact commit plus a SHA256 tree checksum, verified on fetch. (Ed25519 package signatures are enforced alongside checksums + commit pins: publish signs with a local key, install verifies against the registry entry, and revoked keys are refused.) Works with private corporate git servers.

---

## Install

Release archives are self-contained trees (`xphage-<version>-<target-triple>.tar.gz` / `.zip` on [GitHub Releases](https://github.com/xphage-lang/XPhage/releases)): the compiler binary, the standard library source (`library/`), and the runtime binary (`xprt/libxprt.a`, built per platform). The installer detects your platform, downloads the matching archive, verifies its SHA-256 against the release's `SHA256SUMS`, and installs into the xforge layout (`~/.xphage/toolchains/<version>/`):

```bash
# Linux / macOS
curl -sSf https://raw.githubusercontent.com/xphage-lang/XPhage/main/scripts/install.sh | sh
```

```powershell
# Windows
irm https://raw.githubusercontent.com/xphage-lang/XPhage/main/scripts/install.ps1 | iex
```

Release archives cover Linux x86_64/ARM64, macOS arm64 (Intel macOS support was dropped 2026-12-12; build from source there), Windows x86_64/ARM64, FreeBSD/OpenBSD/NetBSD x86_64 and aarch64, DragonFly BSD x86_64, Android aarch64/x86_64, and a `wasm32-wasi` runtime archive (no compiler binary — a host compiler cross-builds to it). GhostBSD/HardenedBSD use the FreeBSD archive; CheriBSD is audit-only.

**Prerequisite:** compiling programs needs a system C++ compiler for the final link (`g++`/`clang++` on Linux/macOS, MinGW-w64 `g++` on Windows) — the same position Rust is in with the system linker. See "the linker reality" in [`RELEASING.md`](RELEASING.md).

Toolchains are managed by **xforge** ([xphage-lang/xforge](https://github.com/xphage-lang/xforge), also written in XPhage):

```bash
xforge install 0.3.4   # install a toolchain version
xforge list            # installed toolchains (* = current)
xforge use 0.3.4       # set the global default
xforge current         # print the global default version
```

**Verify:**

```bash
xphage --version   # xphage 0.3.4
xpm version        # xpm 0.1.7
```

**First project:**

```bash
xpm new hello-world
cd hello-world
xpm run
```

### Build from source

Requirements: a C++17 compiler (`g++`), `make`, and — only for the LLVM backend — LLVM 18 development files.

```bash
git clone https://github.com/xphage-lang/XPhage
cd XPhage

make                                # transpiler-only -> build/std/xphage
make xprt                           # runtime archive
make LLVM=1 LLVM_ROOT=<dir> -j2     # with LLVM backend -> build/llvm/xphage
make check                          # golden test suite (BACKEND=transpiler|llvm|xil)
```

`LLVM_ROOT` is the directory containing `include/llvm-18` and `lib/llvm-18`. The `build/llvm/xphage` binary serves all three backends via `--backend=transpiler|llvm|xil`.

---

## Build

```bash
# Compile + run (single file, or tri-modular layers)
xphage main.xp
xphage models.xh main.xp0
xphage models.xh app.xui main.xp0

# Build a native binary
xphage build main.xp
xphage build -O2 main.xp -o bin/app

# Build a WebAssembly (WASI) module — needs wasi-sdk
# (XPHAGE_WASI_SDK) + the wasm32 runtime archive
xphage build --backend=llvm --target=wasm32-wasi main.xp

# Choose a backend — same program, same behaviour
xphage --backend=transpiler main.xp
xphage --backend=llvm main.xp
xphage --backend=xil main.xp

# Split a single file into tri-modular layers
xphage split main.xp

# Inspect the pipeline
xphage --emit=cpp main.xp     # generated C++
xphage --emit=ir main.xp      # XPIR text
xphage --emit=ast main.xp     # AST dump
xphage --emit=llvm main.xp    # LLVM IR (LLVM build)

# Tools
xphage fmt main.xp            # formatter (--check for CI)
xphage doc --check-examples main.xh   # API docs from /// comments
xphage lsp                    # language server (stdio)
xphage repl
xphage --libs                 # list standard library modules
xphage --version
```

WebAssembly cross-compilation ships as `--backend=llvm --target=wasm32-wasi` (WASI module; needs wasi-sdk and the wasm32 runtime archive from the `wasm32-wasi` release asset — networking/subprocesses are explicit sandbox errors). Other cross-compilation targets (`--target android/ios`), LTO, and DWARF debug flags are roadmap items — they are not in the current driver and are not claimed here. The driver does carry `--backend=lysogen` (XPhage's own native backend: XIL IR → XCU object + Lysogen linker on Linux x86_64, no LLVM/C++/cc; AArch64 XCU emission, hard error on unsupported constructs — see `docs/xcu-format.md`) and `xphage --explain XPxxxx` for long-form diagnostics.

---

## Roadmap

Version numbers before v0.1.0 were internal stub milestones, never shipped releases — see [`HISTORY.md`](HISTORY.md). **v0.1.0 is the first real stable release**, and it already includes things the original phase plan placed much later (full generics, the LLVM backend, the complete ecosystem). The phases below keep the vision, reframed truthfully:

| Phase | Features | Status |
|-------|----------|--------|
| **Core language** | Lexer, parser, AST, `forge`/`nexus`/`impl`, `probe`/`diverge`, f-strings, pipeline `\|>`, `flux` + `emit`/`absorb`, tri-modular files + `.xp` + `split` | ✅ Shipped in v0.1.0 |
| **Type system** | **Full generics** — `pulse largest<T>`, generic forges/enums, trait bounds, typed `Vec<T>`/`Map<K,V>`/`Set<T>`, composite collection storage, `Option`/`Result`, `own`/`ref`/`mut_ref`, `?` propagation | ✅ Shipped in v0.1.0 |
| **Backends** | C++17 transpiler, XIL (IR → C++), **LLVM native backend** — identical observable semantics, golden-suite enforced; **Lysogen** (IR → XCU object + own linker, x86_64/AArch64, aggregate values and closures) | ✅ Shipped in v0.1.2, hardened in v0.1.3 |
| **Standard library** | `core`, `string`, `math`, `io`, `os`, `collections`, `json`, `net`, `crypt`, `task`, `gfx`, `csv`, `regex`, `datetime` — written in XPhage (`ai`/`solver` remain declared-only) | ✅ Shipped, expanded through v0.1.3 |
| **Ecosystem** | XPM (package manager), Spore (registry index + validator + site), xforge (toolchain manager) — all written in XPhage | ✅ Shipped in v0.1.0 |
| **Distribution** | Multiplatform GitHub Releases, checksum-verified installer, per-platform runtime binary | ✅ Shipped in v0.1.0 |
| **Language completeness** | Closures/function values, `crypt`, OS-thread concurrency (`task`) and basic graphics (`gfx`, incl. Vulkan enumeration/compute/offscreen rendering with custom SPIR-V shaders — no window swapchain yet) land in v0.1.1; a full async/await runtime, signals and `ai` (model runtime) remain; readiness-based async IO and Echoes ship in v0.1.2; WebSocket/keep-alive/cookies, typed Echoes, gfx text/image/audio and fmt/doc/lsp tooling ship in v0.1.3 | 🔜 Roadmap (partial) |
| **PhageUI** | GPU backends — Vulkan (Android/Linux), Metal (iOS/macOS), WebGPU (Web), OpenGL fallback; the `.xui` layer already exists in the compiler | 🔜 Roadmap |
| **NPU/GPU Compute** | `accelerate` keyword, SIMD auto-vectorization, GPU kernels | 🔜 Roadmap |
| **Bare Metal** | no-std, OS kernel mode, interrupt handlers, hardware registers, page tables | 🔜 Roadmap |
| **Self-Hosting** | XPhage compiler written in XPhage (the ecosystem tools already are) | 🔜 Roadmap |

### Production Readiness

| Use Case | Status |
|----------|--------|
| CLI tools & automation | ✅ **Ready** — argv, env, process execution, file I/O |
| Data processing | ✅ **Ready** — typed collections, JSON, statistics |
| Backend / networking | 🟡 **Partial** — TCP/UDP + HTTP/HTTPS client and server (OpenSSL), WebSocket, keep-alive, cookies, readiness-based async IO, one OS-thread task per connection via `task`; no event-loop async/await runtime yet |
| AI/ML inference | 🔜 Roadmap — `ai` module is declared-only |
| Desktop GUI app | 🔜 Roadmap — PhageUI |
| Web app (WASM) | 🟡 **Partial** — `wasm32-wasi` target + PhageUI web backend (WebGPU display list in a real browser, software-rasteriser fallback); wasm64 linking waits on an upstream wasi-sdk sysroot |
| Android / iOS mobile | 🔜 Roadmap — PhageUI |
| OS kernel / embedded | 🔜 Roadmap — bare metal |

---

## Ecosystem

The compiler is at v0.3.4; every tool is in its own repository under the [xphage-lang](https://github.com/xphage-lang) organisation — and the ecosystem tools are **written in XPhage itself**.

| Tool | Description | Status |
|------|-------------|--------|
| [`xphage`](https://github.com/xphage-lang/XPhage) | Compiler, backends (transpiler / XIL / Lysogen / LLVM), standard library, `fmt`/`doc`/`lsp` subcommands | ✅ v0.3.4 |
| [`xpm`](https://github.com/xphage-lang/XPM) | Package manager — written in XPhage | ✅ v0.1.7 |
| [`Spore`](https://github.com/xphage-lang/Spore) | Registry index + validator + discovery site ([xphage-lang.github.io/Spore](https://xphage-lang.github.io/Spore)) | ✅ v0.1.0 |
| [`xforge`](https://github.com/xphage-lang/xforge) | Toolchain installer + version manager — written in XPhage | ✅ v0.1.1 |
| `xphage lsp` | Language Server Protocol — compiler subcommand ([docs/tooling.md](docs/tooling.md)) | ✅ v0.1.3 |
| `xphage fmt` | Code formatter — compiler subcommand | ✅ v0.1.3 |
| `xphage doc` | Documentation generator — compiler subcommand | ✅ v0.1.3 |
| `xphage-test` | Test runner — in-tree under `tools/` | 🔄 In progress |
| [VS Code extension](https://github.com/xphage-lang/vscode-xphage) | Highlighting, diagnostics, completion, hover, definition, formatting for `.xp`/`.xh`/`.xui`/`.xp0` (install from [Open VSX](https://open-vsx.org/extension/xphage-lang/vscode-xphage) under the verified `xphage-lang` namespace, or from the GitHub Release `.vsix`) | ✅ v0.1.2 |

---

## Repository Structure

```
xphage-lang/              ← GitHub organization
├── XPhage                ← compiler + runtime + stdlib (this repo)
│   ├── compiler/
│   │   ├── xphage_lexer/
│   │   ├── xphage_parse/
│   │   ├── xphage_ast/
│   │   ├── xphage_sema/
│   │   ├── xphage_generics/           ← monomorphization
│   │   ├── xphage_middle/             ← IR lowering (XIL)
│   │   ├── xphage_codegen_llvm/       ← LLVM backend
│   │   ├── xphage_codegen_transpiler/ ← C++17 backend
│   │   ├── xphage_interface/          ← tri-modular / .xp handling
│   │   ├── xphage_linker/
│   │   └── xphage_driver/             ← main()
│   ├── include/xphage/                ← ast.hpp, ir.hpp, runtime.hpp, version.hpp
│   ├── library/                       ← stdlib .xh modules
│   │   ├── core/core.xh
│   │   ├── string/string.xh
│   │   ├── math/math.xh
│   │   ├── io/io.xh
│   │   ├── os/os.xh
│   │   ├── collections/collections.xh
│   │   ├── json/json.xh
│   │   ├── net/net.xh
│   │   ├── crypt/crypt.xh             ← real in v0.1.1 (OpenSSL EVP)
│   │   ├── task/task.xh               ← OS-thread tasks (v0.1.1)
│   │   ├── gfx/gfx.xh                 ← SDL2/OpenGL + Vulkan binding (v0.1.1)
│   │   ├── ai/ai.xh                   ← declared only (roadmap)
│   │   └── solver/solver.xh           ← declared only (roadmap)
│   ├── xprt/                          ← C runtime (libxprt.a, built per platform)
│   ├── scripts/                       ← build.sh, install.sh, package_release.sh
│   ├── docs/                          ← manual, language reference, guides
│   ├── RELEASING.md                   ← distribution design
│   └── VERSION                        ← single source of truth for the version
│
├── XPM                   ← package manager (written in XPhage)
├── Spore                 ← registry index + validator + site generator
└── xforge                ← toolchain manager (written in XPhage)
```

PhageUI will live in its own repository when the framework is built; it does not exist yet.

---

## Project & Ownership

<table>
<tr>
<td><b>Language</b></td>
<td>XPhage</td>
</tr>
<tr>
<td><b>Organization</b></td>
<td><a href="https://github.com/xphage-lang">xphage-lang</a></td>
</tr>
<tr>
<td><b>Core Developer</b></td>
<td><a href="https://github.com/cybernahid-dev">cybernahid-dev</a></td>
</tr>
<tr>
<td><b>Brand / Company</b></td>
<td>AeonCoreX</td>
</tr>
<tr>
<td><b>License</b></td>
<td>AGPL-3.0</td>
</tr>
<tr>
<td><b>Packages</b></td>
<td><a href="https://xphage-lang.github.io/Spore">xphage-lang.github.io/Spore</a></td>
</tr>
</table>

> XPhage is the flagship language of **AeonCoreX** — designed, built, and maintained by **[cybernahid-dev](https://github.com/cybernahid-dev)**. The project is hosted under the **[xphage-lang](https://github.com/xphage-lang)** GitHub organization.

---

## Contributing

Contributions are welcome.

```bash
# Clone
git clone https://github.com/xphage-lang/XPhage
cd XPhage

# Build the compiler
make                                # transpiler-only
make LLVM=1 LLVM_ROOT=<dir> -j2     # with the LLVM backend

# Run the golden test suite (all three backends must agree)
make check
make check BACKEND=llvm
make check BACKEND=xil

# Submit PR against: main branch
```

**Areas that need help:**
- PhageUI GPU backends (Vulkan / Metal / WebGPU)
- The async/await runtime (OS-thread concurrency via `task` has landed)
- `ai` (model runtime) implementation; graphics real-device testing (see [`CONTRIBUTING.md`](CONTRIBUTING.md))
- Language Server Protocol implementation
- Standard library expansion
- Documentation and examples
- Platform testing (macOS, Windows)

See [open issues](https://github.com/xphage-lang/XPhage/issues).

---

## Security

Found a vulnerability? Please disclose responsibly — either through GitHub's private vulnerability reporting, or by email to AeonCoreX, the organisation behind XPhage:

**Report:** [github.com/xphage-lang/XPhage/security/advisories/new](https://github.com/xphage-lang/XPhage/security/advisories/new)

**Email:** [aeoncorexbd@gmail.com](mailto:aeoncorexbd@gmail.com)

Do **not** open public issues for security vulnerabilities.

---

## License

```
Copyright 2026 AeonCoreX / cybernahid-dev

This program is free software: you can redistribute it and/or modify
it under the terms of the GNU Affero General Public License as published
by the Free Software Foundation, version 3 of the License.
```

See [LICENSE](LICENSE) for the full AGPL-3.0 text.

Programs you compile with XPhage are yours: linking or embedding the
XPhage runtime and standard library into your compiled program does
not make your program AGPL — see
[LICENSE-RUNTIME-EXCEPTION.md](LICENSE-RUNTIME-EXCEPTION.md).

---

<div align="center">

**Built by [cybernahid-dev](https://github.com/cybernahid-dev) · Owned by AeonCoreX · Hosted at [xphage-lang](https://github.com/xphage-lang)**

<br>

*"From Silicon to the Stars"*

</div>
