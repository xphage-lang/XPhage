# Releasing X-Phage

How X-Phage is distributed as multiplatform binaries, modelled on
how Rust does it — adapted to what a small open-source project can
run for free on GitHub.

> Status: the pipeline below is implemented and verified locally
> (packaging, installer, self-contained tree). It activates when
> this repository is pushed to `xphage-lang/XPhage` and a `v*` tag
> is pushed. No release has been published yet.

## The Rust model, and what we took from it

Rust distributes through **rustup** (the installer/toolchain
manager) fetching per-target archives from a static file host
(`static.rust-lang.org/dist/`): files named by **target triple**
(`rust-1.83.0-x86_64-unknown-linux-gnu.tar.gz`), a channel
**manifest** (`channel-rust-stable.toml`) describing every
component, a **`.sha256` checksum** (and a GPG signature) next to
the manifest and archives, and an installed tree that is
self-contained under `~/.rustup/toolchains/<toolchain>/` with
shims in `~/.cargo/bin`. Sources: the Rust Forge's
[release channel layout](https://forge.rust-lang.org/infra/channel-layout.html)
and the rustup distribution design notes on
[internals.rust-lang.org](https://internals.rust-lang.org/t/future-updates-to-the-rustup-distribution-format/4196).

The transferable principles, and our equivalents:

| Rust | X-Phage |
|---|---|
| rustup (installer + toolchain manager) | `scripts/install.sh` / `install.ps1` for fetching; **xforge** as the toolchain manager |
| `rust-<version>-<triple>.tar.gz` on a static host | `xphage-<version>-<triple>.tar.gz` / `.zip` as **GitHub Release assets** (free hosting, no server to run) |
| channel manifest + `.sha256` + GPG `.asc` | `SHA256SUMS` asset + a `BUILD-INFO` file inside each archive. **No signatures yet** (see below) |
| `~/.rustup/toolchains/<tc>/` + `~/.cargo/bin` shims | `$XFORGE_HOME/toolchains/<version>/` + `$XFORGE_HOME/bin/xphage` shim (same layout xforge uses) |
| one self-contained tree per toolchain | one self-contained tree per archive (below) |
| built by CI on native builders per target | GitHub Actions matrix on native runners — **free for public repositories** (standard Linux/macOS/Windows runners) |

What deliberately does **not** transfer: Rust's signing
infrastructure (GPG-signed manifests, TUF plans), its dist
servers/CDN, component-level granularity (`rustup component add`),
and channels (stable/beta/nightly). We ship whole-toolchain
archives, checksums only, one channel. Signing is the known gap:
checksums prove the download matches what CI published, not who
published it. Revisit when there is a signing key story (the
stdlib `crypt` module is currently a stub, so Ed25519 signing —
also wanted by XPM/Spore — waits on that).

## Is the library binary included? (and how Rust does it)

Yes — visibly, in every archive. A release tree is:

```
xphage-<version>-<triple>/
├── bin/xphage(.exe)     compiler binary
├── library/             standard library SOURCE (.xh files)
├── xprt/libxprt.a       runtime static library (BINARY)
├── xprt/xprt.h          runtime header
├── include/             public headers
├── LICENSE  README.md  VERSION
└── BUILD-INFO           version / target / backends actually built
```

The two library pieces map onto Rust's split like this:

- **`library/*.xh` — stdlib source, platform-independent.**
  Rust ships `std` as prebuilt `.rlib`s per target inside the
  sysroot, because Rust programs link std as a binary. X-Phage's
  stdlib is X-Phage source that is compiled *together with* user
  code (via `~link`), so the same source ships in every archive
  unchanged — no per-target std build exists or is needed.
- **`xprt/libxprt.a` — the runtime, a real platform binary.**
  This is the analogue of rust-std being per-target: generated
  programs link the `xprt_*` primitives (filesystem, sockets,
  process, collections runtime) from this archive, so it is
  **built natively on each platform's CI runner and shipped
  inside that platform's tarball** (`xprt.lib` on Windows/MSVC).
  An archive is never assembled from another platform's runtime.

The compiler finds both relative to its own executable
(`bin/../library`, `bin/../xprt/libxprt.a`) when `XPHAGE_HOME` is
unset, so an extracted tree works from any working directory;
`XPHAGE_HOME` still wins when set (that is how xforge's shim and
XPM point at a chosen toolchain).

## The linker reality (prerequisites)

Rust relies on the system linker (`cc`) on most platforms, with
`rust-lld` as its bundled partial answer. We are in the same
position, one step further: **compiling a program needs a system
C++ compiler/linker**, because the transpiler and XIL backends
emit C++ and the LLVM backend emits an object file; both paths
finish by invoking `c++` to link the program against
`libxprt.a`. Prerequisites per platform:

| Platform | Needed to compile programs |
|---|---|
| Linux (x86_64 and ARM64) | `g++` (or `clang++` as `c++`) |
| Googlebook (Debian Linux terminal) | `sudo apt install g++` inside the Linux terminal — the native `aarch64-unknown-linux-gnu` archive (or x86_64 on Intel models) runs there as ordinary Linux |
| macOS | Xcode Command Line Tools (`clang++`) |
| Windows | MinGW-w64 `g++` on PATH — the compiler currently invokes `g++` to link generated programs (hardcoded in `interface.cpp`); this is **not yet verified** on Windows, and linking the MSVC-built `xprt.lib` with MinGW is a known risk. A `cl.exe`/`link.exe` path (Visual Studio Build Tools) is the intended fix |

The compiler binary itself needs none of this to run
(`--version`, `--libs`, `--emit=*` work anywhere); it is only
producing a runnable program that needs the system toolchain.
Bundling a linker (our `rust-lld` equivalent) is future work.

### Windows: building the compiler itself (MSVC + the right LLVM)

Building **the compiler** on Windows is a different question from
linking generated programs, and it has a trap: the official
Windows LLVM installer (`LLVM-18.1.8-win64.exe` — also what
Chocolatey's `choco install llvm` installs) is a **toolchain-only**
package. It ships no `llvm-config.exe`, no `LLVMConfig.cmake`,
and no headers or import libraries for the LLVM C++ API, so it
**cannot** build our LLVM backend. Do not use it for that.

The artefact that can is the llvmorg tarball
`clang+llvm-18.1.8-x86_64-pc-windows-msvc.tar.xz` (headers,
`.lib` files and tools included, like the Linux/macOS tarballs;
SHA-256 `22c5907db053026cc2a8ff96d21c0f642a90d24d66c23c6d28ee7b1d572b82e8`,
verified in CI before use). That tarball is built with MSVC, so
the compiler must be built with **MSVC (cl.exe, matching CRT)**
to link it — MinGW g++ cannot link MSVC-built LLVM `.lib` files
reliably. Consequences, all encoded in `ci.yml`, `release.yml`
and `scripts/build.ps1`:

- Windows builds use CMake with the **Visual Studio generator**
  (`Visual Studio 17 2022`, x64); `make`/the Makefile is not
  native on Windows. `scripts/build.ps1` drives this and
  fetches/verifies the LLVM tarball itself.
- `xprt` is built as `xprt.lib` with MSVC, like the rest of the
  tree.
- MinGW appears in CI **only** to link generated programs in the
  smoke test (the compiler's current hardcoded `g++` link step);
  it never builds the compiler.
- None of this has run on a real Windows runner yet — the first
  CI/release run on GitHub is the verification.

### macOS: Apple Clang is not LLVM, runners, and Gatekeeper

Building **the compiler** on macOS has the same trap as Windows,
in Apple clothing: **Apple Clang** (Xcode Command Line Tools) is
not upstream LLVM — different version numbering, and no
`llvm-config`, headers, or libraries for embedding the LLVM C++
API. It cannot build our LLVM backend. The backend requires
**Homebrew `llvm@18`**, which is keg-only (not symlinked into
the Homebrew prefix), so builds must use explicit paths:
`$(brew --prefix llvm@18)/bin/llvm-config` and
`-DLLVM_DIR=$(brew --prefix llvm@18)/lib/cmake/llvm` — the
workflows and `scripts/build.sh` already do this; keep it that
way. (Homebrew's current `llvm` is 23.1.7 and `llvm@22` also
exists; `llvm@18` is 18.1.8. The backend is verified on LLVM
18.1.3 and 23.1.7 with guards covering 16–23, but CI/release
still pin 18.1.x — see "LLVM version support" below.)

**Intel macOS gets no LLVM backend.** Homebrew publishes no
Intel macOS bottles for `llvm@18` (checked 2026-12-10 via
formulae.brew.sh: bottles are `arm64_*` + Linux only; the same
holds for `llvm@22` and `llvm` 23.1.7), so `brew install
llvm@18` on an Intel Mac would build LLVM from source for
hours. The `x86_64-apple-darwin` artifact is therefore
transpiler+XIL only, built **natively** on the free
`macos-15-intel` runner (available until ~Aug 2027; after that
GitHub has no Intel runners at any tier, and x86_64 macOS
support would need cross-compilation or dropping). arm64 uses
`macos-15`. Labels are pinned explicitly, never `-latest`:
GitHub retired the `macos-14` image on 2026-11-02 (jobs on it
fail to start), `macos-latest` is a moving target (now
`macos-26`), and `-large`/`-xlarge` labels are paid larger
runners.

Two user-facing macOS realities:

- **Generated programs** link with the system `clang++`/libc++
  from Xcode Command Line Tools (the macOS analogue of the
  Linux `g++` prerequisite in the table above). The shipped
  binary's minimum macOS version is set by the runner image's
  SDK/deployment target at build time — moving runner labels
  can raise it, which is another reason labels are pinned.
- **Gatekeeper**: release binaries are unsigned and
  unnotarized, so downloaded archives carry the quarantine
  attribute and macOS may refuse to run `bin/xphage` on first
  launch. Users can right-click → Open once, or clear it with
  `xattr -d com.apple.quarantine bin/xphage`. Proper
  signing/notarization requires a paid Apple Developer account
  and is out of scope for now — documented here rather than
  hidden.

### LLVM version support

The backend (`compiler/xphage_codegen_llvm/src/llvm_backend.cpp`)
uses the LLVM C++ API with `LLVM_VERSION_MAJOR` guards covering
**LLVM 16–23**, and is **verified on LLVM 18.1.3 and 23.1.7**
(full golden suite green on both). CMake rejects LLVM outside
16–23 with a clear message instead of cryptic compile errors.
CI and release workflows still **pin LLVM 18.1.x** on every
platform (apt `llvm-18-dev`, Homebrew `llvm@18`, llvmorg
Windows tarball) — moving the pins to 23 is possible (apt.llvm.org
has `llvm-23-dev`, Homebrew `llvm` is 23.1.7, llvmorg publishes
a Windows `clang+llvm-23.1.7` MSVC tarball) but is a deliberate
decision, not done yet. Locally, the Makefile accepts
`make LLVM=1 LLVM_VERSION=23 LLVM_ROOT=<dir>` for either the
versioned Debian layout (`include/llvm-23`) or an extracted
llvmorg tarball layout (`include/llvm` + `lib/libLLVM*.a`).
Clean `build/llvm` when switching LLVM versions — object files
do not track which LLVM tree they were built against.

## Cutting a release

1. Bump the version: `VERSION` file **and**
   `include/xphage/version.hpp` (the single source of truth pair;
   CMake reads `VERSION`).
2. Commit, then tag and push:
   `git tag v0.1.0 && git push origin v0.1.0`
3. `.github/workflows/release.yml` runs automatically:
   - **Matrix** (native runners, free for public repos):
     `x86_64-unknown-linux-gnu` (ubuntu-24.04),
     `aarch64-unknown-linux-gnu` (ubuntu-24.04-arm — Linux
     ARM64, including Googlebook laptops via their Debian
     Linux terminal and ARM Linux generally),
     `aarch64-apple-darwin` (macos-15, arm64),
     `x86_64-apple-darwin` (macos-15-intel, native Intel),
     `x86_64-pc-windows-msvc` (windows-2022).
     All labels are pinned explicitly, never `-latest` — macos-14 was retired
     2026-11-02, macos-latest is a moving target (now macos-26),
     and -large/-xlarge are paid larger runners.
   - **LLVM 18** per platform: apt `llvm-18-dev` (Linux),
     Homebrew `llvm@18` (macOS arm64), llvmorg prebuilt
     `clang+llvm` tarball (Windows). The x86_64 macOS artifact
     is built **without** LLVM (Homebrew ships no Intel macOS
     bottles for llvm@18 — see the macOS section above);
     if any platform's LLVM build fails, that job falls back to
     transpiler+XIL **with a loud warning**. Either way,
     `BUILD-INFO` inside the archive and the release notes
     record the backends actually built — an artifact is never
     labelled LLVM-enabled when it isn't.
   - **Tests**: hello-world smoke compile+run per backend built
     on every platform; the full golden suite on Linux.
     (Windows smoke is non-blocking: generated-program linking
     there is unverified — see the linker table above. A failure
     shows as a warning in the job, never silently.)
   - **Package**: `cmake --install` stages the tree above;
     `scripts/package_release.sh` / `.ps1` archive it as
     `xphage-<version>-<triple>.tar.gz` / `.zip`.
   - **Release job**: collects all assets, generates
     `SHA256SUMS`, creates the GitHub Release with install
     instructions and the asset table (`gh` CLI, built-in token,
     `permissions: contents: write`).
4. Users install with `scripts/install.sh` / `install.ps1`
   (detect triple → download asset + `SHA256SUMS` → verify →
   install into the xforge layout → set default → PATH hint),
   or download an archive manually and extract it anywhere.

`workflow_dispatch` with a version input runs the same matrix
without creating a Release (useful for dry runs). The version
must match the `VERSION` file or the workflow fails fast.

## Local packaging (no GitHub needed)

```sh
make LLVM=1 LLVM_ROOT=<dir> -j2   # or plain `make` (no LLVM)
make xprt
sh scripts/package_release.sh     # -> dist/xphage-<version>-<triple>.tar.gz
sh scripts/install.sh --from-local dist/xphage-*.tar.gz
```

`package_release.sh` probes the binary (actually runs it with
`--backend=llvm`) to record the honest backend list in
`BUILD-INFO`; `--backends` overrides. `make install
PREFIX=<dir>` / `cmake --install build --prefix <dir>` stage the
same tree layout the tarball contains.

## xforge interop

Release installs land in xforge's exact layout
(`$XFORGE_HOME/toolchains/<version>/{src,bin/xphage,toolchain.toml}`,
`current` pointer file, `bin/` shim), with `toolchain.toml`
metadata in xforge's format (`build`/`backends` taken from the
archive's `BUILD-INFO`), so `xforge list/use/remove` see them.
Two honest seams:

- `install.sh` writes its own minimal shim **only if none
  exists**; xforge's generated shim additionally honours
  `.xphage-version` project pins. If both tools are used, let
  xforge own the shim.
- The clean long-term flow is `xforge install <version>`
  downloading release archives itself (today xforge builds from
  source). That is an xforge-side follow-up, documented here
  rather than hacked around.

## What is not verified yet

- The workflow has never run on GitHub (this tree is not pushed
  yet): runner labels, the Windows llvmorg prebuilt, and
  Homebrew `llvm@18` availability are as documented by their
  projects, not yet proven by a green run.
- `scripts/install.ps1` and `scripts/package_release.ps1` are
  written carefully but not executed (no Windows in the dev
  environment).
- Windows generated-program linking (see the linker table).
- macOS x86_64 artifact: built natively on macos-15-intel
  (transpiler+XIL only — no Intel Homebrew LLVM bottles), but
  that runner label has not yet been exercised by a real run.
