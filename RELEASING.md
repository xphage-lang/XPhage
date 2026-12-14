# Releasing XPhage

How XPhage is distributed as multiplatform binaries, modelled on
how Rust does it — adapted to what a small open-source project can
run for free on GitHub.

> Status: the pipeline below is live. v0.1.0 (the first stable
> release) and the ecosystem tools were published through it on
> 2026-12-11. Changelog entries live under `[Unreleased]`;
> the post-publish bot commit moves them under the dated
> version heading.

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

| Rust | XPhage |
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
published it. The stdlib `crypt` module is real in v0.1.1
(Ed25519 sign/verify via OpenSSL), which is the primitive
registry signing builds on — see the release-order note below;
release-archive signing itself is still future work.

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
  sysroot, because Rust programs link std as a binary. XPhage's
  stdlib is XPhage source that is compiled *together with* user
  code (via `~link`), so the same source ships in every archive
  unchanged — no per-target std build exists or is needed.
- **`xprt/libxprt.a` — the runtime, a real platform binary.**
  This is the analogue of rust-std being per-target: generated
  programs link the `xprt_*` primitives (filesystem, sockets,
  process, collections runtime) from this archive, so it is
  **built natively on each platform's CI runner and shipped
  inside that platform's archive** (`libxprt.a` everywhere,
  including Windows/MinGW). The Windows archive additionally
  bundles the MinGW runtime DLLs the compiler exe needs
  (`libLLVM-<major>.dll` and friends) in `bin/`, so it runs
  on a machine with no MSYS2 installed.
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
| Windows x86_64 | MSYS2 UCRT64 `g++` on PATH — the compiler currently invokes `g++` to link generated programs (hardcoded in `interface.cpp`). Compiler, `xprt/libxprt.a` and generated programs are all MinGW-built, so there is no cross-toolchain link; end-to-end verification on a real Windows runner is still pending (first green CI run) |
| Windows ARM64 | MSYS2 CLANGARM64 `g++` on PATH (the gcc-compat wrapper around clang; there is no GCC port for Windows ARM64). Same one-toolchain story as x86_64, with clang/libc++ instead of GCC/libstdc++; verification pending the first green `windows-11-arm` CI run |

The compiler binary itself needs none of this to run
(`--version`, `--libs`, `--emit=*` work anywhere); it is only
producing a runnable program that needs the system toolchain.
Bundling a linker (our `rust-lld` equivalent) is future work.

TLS note: `net` HTTPS loads OpenSSL at runtime (no link-time
dependency, never hand-rolled crypto). Linux uses the system
`libssl.so.4` or `libssl.so.3`; macOS expects Homebrew
`openssl@4` or `openssl@3` (`/opt/homebrew/opt/openssl@*/lib`) —
the macOS archive does not bundle dylibs; Windows archives bundle
`libssl-*.dll` / `libcrypto-*.dll` in `bin/` (MSYS2 ships OpenSSL
4.x since 2026, so `libssl-4-*.dll`; copy them beside
a generated `.exe` if it runs outside the install PATH). Absence
is a loud `tls_error` (kind 13), never a silent stub.

### Windows: building the compiler itself (MSYS2/MinGW + pacman LLVM)

Building **the compiler** on Windows has a trap: the official
Windows LLVM installer (`LLVM-18.1.8-win64.exe` — also what
Chocolatey's `choco install llvm` installs) is a **toolchain-only**
package. It ships no `llvm-config.exe`, no `LLVMConfig.cmake`,
and no headers or import libraries for the LLVM C++ API, so it
**cannot** build our LLVM backend. Do not use it for that.

The first approach that could was the llvmorg tarball
`clang+llvm-18.1.8-x86_64-pc-windows-msvc.tar.xz` built with
MSVC. It was abandoned on 2026-12-10: downloading + extracting
it on GitHub's Windows runners took 20–48 minutes (slow disk,
antivirus scanning every file) and timed out CI repeatedly,
cache or no cache.

The Windows build is therefore **MSYS2/UCRT64** end to end
(UCRT64, not the deprecated MINGW64 environment — MSYS2
recommends UCRT64 for new x86_64 work; CI run #22,
2026-12-10, warned MINGW64 is deprecated):

- LLVM comes from pacman: `mingw-w64-ucrt-x86_64-llvm` ships
  headers, `lib/cmake/llvm` and `libLLVM-<major>.dll.a` as a
  small package (~87 MB). As of 2026-12-10 MSYS2 carries
  **LLVM 23.1.7** — exactly a version the backend is
  golden-verified on (guards cover 16–23). This version
  floats with MSYS2 rather than being pinned: when MSYS2
  moves past LLVM 23, CMake rejects it loudly, CI goes red,
  and a release would fall back to transpiler+XIL with honest
  `BUILD-INFO` — never a silent claim. Extending the guards
  is the fix at that point, deliberately.
- Compiler, `xprt` and generated programs are all built/linked
  with the same MinGW `g++`, matching the compiler's hardcoded
  `g++` link step. The honest target triple is therefore
  **`x86_64-pc-windows-gnu`**, not `-msvc`.
- CI/release use `msys2/setup-msys2@v2` (`msystem: UCRT64`,
  `update: false`, `cache: true`, packages `llvm`, `gcc`,
  `cmake`, `ninja` — all `mingw-w64-ucrt-x86_64-*`) on the pinned
  `windows-2022` runner, CMake + Ninja. `scripts/build.ps1`
  drives the same build against a local MSYS2 install
  (`-InstallDeps` pacman-installs the packages).
- **Windows ARM64** is the same design one environment over:
  native build on the pinned free `windows-11-arm` runner,
  MSYS2 `CLANGARM64` (`/clangarm64` prefix; clang + LLD +
  libc++ + UCRT, packages `mingw-w64-clang-aarch64-{llvm,
  clang,gcc-compat,cmake,ninja}`). No GCC port exists for
  Windows ARM64; `gcc-compat` supplies the `gcc`/`g++`
  wrappers (backed by clang) that the generated-program link
  step invokes, so compiler, `xprt` and generated programs
  still share one toolchain. The ABI is the LLVM/MinGW one,
  so the archive triple is **`aarch64-pc-windows-gnullvm`**
  (Rust's spelling for clang/libc++/UCRT MinGW) — not
  `-msvc` (no MSVC STL involved) and not plain `-gnu` (no
  GCC/libstdc++). LLVM codegen is handed
  `aarch64-pc-windows-gnu` by `detect_target()` in
  `interface.cpp`, because `gnullvm` is not a target triple
  clang/LLVM accept; it is the same ABI under the spelling
  LLVM understands. MSYS2's unix tools run under x64
  emulation on Windows 11 ARM64; the toolchain and its
  output are native ARM64. `install.ps1` detects ARM64
  (including an x64-emulated PowerShell, via
  `PROCESSOR_ARCHITEW6432`) and downloads the gnullvm asset;
  `scripts/build.ps1` selects CLANGARM64 automatically on an
  ARM64 host.
- MSYS2 LLVM is a **shared** `libLLVM-<major>.dll`, so the
  release archives bundle every MSYS2-prefix DLL the exe
  depends on (`/ucrt64/bin` on x86_64, `/clangarm64/bin` on
  ARM64 — there also `libc++.dll` / `libunwind.dll`) into
  `bin/` next to `xphage.exe` (collected via
  `ldd` in the workflow), and CI proves the staged exe runs
  with no MSYS2 on `PATH`. `install.ps1` copies the DLLs
  alongside the exe into the xforge toolchain `bin/` too.
- Verified on GitHub Windows runners (CI run #26, 2026-12-10:
  both arches build, stage, and run with bundled DLLs); the
  Windows smoke leg (hello + Winsock net loopback per backend)
  is blocking.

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

**macOS is arm64-only.** macOS x86_64 (Intel) support was
dropped 2026-12-12: GitHub's macOS Intel runners are heading
for retirement, Apple has moved on from Intel Macs, and the
Intel leg cost disproportionate build time/compute and
maintenance for a shrinking platform, so macOS focuses on
arm64. No Intel CI job, no
`x86_64-apple-darwin` release archive (five archives from the
v0.1.1), and `scripts/install.sh` refuses Intel Macs with
a clear message. (Context: Homebrew publishes no Intel macOS
bottles for `llvm@18`, so the Intel artifact was transpiler+XIL
only, and GitHub's Intel runners end ~Aug 2027.) arm64 uses
`macos-26` (moved from `macos-15` on 2026-12-15 after six
consecutive macOS arm64 capacity cancellations blocked the
v0.2.2 release; the shipped binary's minimum macOS version is
set by the runner SDK). Labels are pinned explicitly, never `-latest`:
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
CI and release workflows **pin LLVM 18.1.x** on Linux and
macOS (apt `llvm-18-dev`, Homebrew `llvm@18`); Windows floats
with MSYS2 pacman (23.1.7 as of 2026-12-10 — see the Windows
section above for why, and for the loud-failure behaviour
when MSYS2 moves past the supported range). Moving the
Linux/macOS pins to 23 is possible (apt.llvm.org has
`llvm-23-dev`, Homebrew `llvm` is 23.1.7) but is a deliberate
decision, not done yet. Locally, the Makefile accepts
`make LLVM=1 LLVM_VERSION=23 LLVM_ROOT=<dir>` for either the
versioned Debian layout (`include/llvm-23`) or an extracted
llvmorg tarball layout (`include/llvm` + `lib/libLLVM*.a`).
Clean `build/llvm` when switching LLVM versions — object files
do not track which LLVM tree they were built against.

## Cutting a release

Releases are **changelog-first**: the GitHub release body is
`CHANGELOG.md`'s `[Unreleased]` section, extracted by
`scripts/cut-release.sh`. Entries are added under `[Unreleased]`
as work happens (grouped `Added` / `Changed` / `Fixed` /
`Removed` / `Security`, plus a `Known gaps` section when a
release ships with limitations worth stating) — never
reconstructed at release time from memory or commit messages.

1. Make sure `CHANGELOG.md` describes this release as entries
   under `[Unreleased]` (the post-publish bot moves them under
   the dated version heading). `cut-release.sh` also accepts a
   pre-written section for the repair path. If neither exists,
   nothing gets published: the workflow's preflight job fails
   in seconds, before any platform build starts. Preview the
   exact release body locally with
   `bash scripts/cut-release.sh notes v0.1.1`.
2. Bump the version: `VERSION` file **and**
   `include/xphage/version.hpp` (the single source of truth pair;
   CMake reads `VERSION`), plus the root `Dockerfile`
   `ARG XPHAGE_VERSION` defaults and header examples and the
   `DOCKERHUB.md` tag table/examples. The tag must match
   `VERSION` or preflight fails; `scripts/cut-release.sh` also
   fails preflight when a Dockerfile `XPHAGE_VERSION` default
   disagrees with the tag, so a stale Dockerfile cannot ship
   silently again (it did at v0.1.2).
3. Commit, then tag and push:
   `git tag v0.1.1 && git push origin v0.1.1`
4. `.github/workflows/release.yml` runs automatically:
   - **Preflight**: checks tag ↔ `VERSION` agreement and
     generates the release notes from `[Unreleased]`
     (`scripts/cut-release.sh notes`); empty means stop.
   - **Matrix** (native runners, free for public repos):
     `x86_64-unknown-linux-gnu` (ubuntu-24.04),
     `aarch64-unknown-linux-gnu` (ubuntu-24.04-arm — Linux
     ARM64, including Googlebook laptops via their Debian
     Linux terminal and ARM Linux generally),
     `aarch64-apple-darwin` (macos-26, arm64),
     `x86_64-pc-windows-gnu` (windows-2022, UCRT64/GCC via
     MSYS2), `aarch64-pc-windows-gnullvm` (windows-11-arm,
     CLANGARM64 clang/libc++ via MSYS2).
     All labels are pinned explicitly, never `-latest` — macos-14 was retired
     2026-11-02, macos-latest is a moving target (now macos-26),
     and -large/-xlarge are paid larger runners.
   - **LLVM** per platform: apt `llvm-18-dev` (Linux),
     Homebrew `llvm@18` (macOS arm64), MSYS2 pacman
     `mingw-w64-ucrt-x86_64-llvm` / `mingw-w64-clang-aarch64-llvm`
     (Windows x86_64 / ARM64; 23.1.7 as of
     2026-12-10, floating — see the Windows section).
     if any platform's LLVM build fails, that job falls back to
     transpiler+XIL **with a loud warning**. Either way,
     `BUILD-INFO` inside the archive and the release notes
     record the backends actually built — an artifact is never
     labelled LLVM-enabled when it isn't.
   - **Tests**: hello-world smoke compile+run per backend built
     on every platform; the full golden suite on Linux.
     (Windows smoke is blocking, including the Winsock net
     loopback programs in the staged archive layout.)
   - **Package**: `cmake --install` stages the tree above;
     `scripts/package_release.sh` / `.ps1` archive it as
     `xphage-<version>-<triple>.tar.gz` / `.zip`.
   - **Release job**: collects all assets, generates
     `SHA256SUMS`, creates the GitHub Release with install
     instructions, the asset table, and the changelog body
     from preflight (`gh` CLI, built-in token,
     `permissions: contents: write`).
   - **Update CHANGELOG job**: after the Release is published,
     runs `scripts/cut-release.sh bump <tag>` — moving
     `[Unreleased]` under a dated `## [<version>]` heading and
     leaving `[Unreleased]` empty — and commits `CHANGELOG.md`
     back to the default branch as `github-actions[bot]`. It
     runs last so a failure there never blocks the release;
     if the default branch has moved past the tag, the push is
     rejected loudly and the bump is done by hand.
5. Users install with `scripts/install.sh` / `install.ps1`
   (detect triple → download asset + `SHA256SUMS` → verify →
   install into the xforge layout → set default → PATH hint),
   or download an archive manually and extract it anywhere.

`workflow_dispatch` takes a **tag** input naming an existing
tag and runs the same pipeline (the retry/repair path if a
release run failed partway; an existing GitHub Release gets
its assets and notes refreshed in place). Because a pre-written
`[<version>]` CHANGELOG section is accepted, re-dispatching a
published tag re-runs that refresh path rather than failing
preflight — use it deliberately, for repair only.

## Release order: compiler first, then registry signing

Ed25519 registry signing spans three repositories, and the
order matters because XPM/Spore CI builds against the latest
published compiler, whose `crypt` module provides the Ed25519
primitive:

1. **Compiler first:** tag and publish the XPhage release
   (v0.1.1) so the `crypt` Ed25519 surface is in a released
   toolchain.
2. **Then XPM/Spore:** push the Ed25519 signing work (sign on
   publish with a local private key — never in chat or in a
   repo — verify on install against the Spore entry's public
   key/signature, validator checks signature presence/format)
   only after the compiler release is live, so their CI can
   build against it.
3. **Then packages re-sign at their next versions:** existing
   registry entries (the seven official packages) keep their
   checksum + commit-pin integrity until each publishes a new
   version, which is signed under the new scheme. No retroactive
   re-signing of already-published versions.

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

- The release workflow ran end to end for v0.1.0 (six archives
  + SHA256SUMS, bump commit back). The v0.1.1 additions to it —
  the pre-written `[<version>]` CHANGELOG flow and the
  Lysogen backend recording/smoke/harness on the x86_64
  Linux leg — are verified locally; the tagged run is their
  first CI proof.
- `scripts/install.ps1` and `scripts/package_release.ps1` are
  written carefully but not executed (no Windows in the dev
  environment).
- Windows generated-program linking (see the linker table).
- macOS x86_64 (Intel): support dropped 2026-12-12 (user
  decision); five release archives from v0.1.1.
