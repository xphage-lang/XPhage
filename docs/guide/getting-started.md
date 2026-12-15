# Getting Started with XPhage

Status: v0.2.6. Install with **xforge** (the rustup-style toolchain
manager, which installs the compiler plus XPM), from a GitHub
Release archive, or via the Docker image (`aeoncorex/xphage`) —
see README.md. Building from source, below, also works. The
official book is at https://xphage-lang.github.io/book.

## Building the compiler

Requirements: `g++` (C++17), `make`; LLVM 18 development files only if you
want the LLVM backend.

```bash
# Transpiler-only build -> build/std/xphage
make

# Runtime archive (needed by the LLVM backend / libxprt-linked programs)
make xprt

# Build with the LLVM backend -> build/llvm/xphage
# LLVM_ROOT = directory containing include/llvm-18 and lib/llvm-18
# (e.g. the `usr` dir of an extracted llvm-18-dev package)
make LLVM=1 LLVM_ROOT=<dir> -j2
```

Check it works:

```bash
./build/llvm/xphage --libs    # lists the standard library modules
make check                    # golden suite, transpiler backend
make check BACKEND=llvm       # golden suite, LLVM backend (333 checks)
make check-native             # Lysogen harness (x86_64 Linux; AArch64 in CI)
```

## Your first program

Create `hello.xp`:

```xphage
pulse factorial(n: int) -> int {
    if n <= 1 { return 1 }
    return n * factorial(n - 1)
}
pulse main() {
    atom name: str = "World"
    beam f"Hello, {name}!"
    beam f"10! = {factorial(10)}"
}
```

Run it from a directory containing `library/` and `xprt/` (copy them from
the compiler tree), or set `XPHAGE_HOME` to the tree:

```bash
XPHAGE_HOME=/path/to/XPhage ./build/llvm/xphage hello.xp
```

Output:

```
Hello, World!
10! = 3628800
```

Choose a backend with `--backend=transpiler|llvm|xil` (all three run the
same program with the same output), or `--backend=lysogen` on
x86_64/AArch64 Linux (XIL IR straight to an ELF binary, no
LLVM/C++; unsupported constructs are a hard error, never a
silent fallback).
Compile to a standalone binary with `xphage build hello.xp`
(writes `./a.out`). Stuck on an error code? `xphage --explain
XP3001` explains it in full.

## Using the standard library

Import a module with `~link "<name>"` — the only import form. Working
modules (implemented in XPhage, all main backends): `core`, `string`,
`math`, `io`, `os`, `collections`, `json`, `net` (TCP/UDP, HTTP/HTTPS,
URL fetch + redirects, concurrent server, binary-safe payloads), `crypt` (hashing/HMAC/AES-GCM/RSA/Ed25519/X25519/random/
UUID/encoding via runtime-loaded OpenSSL), `task` (OS-thread
concurrency: spawn/join, channels, atomic int, mutex) and `gfx`
(window + 2D/GL drawing and Vulkan enumeration/compute/offscreen rendering over
runtime-loaded SDL2/OpenGL/Vulkan). Declared-only stubs
(signatures exist, calling them is a compile-time error): `ai`,
`solver`.

```xphage
~link "string"
~link "io"

pulse main() {
    atom shout = str_upper(str_trim("  hello  "))
    beam shout
    probe io_write("out.txt", shout) {
        diverge Result.Ok(n) -> beam f"wrote {n} bytes"
        diverge Result.Err(e) -> beam f"err {e.kind}: {e.message}"
    }
}
```

Full module status and conventions: `library/README.md`. Language
details: `docs/manual.md` and `docs/reference/language.md`; sized numeric
types and `char`: `docs/NUMERIC_TYPES.md`.

## Ecosystem

- **xforge** installs/updates toolchains (compiler + XPM),
  **XPM** builds projects and manages dependencies (`xpm.toml`),
  and **Spore** is the decentralised package registry — packages
  live in their publishers' own git repositories, pinned by
  commit and SHA-256. See the book, Chapters 14–15.
- Closures/function values, command-line argument access
  (`os_argc`/`os_arg`/`os_args`), networking, OS-thread
  concurrency (`task`) and basic graphics (`gfx`) are all in.

## What does not exist yet

- Fusion UI (the `.xui` GPU framework), an async/await
  runtime (OS-thread tasks via `~link "task"` exist), ARM64
  Lysogen codegen, and the `ai`/`solver`
  implementations — roadmap, stated plainly in CHANGELOG.md's
  Known gaps.
