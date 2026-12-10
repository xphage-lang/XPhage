# Getting Started with X-Phage

Status: pre-v0.1.0 development. There is **no installer** (no one-line
install, no Docker image, no package manager yet) — you build the compiler
from source. Anything claiming otherwise in older versions of this guide
was wrong.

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
make check BACKEND=llvm       # golden suite, LLVM backend (172 checks)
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
XPHAGE_HOME=/path/to/X-Phage ./build/llvm/xphage hello.xp
```

Output:

```
Hello, World!
10! = 3628800
```

Choose a backend with `--backend=transpiler|llvm|xil` (all three run the
same program with the same output). Compile to a standalone binary with
`xphage build hello.xp` (writes `./a.out`).

## Using the standard library

Import a module with `~link "<name>"` — the only import form. Working
modules (implemented in XPhage, all backends): `core`, `string`, `math`,
`io`, `os`, `collections`. Declared-only stubs (signatures exist, calling
them does not work yet): `net`, `crypt`, `ai`, `solver`.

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

## What does not exist yet

- **XPM** (package manager), **Spore** (registry), **xforge** (toolchain
  manager): designed, not built. There are no `xphage init` /
  `xphage install` commands and no dependency downloads.
- **Closures/function values** (so no `map`/`filter`-style helpers),
  **command-line argument access**, **networking** (`net` is a stub).
- A project file convention beyond the source files themselves
  (`xphage.pkg` in this tree describes the compiler package only).

These are planned for or before v0.1.0, the first stable release.
