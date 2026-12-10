# X-Phage Language Manual

Status: pre-v0.1.0 development. Everything described as working in this
manual is covered by the golden test suite (`tests/golden/`, currently
171 transpiler / 172 LLVM / 171 XIL checks, all passing) or by
`library/README.md`'s measured module status. Features that are not
implemented are marked **roadmap** and are not usable today.

---

## Quick Start

```bash
# Build (see README.md for the full instructions)
make                                # transpiler-only -> build/std/xphage
make LLVM=1 LLVM_ROOT=<dir> -j2     # with LLVM backend -> build/llvm/xphage
make xprt                           # runtime archive

# Compile + run
./build/llvm/xphage hello.xp

# REPL
./build/llvm/xphage repl

# Emit generated C++ / IR / AST
./build/llvm/xphage --emit=cpp hello.xp
./build/llvm/xphage --emit=ir hello.xp
./build/llvm/xphage --emit=ast hello.xp

# Choose a backend explicitly
./build/llvm/xphage --backend=llvm hello.xp
./build/llvm/xphage --backend=xil hello.xp
```

There is no installer or package manager yet; build from source.

---

## File Extensions

| Extension | Layer | Purpose |
|-----------|-------|---------|
| `.xp` | Single file | All layers in one file |
| `.xh` | Logic layer | Declarations: `forge`, `nexus`, `pulse`, constants |
| `.xui` | UI layer | Fusion UI components (**roadmap** — Fusion UI is not implemented) |
| `.xp0` | Execution layer | Entry point + full execution |

---

## Variables

```xphage
atom  x: int   = 42          // immutable binding
shadow y: float = 3.14       // mutable binding
const MAX: int = 1000        // constant
flux counter: int = 0        // module-level mutable state
global APP_NAME = "X-Phage"  // module-level string constant
```

Module-level mutable state is `flux` only: `global` is a string-typed
constant, and top-level `atom`/`shadow` are not visible inside functions.

### Types

| X-Phage | Notes |
|---------|-------|
| `int` | 64-bit signed (alias of `i64`) |
| `float` | 64-bit float (alias of `f64`) |
| `bool` | `true`/`false` |
| `str` | UTF-8 text |
| `char` | A Unicode scalar value (32-bit); literals `'a'`, `'\n'`, `'\u{1F600}'` |
| `void` | No value |
| Sized numerics | `i8 i16 i32 i64 isize`, `u8 u16 u32 u64 usize`, `f32 f64`; `byte` = `u8` |

Sized numerics and `char` have their own rules (no implicit conversion once
a sized type is involved, wrapping arithmetic, `cast(x, T)` conversions) —
see `docs/NUMERIC_TYPES.md`, which is the authoritative description.

### Functions

```xphage
pulse greet(name: str) -> str {
    return f"Hello, {name}!"
}

// Recursive
pulse factorial(n: int) -> int {
    if n <= 1 { return 1 }
    return n * factorial(n - 1)
}
```

### Control Flow

```xphage
// if / elif / else (work on all backends)
if score >= 90 {
    beam "A"
} elif score >= 80 {
    beam "B"
} else {
    beam "F"
}

// while, with break / continue
while i < 10 { i = i + 1 }

// for over a range
for i in 0..10 { beam f"i={i}" }
```

Iterating a `Vec` directly (`for x in vec`) works only on the C++ backend;
use an index loop for code that must run on all three backends.

### Built-in statements

```xphage
beam f"output: {value}"   // print to stdout
bypass "mkdir -p build/"  // run a shell command (std::system)
chronos 500               // sleep 500 ms
```

Console input is the `io` module's `input(prompt)` function
(`~link "io"`), not a keyword.

### f-Strings

```xphage
atom msg = f"Hello {name}, score: {score * 2}"
```

### Pipeline Operator

```xphage
~link "string"
atom result = "  hello  " |> str_trim |> str_upper
// -> str_upper(str_trim("  hello  "))  ==  "HELLO"
```

---

## Type System

### forge (struct)

Forge fields are separated by whitespace/newlines, not commas:

```xphage
forge User {
    name:  str  = ""
    email: str  = ""
    score: int  = 0
    admin: bool = false
}

shadow alice = spawn User {
    name: "Alice"
    email: "alice@dev.com"
    score: 100
}
beam f"User: {alice.name}"
```

### nexus (trait) and impl

A `nexus` declares methods; an `impl` provides them for a type. Methods
inside `nexus`/`impl` are declared **without** the `pulse` keyword, and
`self` is implicit. A nexus method may have a default body, which impls may
override. Nexus impls also exist for primitive types (this is how `core`'s
`Cmp`, `Default`, `Clone`, `Display`, `Debug` work).

```xphage
nexus Drawable {
    draw() -> void
    bounds() -> str
}

impl Drawable for Circle {
    draw() -> void {
        beam f"Circle at {self.x},{self.y}"
    }
    bounds() -> str {
        return f"({self.x},{self.y})"
    }
}
```

### Generics

Generics are implemented and tested (not planned): generic pulses, generic
forges/enums, explicit type arguments, and trait bounds.

```xphage
pulse describe<T: Drawable>(d: T) -> str {
    return d.bounds()
}
```

### Enums and probe / diverge (pattern matching)

```xphage
enum Shape { Circle(int)  Rect(int, int)  Dot }

probe shape {
    diverge Shape.Circle(r) -> beam f"circle {r}"
    diverge Shape.Rect(w, h) -> beam f"rect {w}x{h}"
    diverge Shape.Dot -> beam "dot"
}
```

`Option<T>` and `Result<T, E>` are ordinary generic enums defined by the
`core` module; the `?` operator propagates `Err`/`None`:

```xphage
~link "core"
~link "io"
pulse load() -> Result<str, IoError> {
    atom text: str = io_read("config.txt")?
    return Result.Ok(text)
}
```

### flux (module-level mutable state)

```xphage
flux counter: int = 0
flux username: str = "Guest"

counter = counter + 1
username = "Alice"
```

`flux` is the language's only module-level mutable state. (Automatic UI
re-rendering on assignment belongs to Fusion UI, which is **roadmap**.)

### emit / absorb (event bus)

Covered by the golden suite (`tests/golden/events/`):

```xphage
flux last_event: str = ""

absorb "purchase" {
    beam f"purchase: {last_event}"
}

last_event = "book"
emit "purchase" {}
```

### Lambda — NOT implemented

Lambda syntax (`|x: int| x * 2`) is accepted by the parser, but the
analyzer rejects lambda bodies (even the parameter is reported out of
scope), and the language has no function values or closures yet. There
are therefore no callbacks and no higher-order library helpers
(`map`/`filter`). **Roadmap.**

### cast / sizeof

```xphage
shadow n = cast(3.14, int)   // 3
atom s = sizeof(int)         // 8
```

`cast` conversion rules for sized types and `char` are in
`docs/NUMERIC_TYPES.md`.

---

## Systems Features

### proc (shell capture)

```xphage
atom branch = proc "git rev-parse --abbrev-ref HEAD"
beam f"On branch: {branch}"
```

### env (environment variables)

```xphage
atom home = env.HOME
atom user = env.USER
```

For fallible, programmatic access use the `os` module instead
(`os_env_get` returns `Option`, `os_env_set` returns `Result`).

### Ownership qualifiers

```xphage
own     T   // unique ownership
ref     T   // read-only borrow
mut_ref T   // mutable borrow

pulse process(data: ref str) -> int { /* read-only */ }
pulse mutate(data: mut_ref str)     { /* can write */ }
```

`ref`/`mut_ref` work for `Vec` and `forge` parameters on all three
backends (forge parameters use copy-in/copy-out on LLVM).

### async / await

A trivial `async pulse` + `await` compiles and runs on the C++ backend,
but async is not covered by the golden suite and has no runtime scheduler
story yet — treat it as **experimental**, not a documented feature.

### yield — NOT working

`yield` in a pulse currently generates code that does not compile
(`co_yield` is emitted without coroutine support). Generators are
**roadmap**; do not rely on `yield`.

### Not documented as working

`quantum` (threads), `vortex`, `glob` results, and `scan` appeared in
earlier versions of this manual with usage claims that could not be
verified against the current compiler (a `quantum { ... }` block produces
no observable execution; `glob` returns a value whose element access does
not type-check through the usual `Vec` methods). They are removed from
this manual until tests prove them.

---

## Standard Library

Imported with `~link "<name>"` — the only form; there are no path-style
imports (`~link io/file` does not exist). Module names: `core`, `string`,
`math`, `io`, `os`, `collections`, `json`, `net`, `crypt`, `ai`, `solver`.
Full, measured status: `library/README.md`.

| Module | `~link` | Status / key exports |
|--------|---------|----------------------|
| Core | `"core"` | `Option`, `Result`, `Ordering`/`cmp_*`, `Default`/`Clone`/`Display`/`Debug`, checked numeric helpers, `fmt_*` |
| IO | `"io"` | `io_read`, `io_write`, `io_exists`, path helpers, `input`, `println`; fallible calls return `Result<_, IoError>` |
| Math | `"math"` | libm via `extern "C"` (`sqrt`, `pow`, `sin`, …), min/max/clamp, gcd/lcm, `Vec<float>` statistics returning `Option`, explicit-state `Rng` |
| String | `"string"` | `str_trim/upper/lower/split/join/replace`, `str_parse_*` returning `Result` (ASCII only; no regex) |
| JSON | `"json"` | `json_parse` -> `Result<Json, JsonError>` (position + message), `json_stringify` / `json_stringify_pretty` (sorted keys), constructors/builders, `Option` accessors, `json_equal`; numbers are `float` with the documented 6-significant-digit rule |
| Collections | `"collections"` | Typed generic helpers over builtin `Vec`/`Map`/`Set`: `map_get` (returns `Option`), `set_union/intersect/diff`, `vec_sorted/dedup`, `freq_of`, `group_pairs` |
| OS | `"os"` | `os_platform`, `os_env_get/set`, process/cwd, UTC time, program arguments (`os_argc`/`os_arg`/`os_args`; index 0 is the program name). No threads/mutex/signals (removed — they need function values) |
| Network | `"net"` | **Declared only** — `http_get/post`, sockets, WebSocket have no implementation yet |
| Cryptography | `"crypt"` | **Declared only** — hashing/AES/RSA/uuid have no implementation yet |
| AI/ML | `"ai"` | **Declared only** — no implementation yet |
| Solver | `"solver"` | **Declared only** — placeholder |

---

## Fusion UI — roadmap

Fusion UI (the `fusion` block syntax, GPU backends) is **not implemented**.
It is a future package, not part of the standard library, and no `fusion`
program compiles today. Earlier versions of this manual showed Fusion UI
code as if it worked; it does not.

---

## Compiler CLI

```
xphage <file.xp>               Compile and run
xphage build <file.xp>         Compile to a binary
xphage repl                    Interactive REPL
xphage --emit=cpp <file>       Show generated C++
xphage --emit=ir  <file>       Show XPIR text
xphage --emit=ast <file>       Dump AST
xphage --emit=llvm <file>      Emit LLVM IR (LLVM build only)
xphage --backend=llvm <file>   Compile + run via the LLVM backend
xphage --backend=xil  <file>   Compile + run via the XIL backend
xphage --libs                  List stdlib modules
xphage -O <file>               Optimised build
xphage -v <file>               Verbose
xphage --version               Show version
```

---

## Backends and Roadmap

Implemented and golden-tested on every change:

| Backend | Path |
|---|---|
| Transpiler (AST) | AST → C++17 → g++ → native binary |
| XIL | AST → XPIR → C++17 → native binary |
| LLVM | AST → LLVM IR → native binary (LLVM 18; build with `make LLVM=1 LLVM_ROOT=<dir>`) |

Roadmap (not implemented): Fusion UI GPU backends, closures/function
values, generic nexuses with associated types, dynamic dispatch (`dyn`),
NPU/GPU `accelerate`, bare-metal/no-std mode, self-hosting. See
`docs/STDLIB_ROADMAP.md` for the measured prerequisite list.

### xprt Runtime Library

`xprt` is the C runtime the backends link (`xprt/libxprt.a`, built with
`make xprt`). It provides, among others:

| Symbol | Purpose |
|--------|---------|
| `xprt_beam_int/float/str/bool` | Print values (`beam`) |
| `xprt_str_new` and the `xp_str_*` intrinsics | String representation and `str` primitives |
| `xprt_emit` / `xprt_absorb` | Event bus |
| `xprt_flux_*` | `flux` state |
| `xprt_proc(cmd)` | Shell capture (`proc`) |
| `xprt_env_get(key)` | Environment variables |
| `xprt_chronos(ms)` | Sleep (`chronos`) |
| `xprt_bypass(cmd)` | System call (`bypass`) |
| `xprt_fs_*` / `xprt_sys_*` | Native primitives behind the `io` / `os` modules |

### LLVM version

The LLVM backend is built and tested against **LLVM 18** only
(`make LLVM=1 LLVM_ROOT=<dir containing include/llvm-18>`). Other LLVM
versions are untested.
