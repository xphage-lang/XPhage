# X-Phage Language Reference

Status: pre-v0.1.0 development. This reference lists only what the current
compiler implements and the golden suite (`tests/golden/`) tests. Anything
not listed here is not part of the working language today.

## Keywords and constructs

| Keyword | Syntax | Description |
|---------|--------|-------------|
| `pulse` | `pulse name(args) -> T { ... }` | Declare a function |
| `atom` | `atom id: T = value` | Immutable binding |
| `shadow` | `shadow id: T = value` | Mutable binding |
| `flux` | `flux id: T = value` | Module-level mutable state (the only kind) |
| `global` | `global id = "text"` | Module-level string constant |
| `const` | `const id: T = value` | Constant |
| `forge` | `forge Name { field: T ... }` | Struct type (fields separated by whitespace/newlines, not commas) |
| `nexus` | `nexus Name { method() -> T ... }` | Trait; methods may have default bodies |
| `impl` | `impl Nexus for Type { ... }` | Implement a nexus (also for primitive types); methods are written without `pulse`, `self` is implicit |
| `enum` | `enum Name { A  B(T)  C(T, U) }` | Enumerated type with payload variants |
| `spawn` | `spawn Type { field: value }` | Construct a forge (or builtin container) value |
| `probe` / `diverge` | `probe expr { diverge Pattern -> ... }` | Pattern matching |
| `beam` | `beam expr` | Print a value to stdout |
| `~link` | `~link "<module>"` | Import a standard library module (see below) |
| `extern` | `extern "C" { pulse f(...) -> T }` | Declare a C-ABI function (FFI) |
| `cast` | `cast(x, T)` | Explicit conversion (rules in `docs/NUMERIC_TYPES.md`) |
| `sizeof` | `sizeof(T)` | Size of a type in bytes |
| `proc` | `proc "cmd"` | Run a shell command, capture its stdout as `str` |
| `env` | `env.NAME` | Read an environment variable |
| `bypass` | `bypass "cmd"` | Run a shell command (`std::system`) |
| `chronos` | `chronos ms` | Sleep for milliseconds |
| `emit` / `absorb` | `emit "name" {}` / `absorb "name" { ... }` | Event bus (golden-tested in `tests/golden/events/`) |
| `own` / `ref` / `mut_ref` | `param: mut_ref T` | Ownership qualifiers on parameters |
| `?` | `expr?` | Propagate `Err`/`None` from a `Result`/`Option`-returning pulse |
| `\|>` | `x \|> f \|> g` | Pipeline: `g(f(x))` |

Not working today (they appeared in older documents): **lambda
expressions / closures** (syntax parses, the analyzer rejects the body —
there are no function values), **`yield`** (generators; emits unsupported
code), **`quantum`** (threads), **`vortex`**, **`ether`**, **`synapse`**,
**`matrix`**, **`fusion`** (Fusion UI is an unimplemented roadmap package),
and **`scan`** as a statement (console input is `io`'s `input()`).

## Data types

- `int` (64-bit, = `i64`), `float` (64-bit, = `f64`), `bool`, `str`
  (UTF-8), `char` (Unicode scalar value), `void`
- Sized numerics: `i8 i16 i32 i64 isize`, `u8 u16 u32 u64 usize`, `f32 f64`;
  `byte` = `u8`. Full rules: `docs/NUMERIC_TYPES.md`
- Builtin containers: `Vec<T>`, `Map<K, V>`, `Set<T>` (methods and
  contracts in `library/README.md`, `collections` row)
- Generic enums from `core`: `Option<T>`, `Result<T, E>`

Bindings: `atom` is immutable, `shadow` is mutable, `flux` is module-level
mutable state, `global` is a module-level string constant. (Older documents
described `atom`/`shadow` as "stack-like/heap-like" and `global` as a
general registry variable; neither is accurate.)

## Standard library imports

The only import form is `~link "<module>"` with one of the eleven module
names. There are no path-style imports: `~link io/file`, `~link core/types`,
`~link net/http` and similar do not exist and never did in the working
compiler.

```xphage
~link "core"         // Option/Result, cmp, Default/Clone, fmt (XPhage source)
~link "string"       // str_* helpers (XPhage source)
~link "math"         // libm + helpers (XPhage source)
~link "io"           // files/console/paths, Result<_, IoError> (XPhage source)
~link "os"           // platform/process/env/UTC time (XPhage source)
~link "collections"  // typed helpers over Vec/Map/Set (XPhage source)
~link "json"         // JSON parse/serialize, Result<Json, JsonError> (XPhage source)
~link "net"          // DECLARED ONLY — no implementation yet
~link "crypt"        // DECLARED ONLY — no implementation yet
~link "ai"           // DECLARED ONLY — no implementation yet
~link "solver"       // DECLARED ONLY — placeholder
```

Full measured status per module: `library/README.md`.

## Example program

```xphage
~link "core"
~link "io"

pulse greet(name: str) -> str {
    return f"Hello, {name}!"
}

pulse main() {
    beam greet("World")
    probe io_read("notes.txt") {
        diverge Result.Ok(text) -> beam text
        diverge Result.Err(e) -> beam f"err {e.kind}: {e.message}"
    }
}
```
