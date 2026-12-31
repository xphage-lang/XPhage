# XPhage Language Manual

Status: v0.3.4. Everything described as working in this manual is
covered by the golden test suite (`tests/golden/`, currently
483 transpiler / 484 LLVM / 483 XIL checks, all passing; the
same suite on Lysogen: 483 checks, 477 output-parity plus 6
named-diagnostic allowlist, plus the 58-check Lysogen harness
in `tests/native/`) or by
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
./build/std/xphage --backend=lysogen hello.xp   # x86_64/AArch64 Linux
./build/llvm/xphage build --backend=llvm --target=wasm32-wasi hello.xp
# WebAssembly/WASI module (hello.wasm). Needs wasi-sdk
# (XPHAGE_WASI_SDK) and the wasm32 runtime archive
# (make xprt-wasm / xprt/libxprt-wasm32.a, or the wasm32-wasi
# release archive). Runs under Node/wasmtime/a browser WASI
# shim; networking and subprocesses are explicit sandbox
# errors. --export=<pulse> exports a pulse to the host.
# --target=wasm64-wasi (memory64) is accepted end to end —
# codegen, width-matched runtime-archive lookup
# (libxprt-wasm64.a, `make xprt-wasm64`), packaging — but
# upstream wasi-sdk/wasi-libc ship no wasm64 sysroot yet, so
# the final link fails loudly in the SDK driver until they
# do. Object emission (--emit=object) works today.

# Explain a diagnostic code
./build/std/xphage --explain XP3001
```

Install via xforge or a release archive (see README.md), or build from source as above.

---

## File Extensions

| Extension | Layer | Purpose |
|-----------|-------|---------|
| `.xp` | Single file | All layers in one file |
| `.xh` | Logic layer | Declarations: `forge`, `nexus`, `pulse`, constants |
| `.xui` | UI layer | Declarative Fusion UI screens (`fusion Name { ... }`), lowered by the compiler to the Fusion engine builder API; flux-bound `Vision` re-renders via the compiler dependency observer |
| `.xp0` | Execution layer | Entry point + full execution |

---

## Variables

```xphage
atom  x: int   = 42          // immutable binding
shadow y: float = 3.14       // mutable binding
const MAX: int = 1000        // constant
flux counter: int = 0        // module-level mutable state
global APP_NAME = "XPhage"  // module-level string constant
```

Module-level mutable state is `flux` only: `global` is a string-typed
constant, and top-level `atom`/`shadow` are not visible inside functions.

### Types

| XPhage | Notes |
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

### realm (namespaces)

```xphage
realm Geometry {
    forge Vector2 { x: float = 0.0   y: float = 0.0 }
    pulse length_sq(v: Geometry::Vector2) -> float {
        return v.x * v.x + v.y * v.y
    }
}
beam Geometry::length_sq(spawn Geometry::Vector2 { x: 3.0   y: 4.0 })
```

A file may instead start with a file-scope realm declaration
(package style) — every declaration in the file then belongs
to that nested realm, and a `pulse main` inside it is the
program entry point:

```xphage
realm AeonCoreX::Capsid

pulse main() -> int {
    beam "hello from AeonCoreX::Capsid"
    return 0
}
```

`~link` lines may precede or follow the declaration; members
are reached from other files as `AeonCoreX::Capsid::<name>`.
`realm AeonCoreX::Capsid { ... }` is the block spelling of the
same nesting. See `templates/capsid/`.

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

### Closures and function values

Lambdas and named pulses are first-class values of type
`pulse(T) -> U`:

```xphage
pulse apply(f: pulse(int) -> int, x: int) -> int { return f(x) }
pulse make_adder(n: int) -> pulse(int) -> int { return |x: int| x + n }

pulse main() {
    atom double_it = |x: int| x * 2
    beam apply(double_it, 10)     // 20
    beam make_adder(5)(37)        // 42
    shadow c = 0
    atom inc = || -> int {
        c += 1
        return c
    }
    beam inc()                    // 1
    beam inc()                    // 2
    beam c                        // 0 — capture is a snapshot
}
```

Closures can be passed to and returned from pulses (including
generic pulses), stored in `Vec`/`Map`/forge fields/enum payloads,
called through index/field expressions, and used with `|>`.
Captures are **by value**: the closure snapshots each captured
binding at creation; mutating a captured `shadow` inside the
closure persists across calls and is shared between copies of the
closure, but never touches the outer binding — so there are no
dangling references. Higher-order helpers (`map`/`filter`-style)
are ordinary XPhage pulses taking a `pulse(...)` parameter.
Golden-tested in `tests/golden/closures/` on the transpiler, XIL
and LLVM backends; closures also run on Lysogen.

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
main backends (forge parameters use copy-in/copy-out on LLVM).
The checker enforces the model — this is Phase 1 (Proof
Foundation) of the Lysogen Memory Model: alias, provenance and
escape analysis with a per-pulse summary (where a returned borrow
comes from, which parameters a pulse mutates, stores or moves,
and whether a method mutates `self`), computed by the compiler
with no new syntax and no lifetime annotations in ordinary code.
Passing a value to an `own` parameter, binding it to an `own`
name, or storing it in an `own` field/payload/element **moves**
it (using it afterwards is error XP3001; moving one field or
element is a partial move — that place is XP3001 to reuse, the
rest stays usable, and assigning the place a fresh value makes
it usable again). The qualifier lattice only downgrades:
`own`/`mut_ref` may be passed as `ref`, but a `ref` cannot
upgrade to `mut_ref` (XP3003, at a call argument, binding,
assignment or return) or move into `own` (XP3006). Borrowing
the same place twice in one call with a `mut_ref`/`own` borrow —
including through a `ref` binding of the same value, or a method
receiver aliased by an argument (`c.add_other(c)`) — is XP3002,
and mutating through a read-only `ref`, including calling a
method that assigns `self` fields on a `ref` receiver, is
XP3003. An index element (`vv[0]`) cannot be a `mut_ref`:
element reads are copies, so writes through it would be lost
(XP3003). Moving a loop-external value inside a loop — in the
body or in a `while` condition — is XP3004, returning a
`ref`/`mut_ref` to a local, by-value parameter, temporary or
forwarded borrow is XP3005 (summaries make this precise:
`pick(a, b)` returning `b` borrows only `b`, and a pulse
returning a global borrows nothing from its arguments), and
moving a borrowed value — including a local `ref`/`mut_ref`
binding, a `probe` payload or a `for` element — into an `own`
parameter, binding, field, payload or return is XP3006.
Borrows cannot be stored (XP3007): `ref`/`mut_ref` may appear
only at a parameter, return or local-binding boundary, never in
a forge field, enum payload, global, generic argument (e.g.
`Vec<ref int>`) or tuple element; stored `own` and function
types that take or return `ref` are allowed. Mutating or moving
a container while iterating it — directly, or while iterating a
Map's `keys()`/`values()` — and using a borrow after its origin
moved are XP3008; iterate a snapshot copy instead. A local
`ref`/`mut_ref` binding is a loan over its origin place, live
until its last use on each path (Polonius-style loan
liveness: a borrow used on only one branch does not block
mutation on the other, and a conditional origin from a
summary-precise call names every possible source place).
Mutating or reassigning the origin while the loan is live
afterwards is XP3020, as is mutating through a local
`mut_ref` loan — a local borrow binding is a snapshot, not
an alias, so that write would be silently lost; mutate the
origin directly or through a `mut_ref` parameter, or bind a
plain copy. A straight-line reassignment of a `mut_ref` loan
issues a fresh loan at that point, judged against the new
origin only (mutating the old origin afterwards is legal);
a reassignment inside a branch or loop does not split;
instead the new origin flows into the loan's origin, so at
the join the loan is judged against the union of the
origins it may borrow on any path — mutating either the
old or the new origin while it is live afterwards is
XP3020. When every branch of an if/else (elif chains
included) reassigns the loan, the pre-branch origin is
killed at the join instead: a fresh loan is issued there
judged against the branches' new origins only, so mutating
the old origin after the join is legal while mutating any
branch's new origin stays XP3020. The same kill applies at
a loop join when the loop is guaranteed to run at least
once — a `for` over a literal non-empty range, or
`while true` — the body definitely reassigns the loan on
every path, and no `break`/`continue` can leave the loop
before the reassignment (a break after the reassignment
is fine: that path has overwritten the loan too):
mutating the pre-loop origin after the loop is legal,
mutating the body's new origin stays XP3020. A loop that
may run zero times keeps the full union. A guaranteed
loop inside a branch or probe arm contributes the same
definite reassignment to that branch, so
`if c { for i in 0..2 { r = b } } else { r = e }` kills
the pre-branch origin at the join, while a `break` before
the reassignment inside the loop blocks the contribution.
Nested joins contribute the same way: a probe with a
wildcard arm inside a guaranteed loop
(`for i in 0..2 { probe c { diverge true -> { r = b }
diverge _ -> { r = e } } }`) and an `unsafe` block inside
a branch or a guaranteed loop definitely reassign on
every path through them, so they kill the pre-join origin
at the enclosing join, while a `break` in a probe arm
before the reassignment, or a probe without a wildcard,
keeps the full union. A `capsule` block is straight-line
for loan purposes, exactly like `unsafe`: a definite
reassignment inside a capsule in a branch arm, a
guaranteed loop or a probe arm, a probe inside a capsule,
or a plain reassignment in a capsule statement kills the
pre-block origin at the block exit, while a `break`
inside the capsule before the reassignment keeps the
full union. Storing an outside-capsule aggregate into
outside storage inside a capsule (`capsule work { r = b }`
with both declared outside) is not an escape — only a
value allocated inside the capsule stored outward is
XP3009. The same kill
applies at a probe join when a wildcard arm guarantees
some arm runs and every arm reassigns the loan: mutating
the pre-probe origin after the join is legal, mutating
any arm's new origin stays XP3020, and a probe without a
wildcard keeps the full union. A branch or arm that
definitely returns never reaches the join, so it is
excluded from these kills: `if c { return } else { r = b }`
and a returning probe arm kill the pre-branch origin when
every remaining branch reassigns, while a `break`/
`continue` that can reach the join with the old origin
blocks the kill. A lambda body is its own liveness region: a loan
declared inside the body is invalidated by a mutation point
inside the same body, while mutating a captured origin inside
the body touches only the snapshot and does not invalidate an
outer loan. A local loan flowing into a placeholder origin
(a `ref`/`mut_ref` parameter, `self`, or a borrow return) —
returned, assigned/stored into a parameter place, or handed
to a callee that stores that parameter — is XP3021, an
illegal subset; placeholder-to-placeholder flow is legal.
`for`
iterates a Vec or a range only: iterating a Map, Set, `str` or
scalar is XP2078, with `keys()`/`values()`/`to_vec()` as the
snapshot spellings. Closures capture by snapshot, including
captured `ref`/`mut_ref` parameters: the closure owns its copy,
later changes to the original do not affect it, and moves
inside a closure never move the outer local. Scalars copy and
never move (including a generic `own T` instantiated with a
scalar type). Container bindings have value semantics on every
backend, and runtime boxes are freed deterministically. This is
not yet a lifetime/aliasing proof — see
`xphage --explain XP3001`.

### Capsules (Lysogen Phase 2)

A `capsule` block is a lexical memory region for related
temporary values — a request, a frame, a parse:

```xphage
pulse handle() {
    shadow total = 0
    capsule request {
        atom users = load_users()
        atom body = build_response(users)
        beam body
        total = body.len()
    }
    beam total
}
```

The name is optional documentation (`capsule { ... }` also
works) and introduces no binding. Aggregate values (`str`,
`Vec`, `Map`, `Set`, forge, enum, closure) allocated inside a
capsule live in an arena and are released in bulk when the
capsule ends — by fallthrough, `break`, `continue` or scalar
`return` — with no per-object free and no garbage collector.
On the LLVM and Lysogen backends the arena is the runtime
allocator for those values; on the transpiler and XIL backends
the same scope frees C++ values deterministically at the
capsule boundary. Semantics are identical on every backend.

Nothing aggregate may escape a capsule (XP3009): assigning or
returning one to storage declared outside, pushing one into an
outer container, passing one to a pulse that stores it beyond
the call, to an `extern` function, or to `task_spawn`, and
starting `quantum`/`absorb` inside a capsule are all rejected
with a teaching fix. Scalars and output cross freely, and
compound `str` append (`out += body`) copies bytes into the
target's own buffer, so it is allowed. Capsules nest; an inner
capsule's aggregates may not escape into the outer capsule
either. `xphage --allocation-report file.xp` prints how the
compiler classified every aggregate binding (no-escape,
capsule, caller-escape, global-escape, thread-escape,
ffi-escape), the allocation strategy that follows, and each
binding's region (capsule name and depth) — the automatic
escape inference behind the model, with no lifetime
annotations in ordinary code.

Pulses are region-polymorphic by inference: each aggregate
parameter is quantified over its own region (`self` over
`rself`), and the compiler infers from the body where an
aggregate result lives (caller's region for a fresh value, the
parameter's region for a forwarded one), whether the pulse
allocates into the caller's region, and whether it stores a
parameter beyond the call or into another parameter's region.
`--allocation-report` prints these signatures, e.g.
`pulse fill: forall r0. (mut_ref Vec<str>@r0, int) -> void`.
The same helper therefore runs unchanged outside a capsule,
inside any capsule, and inside an automatic-capsule loop.
A let-bound lambda literal that is never reassigned gets an
inferred region summary from its visible body, like a pulse:
a non-storing closure may read a capsule aggregate in its own
region, while a closure that stores its parameter beyond the
call (into a captured container, a storing callee, or a nested
closure's environment) is XP3009 in a capsule. Reassigning the
binding invalidates the summary. The same holds for a
closure-typed field initialised from a lambda literal in a
`spawn` (`h.score(users)` summarises like the closure it
holds, and copying the whole binding copies the field
summary); reassigning the field invalidates its summary. A
pulse that passes an aggregate parameter to its own closure
parameter gets a conditional store summary (`stores r1 via
closure r0` in `--allocation-report`): at the call site the
closure actually supplied decides — a non-storing literal,
let-bound lambda or closure field may read the capsule
aggregate, forwarding through another pulse's closure
parameter stays conditional, and a storing or unresolvable
closure is XP3009. A pulse whose every return path yields
the same visible lambda literal (directly, through a
let-bound binding, a closure field — `return h.score`, the
field initialised from a visible lambda in a `spawn` — or
forwarded from another maker) records
a closure return summary (`[returns closure]` in
`--allocation-report`): the returned closure keeps its
inferred summary at the call site, whether bound from the
call, called directly (`make_reader()(users)`), or supplied
to a forwarding pulse, while differing or unresolvable
return paths stay unknown. Extracting a closure field into
a binding (`shadow f = h.score`) and initialising a field
from a maker call or another closure field keep the same
summary; a binding or field reassigned on any branch or in
a loop loses it at the join, since it may hold a different
closure there. When every return path yields the same
closure field of the same parameter (`return h.score` with
`h` a parameter, through a let-bound copy or forwarded
from another pulse), the summary is parameter-field
(`[returns closure field r0.score]` in
`--allocation-report`), polymorphic in the caller's
closure: the argument's visible field lambda — from a
binding or a spawn literal — decides at the call site,
and a storing or unresolvable field closure is XP3009. The
method form is the self-field summary
(`[returns closure field rself.score]`): a method whose
every return path yields the same closure field of `self`
(`return self.score`, through a let-bound copy or forwarded
from another method on `self`) is polymorphic in the
receiver's closure, the receiver's visible field lambda
decides at the call site, forwarding through a parameter
receiver (`return h.extract()`) becomes a parameter-field
summary, and a storing or unresolvable receiver field is
XP3009. Both field summaries carry a field path of any
depth, so a closure field of a field — or deeper — works
the same way: `return o.inner.score` is parameter-field
(`[returns closure field r0.inner.score]`), `return
self.inner.score` is self-field, `return
w.outer.inner.handler.score` is parameter-field at four
segments, a nested spawn literal supplies the visible
lambda, extracting `o.inner.score` (or an intermediate
value, `shadow a = o.inner`) into a binding or calling
the deep field in place keeps the summary, supplying a
deep extraction to a parameter-field pulse
(`via(w.outer.inner.handler)`) resolves against it, and
reassigning any prefix of the path (`o.inner`,
`w.outer.inner`, or the field itself) with a visible
value installs the new summary (below), and with an
unresolvable value kills it. A method whose every
return path yields exactly `self` and a pulse whose every
return path yields exactly one parameter (directly, through
a let-bound copy, or forwarded from another such call)
record a returned-receiver summary: the result is the
supplied value itself, so its closure fields keep their
summaries across the call — `shadow a = h.me()` then
`a.score(users)`, `pick(h).score(users)` chained directly,
a deep supplied extraction
(`pick(w.outer.inner.handler).score(users)`), a deep chain
above the call (`pickw(w).outer.inner.handler.score(users)`),
or forwarded through another pulse's parameter all resolve
against the supplied field closure, while mixed return
paths, a mutated receiver/parameter, a field store before
the return, or an unknown call stay conservative (XP3009
for a capsule aggregate). A straight-line reassignment of
a closure field (`h.score = |v| v.len()`, nested
`o.inner.score = f`, into `self`'s field inside a method),
of a whole binding (`g = spawn Handler { ... }`), or of a
closure binding installs the new value's visible summary,
so the reassigned field may read a capsule aggregate when
the installed closure does not store it; a storing closure
installed the same way stays XP3009. A reassignment inside
a branch, probe arm, loop, lambda body or short-circuit
operand installs nothing — the other path may hold a
different closure at the join — so the summary stays
conservative there. A callee with no inferred summary — an
unknown method, foreign code — is an unknown region boundary:
passing it an aggregate allocated inside a capsule is XP3009
(it may store the value beyond the call), while scalar
arguments and values from an outer region cross freely. This
is summary-based inference over the whole program, not a
mechanized proof; a closure whose body is not visible at the
call site and foreign code behind a contract remain trusted
boundaries, named as such in the report.

### Generational handles (Lysogen Phase 3)

Tree ownership cannot express graphs, scenes, entity worlds or
UI node trees, where objects reference each other in cycles.
For that, `~link "world"` gives a generational handle: a small
copyable value (slot index + generation + world tag) naming an
object owned by a `World<T>` slot table. No lifetime
annotation, no raw pointer, no GC, no reference counting.

```xphage
~link "world"

shadow world: World<Player> = world_new<Player>()
atom player = world_add(world, spawn Player { health: 100 })
atom maybe = world_get(world, player)     // Option<Player>
atom p = world_require(world, player)     // panics if stale
world_update(world, player, |p: Player| -> Player { ... })
world_remove(world, player)
atom gone = world_get(world, player)      // Option.None
```

Removing a value bumps its slot's generation, so every older
handle to that slot is stale forever — even after the slot is
reused by a new value. A stale handle never reads the new
occupant: `world_get` returns `Option.None`, `world_alive`
returns `false`, `world_set`/`world_update`/`world_remove`
report failure, and `world_require` panics naming the handle.
Each world carries a unique tag and every handle carries its
world's tag, so a handle presented to a different world is
rejected the same way. `Handle<Player>` cannot be passed where
`Handle<Enemy>` is expected (XP2013). Values are read by copy;
use `world_set` or `world_update` to change them, so two
handles never yield two mutable aliases of one slot. Also:
`world_len`, `world_is_empty`, `world_clear` (stales every
outstanding handle), `world_handles` (snapshot of live
handles), `handle_null<T>()`, `handle_is_null`, `handle_eq`.
The module is ordinary XPhage source, so semantics are
identical on transpiler, XIL, LLVM and Lysogen.

### Trust zones (Lysogen Phase 4)

The tri-modular file types are also trust zones — each zone
holds only the capability it needs:

| File | Zone | Capability |
|---|---|---|
| `.xh` | Logic | Declarations and pure logic. No FFI, no `unsafe`/raw pointers, no shell/env/filesystem/network. |
| `.xui` | UI | Declarative screens and `flux` state. Same limits as Logic; no mutable alias in or out of a pulse signature. |
| `.xp0` | Engine | Full capability: `extern` FFI, raw buffers, `unsafe`, platform shell — behind safe pulse signatures. |
| `.xp` | Beginner | All layers in one file, every capability allowed. |

Data crosses a zone boundary by value copy, `own` transfer,
immutable `ref` share, generational handle, or an Engine-zone
FFI capsule. A `mut_ref` parameter into Logic is a declared
lend and stays legal (the standard library API uses it);
returning `mut_ref` from Logic/UI, or taking `mut_ref` into
UI, would hand another zone a mutable alias it does not own.

Findings are coded XP3010 (FFI outside Engine), XP3011
(`unsafe`/raw pointer), XP3012 (ambient authority:
`bypass`/`proc`/`env`/`glob`/`ether`), XP3013 (declaration in
the wrong layer) and XP3014 (mutable alias crossing), each
with `xphage --explain XP301x`. They are **warnings by
default** and silent in `.xp`/`.xp0`, so existing projects
keep building unchanged. When a project is ready to enforce
the boundary, `--zone=strict` promotes every finding —
including in `.xp` — to an error; `--zone=off` silences them.
`xphage --unsafe-report logic.xh app.xui main.xp0` prints the
unsafe surface per file and zone (extern declarations and
calls, `unsafe` blocks, raw pointers, ambient authority,
`flux`, zone-crossing calls) so the trusted surface can be
audited at a glance. Standard-library modules are that
trusted implementation layer: their extern surface is counted
in the report, never warned about, and calling a stdlib
extern API such as math `sqrt` is ordinary API use. The check
is syntactic, runs identically before every backend, and adds
no runtime cost to generated code.

### Layout and check elimination (Lysogen Phase 5)

The programmer writes meaning; the compiler controls physical
layout. Native aggregates are one 8-byte word per field or
payload in declaration order on every backend, and fields are
never reordered — so a forge crossing an `extern` boundary
keeps a stable C layout (declaration order with C alignment
and padding), and a stored serialization format cannot drift
between compiler versions.

Small values stay inline: a fresh `Vec<T>` keeps its header
and first 8 elements in one allocation (the element stream is
16-byte aligned, SIMD-friendly; growth moves to its own block
and a clone is one allocation), and a `str` keeps its header
and buffer in one allocation with capacity at least 16.
`World<T>` is a struct-of-arrays slot table — slots,
generations and free list are separate columns, so the hot
generation check streams its own cache lines.

`xphage --layout-report file.xp` makes the layout visible:
bytes and cache lines per forge/enum, per-field offsets with
the program's own access counts, hot/cold split candidates
for large forges with cold fields, array-of-structs to
struct-of-arrays candidates where a `Vec<Forge>` is swept
field by field, the stable FFI contract of extern-crossing
forges, and how many bounds checks were proven redundant.

Check elimination is proof-based, never assumed. A Vec index
bounds check is removed only when a dominating guard against
`v.len()`, a counted loop, a non-negative index proof, or an
earlier checked access of the same pair proves
`0 <= i < v.len()` — and any intervening call or shrink kills
the proof, so an unproven index keeps its exact panic
contract on every backend. Fresh single-use aggregate values
move instead of cloning on the native backend. Sized-integer
overflow wraps by design; generation checks stay until a
proof can remove them.

### Concurrency: tasks (OS threads)

`~link "task"` spawns real OS threads running `pulse() -> int`
closures: `task_spawn` / `task_join` (the int is the result),
bounded int channels with backpressure (`task_channel`,
`task_send`, `task_recv` -> `Option`, `task_close`), an atomic
int (`task_atomic`, `task_atomic_add` returns the new value,
`task_atomic_cas`), a closure-guarded mutex (`task_with_lock` —
the unlock cannot be forgotten), and `task_map_int`. Misuse
(double-join, self-join, send-after-close, recursive lock,
use-after-free) panics by name. Identical on transpiler, XIL and
LLVM and Lysogen (including the `Option`-returning
`task_recv`). This is threads,
not async/await: blocking calls block their task, there is no
event loop or async/await runtime, a panic in any
task exits the process (101), and unjoined tasks die
unspecifiedly at process exit — join before `main` returns.
Shared mutable captures/globals need a mutex/atomic/channel.

### Echo structured concurrency and FFI safety (Lysogen Phase 6)

`EchoScope` is a nursery: children spawned with
`echo_scope_spawn(scope, work)` belong to the parent scope,
and `echo_scope_join(scope)` waits for every child in spawn
order, frees each one and returns the results — no child
outlives its parent. `echo_scope_cancel_join(scope)` signals
cooperative cancellation to all children first, then joins
and frees them deterministically. The compiler derives a two-bit
Send/Sync summary for every type — fields, collection elements,
generic arguments and closure captures recurse, no annotation
is written. A child touching a mutable global or `flux`
(also through a method call) is XP3015; capturing a non-Send
value (a raw pointer anywhere inside, an inferred or returned
aggregate containing one, a generic argument instantiated
non-Send) or a `ref`/`mut_ref` alias is XP3016; sharing a
non-Sync value — a closure whose environment mutates captures
called from several tasks, a `task_map_int`/concurrent-HTTP
work closure mutating a capture, a closure-typed field — is
XP3019. Snapshot captures, read-only shared closures,
immutable globals, channels, atomics, mutexes and
generational handles cross freely.

An `extern` pulse may declare its boundary:

```xphage
extern "C" pulse read_buf(p: *mut u8, n: int) -> int
    contract { nonnull(p) length(p, n) owner(caller)
               free(none) thread(safe) callback(scoped) }
```

A malformed contract, or a call site that provably violates
it (literal null into `nonnull`, negative length, or a
`thread(main)`/`thread(unsafe)` extern called from a child
task), is XP3017; a pointer/callback extern with no contract
warns XP3018.
`~link "ffi"` guards the runtime side: a stored callback
wrapped with `ffi_callback_new` stops running its work after
`ffi_callback_revoke` (late calls return -1), and
`ffi_require_len` / `ffi_require_nonnull_word` check wrapper
values at run time. `--unsafe-report` counts FFI contracts,
uncontracted pointer/callback externs and spawn sites per
zone. Cancellation stays cooperative, a child panic still
exits the process, and a closure forwarded through a
parameter (or read out of a field/collection and spawned
directly), foreign code behind a contract, and stdlib
internals are trusted boundaries — the Send/Sync derivation
is structural relative to those leaves, not a mechanized
proof.

### Formal core and profile-guided optimization (Lysogen Phase 7)

The last Lysogen phase adds two things: a formal core for the
language, and profile-guided layout/allocation (PGO).

The formal core (`docs/formal-core.md`) is a small, precisely
defined subset of XPhage — `int`/`bool`/`str`/`Vec<int>`/`unit`
and a forge record with scalar fields (widened in v0.3.2, with
the XP3005 return-origin rule),
`let`/sequence/assign/`if`/`while`/`probe`/`capsule`, and
`own`/`ref`/`mut_ref`/`plain` calls — with typing and ownership
rules (XP3001 use-after-move, XP3002 borrow conflict, XP3003
write through `ref`, XP3004 move in a loop, XP3009 capsule
escape) and a small-step operational semantics. It is
executable: `make check-formal` generates random well-typed
core programs, steps them on the abstract machine checking the
progress/preservation invariant after every step, translates
each program to `.xp`, and requires every backend's output to
agree with the machine. Honest limits: the core is a subset,
the proof is a sketch checked by generated programs — not a
mechanized (proof-assistant) proof — and the backends are
differentially tested, not verified. XPhage does not claim
Rust-level proven safety.

PGO is a two-step workflow, the same shape as LLVM/rustc PGO:

```
xphage build --pgo-generate=app.xprof -o app-train app.xp
./app-train            # representative workload; writes app.xprof on exit
xphage build --pgo-use=app.xprof -o app app.xp
```

The training binary counts pulse entries, probe-arm hits, and
Vec spawn/push sites, plus runtime allocation counters
(`vec_new`, `vec_reserve`, capsule entries and peak capsule
bytes). The guided rebuild applies only semantics-preserving
transforms, on the shared AST before any backend sees it, so
every backend gets the same guided program:

- **Vec presize** — a Vec whose average final length in
  training was large gets a `reserve(avg)` right after its
  spawn, replacing the growth reallocations with one
  allocation.
- **Probe-arm reorder** — literal arms are sorted hot-first
  (wildcard last), so the common case pays fewer comparisons.
  First-match semantics is unchanged.
- **Hot-pulse layout** — top-level pulses are ordered
  hot-first for instruction-cache locality.

`xphage --pgo-use=app.xprof --layout-report app.xp` is the
allocation/cache report: hot pulses, allocation counters,
capsule peak working set in cache lines, probe order with hit
counts, and each Vec presize with its byte/cache-line cost and
the growth reallocations it avoids. A stale profile is safe:
sites that no longer match keep their un-guided form, and a
profile that matches nothing warns. Limits: allocation
counters count `xprt` runtime allocations (the C++ backends'
generated containers are not counted), training needs a
representative workload and pays counter overhead, presize
needs a single spawn site per Vec, and arm reorder applies to
literal arms only. `Vec.reserve(n)` is also available
directly in code on every backend: exact-fit capacity hint,
a no-op when `n` is non-positive or below the current length.
Training counters are compile-time site ids with a plain
increment per hit (profile format v2; v1 profiles still load),
so training overhead is a small multiple of the un-guided run
rather than an order of magnitude — measured per backend in
`benchmarks/RESULTS.md`.

### Lysogen deepening (v0.3.2)

- **Automatic capsule placement.** A loop whose aggregate
  bindings provably never escape the iteration (region
  inference: no store into outer storage, no unknown or
  storing callee, no return/break value carrying an aggregate;
  calls to region-safe helper pulses/methods qualify by their
  inferred region summary)
  is wrapped in an implicit capsule, so per-iteration
  allocation churn becomes arena allocation with bulk release.
  A profitability bound keeps a single large scalar `Vec` on
  the heap, where arena growth copies measured slower.
  `--allocation-report` lists placements, `-v` prints them,
  and `--no-auto-capsule` opts out. Semantics never change:
  when in doubt, the loop is not wrapped.
- **Container round-trip provenance.** Storing a borrow into a
  container or field and reading it back no longer launders
  its origin: returning a `ref` to a container element, or to
  a value stored from a local, is XP3005 on every backend
  (element reads are copies, so such a borrow would dangle).
  Owning the element copy remains legal.
- **Bounds-check elimination, deepened.** A proven index fact
  now survives a call to a known pulse whose summary proves
  it cannot mutate the guarded storage (facts about
  `ref`/`mut_ref` arguments still die), and a counted loop
  `while k < 100 { v[k] }` under a dominating `100 <= v.len()`
  proof needs no per-iteration check. The panic contract is
  unchanged where no proof exists; `--layout-report` counts
  eliminated vs total checks.
- **Lysogen register allocation.** Int-like values are cached
  write-through in callee-saved registers (x86_64 rbx/r12–r15,
  AArch64 x19–x26) by linear-scan allocation over liveness
  intervals; the frame slot stays coherent, so spilling is
  simply not caching. `XPHAGE_NO_REGALLOC=1` disables it for
  A/B measurement.
- **Formal core widened.** The core now covers `str`, a forge
  record with scalar fields, and the XP3005 return-origin
  rule, with 186 negative-fuzz and 200 mutation-fuzz programs
  guarding the checker. Still a subset with a proof sketch —
  not a mechanized proof, no Rust-level claim.

### async / await

A trivial `async pulse` + `await` compiles and runs on the C++ backend,
but async is not covered by the golden suite and has no runtime scheduler
story yet — treat it as **experimental**, not a documented feature.
For concurrency today, use tasks (above).

### yield — NOT working

`yield` in a pulse currently generates code that does not compile
(`co_yield` is emitted without coroutine support). Generators are
**roadmap**; do not rely on `yield`.

### vortex / finally — cleanup on every exit

`vortex { ... } finally { ... }` runs the finally block on every
exit path out of the vortex block — fallthrough, `return`, `break`,
`continue`, and `?` propagation — on every backend, golden-tested in
`tests/golden/control/vortex_finally.xp`. The return value is
computed before the finally block runs, names in the finally block
resolve in the enclosing scope, and a `return`/`break`/`continue`/`?`
escaping the finally block is rejected (XP2079) instead of silently
replacing the exit already in flight. `panic` exits the process and
does not run the finally block. An optional `catch (e) { ... }` may
sit between the two blocks, but catch is transpiler-only today.

### Not documented as working

`quantum`, `glob` results, and `scan` appeared in
earlier versions of this manual with usage claims that could not be
verified against the current compiler (a `quantum { ... }` block produces
no observable execution; `glob` returns a value whose element access does
not type-check through the usual `Vec` methods). They are removed from
this manual until tests prove them.

---

## Standard Library

Imported with `~link "<name>"` — the only form; there are no path-style
imports (`~link io/file` does not exist). Module names: `core`, `string`,
`math`, `io`, `os`, `process`, `clock`, `filelock`, `signal`, `mmap`, `collections`, `algo`, `json`, `net`, `crypt`, `task`, `gfx`, `csv`, `regex`, `datetime`, `world`, `ffi`, `ai`, `solver`.
Full, measured status: `library/README.md`.

| Module | `~link` | Status / key exports |
|--------|---------|----------------------|
| Core | `"core"` | `Option`, `Result`, `Ordering`/`cmp_*`, `Default`/`Clone`/`Display`/`Debug`, checked numeric helpers, `fmt_*` |
| IO | `"io"` | `io_read`, `io_write`, `io_exists`, path helpers, `input`, `print`/`eprint` (`beam` prints with a newline); fallible calls return `Result<_, IoError>` |
| Math | `"math"` | libm via `extern "C"` (`sqrt`, `pow`, `sin`, …), min/max/clamp, gcd/lcm, `Vec<float>` statistics returning `Option`, explicit-state `Rng` |
| String | `"string"` | `str_trim/upper/lower/split/join/replace`, `str_parse_*` returning `Result` (ASCII only) |
| Regex | `"regex"` | Thompson NFA (Pike VM) in XPhage: `regex_compile`/`regex_find`/`regex_find_all`/`regex_replace_all`/`regex_split`, captures, classes incl. POSIX (ASCII), flags `i`/`m`/`s`; Unicode codepoint matching over UTF-8 (`\d`/`\w`/`\s` are Unicode categories, `\u{...}` escapes, `\b`/`\B` boundaries; offsets stay byte offsets); linear-time matching, no backreferences/lookahead (compile errors by name) |
| DateTime | `"datetime"` | UTC `DateTime`/`Duration` in XPhage over the `os` clock: ISO 8601 parse/format with fixed offsets, strftime-style `datetime_format`, weekday/day-of-year, arithmetic; no timezone database |
| CSV | `"csv"` | RFC 4180 `csv_parse`/`csv_stringify` + header records, `Result<_, str>` |
| JSON | `"json"` | `json_parse` -> `Result<Json, JsonError>` (position + message), `json_stringify` / `json_stringify_pretty` (sorted keys), constructors/builders, `Option` accessors, `json_equal`; numbers are `float` with the documented 6-significant-digit rule |
| Collections | `"collections"` | Typed generic helpers over builtin `Vec`/`Map`/`Set`: `map_get` (returns `Option`), `set_union/intersect/diff`, `vec_sorted/dedup`, `freq_of`, `group_pairs` |
| OS | `"os"` | `os_platform`, `os_env_get/set`, process/cwd, UTC time, program arguments (`os_argc`/`os_arg`/`os_args`; index 0 is the program name). Signals live in `signal` |
| Process | `"process"` | argv subprocesses, no shell: `proc_run`/`proc_run_stdin`/`proc_run_timeout` -> `ProcResult` (code or `-N`, stdout+stderr captured separately and exactly, binary-safe), `proc_spawn`/`proc_communicate`/`proc_wait`/`proc_try_wait`/`proc_kill`; a missing program is `Err(not_found)` at spawn, never exit 127. POSIX only — Windows/WASI spawn is `Err(other)` |
| Clock | `"clock"` | monotonic time for intervals/timeouts (never stepped by NTP, unlike the `os` wall clock): `clock_now` -> `Instant`, `clock_elapsed_ns/us/ms`, `clock_monotonic_ns/us/ms`, deadlines (`clock_deadline_after_ms`, `clock_remaining_ns`, `clock_expired`, `clock_sleep_until`), precise `clock_sleep_ns`/`clock_sleep_us` (at-least, EINTR-resumed on POSIX; QPC on Windows), `clock_resolution_ns`. Epoch unspecified — only differences mean anything |
| FileLock | `"filelock"` | advisory whole-file locks between processes (`flock` POSIX / `LockFileEx` Windows): `filelock_exclusive`/`filelock_shared` blocking, `filelock_try_*` contention as `Ok(None)`, `filelock_*_timeout` monotonic deadline, `filelock_release` exactly once, `filelock_probe` snapshot. Advisory on POSIX, local files only, WASI `Err(other)` |
| Signal | `"signal"` | OS signals as pollable counters, never handler callbacks: `signal_watch`/`signal_pending`/`signal_take`/`signal_wait_timeout`, shutdown pair (`signal_watch_shutdown`/`signal_take_shutdown`, SIGINT+SIGTERM), `signal_ignore`/`signal_default`/`signal_raise`, canonical `SIGNAL_*` ids (no KILL/STOP — uncatchable). Counts are deliveries observed (standard signals coalesce); Windows SIGINT/SIGTERM only, WASI `Err(other)` |
| Mmap | `"mmap"` | Memory-mapped files, bounds-checked byte access, no raw pointer escapes: `mmap_open_read`/`mmap_open_read_write`/`mmap_create` (exact-length truncate), `mmap_len` fixed at open, `mmap_get`/`mmap_set`, `mmap_read_slice`/`mmap_write_slice` binary-safe windows, `mmap_flush` (`msync`), `mmap_close` exactly once (syncs first). Empty files refused; external truncation under a live mapping is a documented SIGBUS hazard (pair with `filelock`). POSIX only — Windows/WASI `Err(other)` |
| Algo | `"algo"` | merge sort/bounds/quickselect, prefix sums, binary heap/priority queue, union-find, graph BFS/DFS/topo/Dijkstra, KMP search; XPhage source, identical on every backend |
| Task | `"task"` | OS-thread concurrency: `task_spawn`/`task_join`, bounded int channels, atomic int, closure-guarded mutex, `task_map_int`, Echoes with cooperative cancellation, typed `EchoStr`/`EchoFloat`/`EchoBool` results and `EchoAgg<T>` aggregate results (explicit type argument at spawn; threads, not async/await) |
| Network | `"net"` | TCP/UDP sockets, HTTP client + server (incl. `url_parse`/`http_get_url`/`https_get_url`, `http_request_follow` redirects, `http_server_serve_concurrent` one-task-per-exchange), TLS/HTTPS (OpenSSL loaded at runtime, verification on by default), WebSocket client/server (RFC 6455, `ws_*`/`wss_*`), HTTP keep-alive connections and a `CookieJar` (RFC 6265 rules), readiness-based async IO; payloads are binary-safe (embedded NULs round-trip); fallible calls return `Result<_, IoError>` |
| Cryptography | `"crypt"` | **Real in v0.1.1** — SHA-256/512 (SHA-1/MD5 legacy), HMAC-SHA256, AES-256-GCM, RSA OAEP/PSS, Ed25519, X25519, secure random, UUID v4/v7, hex/base64/base32; OpenSSL EVP loaded at runtime, never hand-rolled, loud panic if OpenSSL 3/4 is absent. `argon2_*`/`bcrypt_*`/`hash_blake3` were removed, not declared |
| Graphics | `"gfx"` | Window + 2D drawing + basic GL triangles over SDL2/OpenGL loaded at runtime (no link dependency; `gfx_available()`/`gfx_last_error()` when SDL2 is absent); packed-int colors, keyboard/mouse, pixel readback, bitmap-font text (`gfx_text`), BMP image load/blit, PCM WAV audio; Vulkan enumeration + compute buffers and offscreen rendering (`gfx_vk_*`, runtime-loaded loader, named error without a driver; embedded or custom SPIR-V compute/fragment shaders, render-target pixel readback; no window swapchain yet). Basic binding, not Fusion UI |
| World | `"world"` | Generational handles (Lysogen Phase 3): `World<T>` slot table + `Handle<T>` (index+generation+world tag), `world_add/get/require/remove/set/update/alive/clear/handles`, stale/foreign handle detection through `Option` or a named panic; XPhage source, identical on every backend |
| FFI | `"ffi"` | FFI contract guards (Lysogen Phase 6): callback lifetime guard (`ffi_callback_new/fn/revoke/alive/free`, late call after revoke returns -1), runtime length/nonnull checks; extern `contract { ... }` clause checked as XP3017/XP3018 |
| AI/ML | `"ai"` | **Declared only** — no implementation yet |
| Solver | `"solver"` | **Declared only** — placeholder |

---

## Fusion UI and declarative `.xui`

Fusion UI is XPhage's own GPU UI framework (no JVM, no Compose, no
HTML), developed in its own repository
([xphage-lang/fusion-ui](https://github.com/xphage-lang/fusion-ui))
and not part of the standard library. The compiler lowers
declarative `.xui` screens natively: a `fusion Name { ... }` block
with `Scaffold` slots, `Orbit`/`OrbitH`/`Signal`/`Mesh` layout,
`Vision`/`Trigger`/`Input`/`Toggle`/`Slider`/`Image`/`Spacer`/
`Divider`, `weave()` modifier chains, `atom` styles and
`flux` + `emit`/`absorb` compiles directly to Fusion engine
builder-API calls on every backend, and the compiler's dependency
observer re-renders exactly the flux-bound `Vision` nodes whose
flux changed — no hand-written update pulse.

The professional vocabulary (v0.2.2, XPhage-style) adds `forge`
components with props, `probe`/`diverge` conditional rendering,
`repeat` list rendering, `BeamBar` (app bar), `NavOrbit`
(tabs/bottom navigation), `Stream` (lazy virtualised list),
`Veil` (dialog), `Rise` (bottom sheet), `Fan` (menu), `Tick`
(checkbox), `Choice` (radio), `PulseBar` (progress), `Tag`
(chip), `Halo` (avatar), `Beacon` (badge), `Probe` (search
field) and `Glyph` (vector icon), plus weave modifiers
`.type(...)`, `.font_size()`, `.font_weight()`,
`.letter_spacing()`, `.theme(...)`, `.shadow()`, `.elevation()`,
`.alpha()`, `.rotate()`, `.scale()`, `.translate()`,
`.disabled()`, `.keyboard()` and `.multiline()`. `Divider`
lowers to the real engine divider. Vocabulary the lowering
cannot express yet is a hard `XP2100` error naming the
construct, never a silent approximation. XPM builds full `.xui`
apps (`xpm new --template=fusion`, then `xpm run`) against the
`fusion-ui` package. There is no Fusion release yet: it ships
when a stable version builds real Android and web apps.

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
xphage --backend=lysogen <file>  Lysogen (x86_64/AArch64 ELF, no LLVM/C++)
xphage --explain XP3001        Long-form diagnostic explanation
xphage --allocation-report <file>  Lysogen escape-class report
xphage --unsafe-report <file>  Lysogen trust-zone unsafe-surface report
xphage --layout-report <file>  Lysogen layout + check-elimination report
xphage build --pgo-generate=<profile> <file>  Training binary (writes profile on exit)
xphage build --pgo-use=<profile> <file>       Profile-guided rebuild (PGO)
xphage build --no-auto-capsule <file>  Disable automatic capsule placement
xphage --explain               List explainable diagnostic codes
xphage fmt [--check] <files>   Format (idempotent, stdlib style)
xphage doc [--check-examples] <files>  API docs from /// comments
xphage lsp                     Language server over stdio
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
| Lysogen | AST → XPIR → XCU object → native binary (no LLVM, no C++; own linker for x86_64 Linux glibc/musl and AArch64 Linux glibc/musl, Android, FreeBSD, NetBSD and OpenBSD — macOS/Windows/DragonFly and x86_64 BSD/Android use the system linker driver; unsupported constructs are a hard error naming the construct, never a silent fallback; `tests/native/`) |
| LLVM | AST → LLVM IR → native binary (build with `make LLVM=1 LLVM_ROOT=<dir>`) |

Roadmap (not implemented): Vulkan/Metal/D3D12/WebGPU Fusion backends and a Vulkan window swapchain, async/await runtime, generic nexuses with
associated types, dynamic dispatch (`dyn`), NPU/GPU `accelerate`,
bare-metal/no-std mode, self-hosting. `ai` and `solver` remain
declared-only. See `docs/STDLIB_ROADMAP.md` for the measured
prerequisite list.

### Diagnostics

Errors carry a stable `error[XPxxxx]` code, a source span with
carets, and help text. `xphage --explain XPxxxx` prints the
long-form explanation (meaning, minimal example, fix);
`xphage --explain` lists every explainable code.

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

The LLVM backend is version-guarded for **LLVM 16–23** and
verified on **LLVM 18.1.3 and 23.1.7**
(`make LLVM=1 LLVM_ROOT=<dir containing include/llvm-18>`, or
`LLVM_VERSION=23` for the 23 tree).
