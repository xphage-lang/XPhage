# Sized numeric types

A language extension (the book defines only `int`, `float`, `bool`, `str`).
Implemented by the lexer (literals), `compiler/xphage_sema/src/numeric_types.cpp`
(typing, diagnostics, annotations) and all three backends. The extended types
(`decimal`, `bigint`, SIMD lanes) are implemented by the transpiler backend
and by xpcompiler's XIL, LLVM and Lysogen backends (see below).

## Types
`i8 i16 i32 i64 isize` · `u8 u16 u32 u64 usize` · `f32 f64`, with the aliases
`int = i64`, `float = f64`, `byte = u8`. `isize`/`usize` are 64-bit. These names are
ordinary identifiers (a variable called `byte` is still legal).

## Literals
`42`, `1_000`, `0xFF`, `0b1010_1010`, `3.14`, `1e-9`; optional suffix `i8 … usize f32 f64`
(`255u8`, `1.5f32`, `0xFFu32`). An unsuffixed integer literal takes the type its
context expects (declaration, parameter, return type, field, the other operand) and must
fit it (`XP2051`); with no context it is `int`. An integer literal may stand where a float
is expected (`atom x: f32 = 3`). Hex/binary literals up to 2^64-1 are accepted for `int`
(they wrap, as before).

## Rules
* **No implicit conversion** once a sized type is involved (`XP2050`): operands,
  comparisons, assignment, arguments, returns and field initializers must have the same
  type. Convert with `cast(x, T)`. `int`↔`float` mixing with no sized type involved is
  unchanged.
* Integer arithmetic **wraps** (two's complement) at the type's width. Shifts mask the
  count to the width (`XP2053` for a float operand or count). Unary `-` on an unsigned
  type is rejected (`XP2052`). Division by zero is the platform's (unchanged).
* `cast(x, T)`: int→int wraps/extends by the **source** type's signedness; int→float rounds
  to nearest; float→int truncates toward zero and **saturates** (NaN → 0); float→float rounds.
* `beam`/f-strings print every integer as a number (`u8` is not a character), `f32` like
  `float` (6 significant digits).
* FFI: `extern "C"` signatures use the exact C widths (`i32`, `usize`, …); `str` is marshalled
  to `const char*` on every backend.
* Compound operators: `+= -= *= /= %= &= |= ^= <<= >>=`.

## What the typer annotates (for backend authors)
Runs after monomorphization (generics are concrete): `attrs["ty"]` on sized expressions,
`attrs["opty"]` on operators/assignments (the type their operands share), `attrs["from"]` on a
cast, `attrs["var_ty"]` on a `for` whose variable is sized; an un-annotated declaration of
sized type gets its `extra` filled in. Type names are canonicalized in place.

## `char` and text

`char` is a Unicode scalar value (U+0000..U+10FFFF without the surrogates), 32 bits. Literals:
`'a'`, `'\n'`, `'\u{1F600}'`, `'é'`; the escapes `\n \r \t \0 \\ \' \" \{ \xNN (<= 0x7F) \u{H..}` also work
in string literals. A `char` never converts implicitly: comparisons need two chars (`XP2050`),
arithmetic and `-`/`~` are not defined (`XP2055`: compute on `cast(c, u32)`). `cast(int, char)`
turns anything that is not a scalar value into U+FFFD; `cast(char, int)` zero-extends; casts between
`char` and floats/bool are rejected (`XP2056`). `beam`/f-strings print the UTF-8 encoding.

`str` is UTF-8 text with five primitives, the only methods it has (`XP2057` for any other, `XP2058`
for a wrong argument count). Each is a call of an `xp_str_*` intrinsic that every backend provides:

| method | result | |
|---|---|---|
| `len()` | `int` | length in bytes |
| `byte_at(i)` | `u8` | the byte at index `i` |
| `char_at(i)` | `char` | the UTF-8 sequence starting at byte `i`, decoded (a bad sequence gives U+FFFD) |
| `char_len_at(i)` | `int` | bytes in that sequence (1..4) |
| `slice(a, b)` | `str` | bytes `[a, b)` |

Out-of-range indices panic. Everything richer (iteration over chars, `find`, `split`, `trim`, `upper`,
`is_alphabetic`...) is library code to be written on these.

## Extended numeric types: `decimal`, `bigint`, SIMD lanes

Three families beyond the machine widths, for exact money/measurement
arithmetic, arbitrary-precision integers, and portable vector lanes.
The design follows the established models — IEEE 754 decimal
arithmetic (sign × coefficient × 10^exponent, correctly rounded,
round-to-nearest ties-to-even), Java's `BigDecimal` (arbitrary-precision
unscaled value plus scale; exact add/subtract/multiply; division needs
an explicit precision policy because it may not terminate), and Rust's
portable SIMD (`std::simd`: fixed lane-count vector types, lane-wise
operations, splat, reductions) — implemented in XPhage's own style.
References: IEEE 754-2019; Java `BigDecimal` API documentation
(docs.oracle.com/javase/8/docs/api/java/math/BigDecimal.html);
Rust `std::simd` documentation (doc.rust-lang.org/std/simd).

### `decimal` — exact base-10
Value = coefficient × 10^-scale, coefficient an arbitrary-precision
integer, so `0.1decimal + 0.2decimal` is exactly `0.3`. Addition,
subtraction and multiplication are exact and scale-preserving
(`10.00decimal / 4decimal` is `2.50`; `5.00decimal.scale()` is `2`).
Division keeps the preferred scale when the quotient terminates and
otherwise rounds to **34 significant digits** (the IEEE 754 decimal128
precision), half-even. `%` is the truncating remainder at the larger
scale. Equality and ordering are numeric (`5decimal == 5.00decimal`);
hashing agrees with equality. `quantize(n)` / `set_scale(n)` round
half-even to exactly `n` fractional digits. Methods: `to_str()`,
`scale()`, `quantize(n)`, `set_scale(n)`, `abs()`, `sign()`,
`is_zero()`, `to_float()`, `to_bigint()` (truncating).

### `bigint` — arbitrary-precision integer
Signed, unbounded: `2bigint.pow(100)` is exact. `/` and `%` truncate
toward zero (`-7bigint / 2bigint` is `-3`, `-7bigint % 2bigint` is
`-1`); division by zero panics. Bitwise `& | ^ ~` use the infinite
two's-complement view (`~0bigint` is `-1`); shifts take an `int` count
(negative panics, right shift is arithmetic). Methods: `to_str()`,
`abs()`, `sign()`, `is_zero()`, `bit_len()`, `pow(n)`, `gcd(o)`.

### SIMD lanes — `f32x4`, `f64x2`, `i32x4`, `i64x2`
Portable 128-bit vectors. Construct from lanes (`f32x4(1.0, 2.0, 3.0,
4.0)`) or splat one value (`f32x4(2.0)`). Arithmetic `+ - * / %` and
unary `-` are lane-wise; integer-lane division by zero panics, float
lanes keep IEEE behaviour. Equality is all-lanes, ordering is
lexicographic by lane. `v[i]` reads a lane (bounds-checked panic),
`v[i] = x` writes one. Methods: `lane(i)`, `with_lane(i, x)`, `sum()`
/ `reduce_sum()`, `dot(o)`, `lane_min(o)`, `lane_max(o)`, `abs()`,
`to_str()` (`[1, 2, 3, 4]`). On GCC/Clang the generated code uses the
compiler's vector type, so lane arithmetic is a single SSE/NEON/WASM
instruction; other C++ compilers get an aligned-array fallback with
identical semantics.

### Shared rules
* Literals: suffixes `decimal` / `bigint` (`19.99decimal`,
  `12345678901234567890bigint`), or context — an unsuffixed literal
  takes the extended type its context expects, at full precision
  (`atom price: decimal = 19.99`). A float literal cannot take the
  `bigint` suffix (`XP2054`).
* Construction: `decimal(x)` from `str`/`int`/`float`/`bigint`
  (a `float` converts through its shortest round-trip decimal text,
  never its exact binary expansion; non-finite panics), `bigint(x)`
  from `str`/`int`, lane vectors from 1 or N lane values. Invalid
  text panics (`decimal: invalid decimal text`).
* **No implicit conversion** to or from any other numeric type
  (`XP2050`), exactly like the sized types. `cast` converts between
  `int`/`float`/`str`/`decimal`/`bigint` (truncating toward zero where
  a fraction is dropped; `bigint`→`int` saturates); casting to or from
  a lane vector is rejected (`XP2056`) — construct lanes instead.
* Bitwise/shift on `decimal` or lane vectors is `XP2053`; unknown
  methods are `XP2057`, wrong argument counts `XP2058`.
* `beam`/f-strings print plain notation preserving scale.
* FFI: no C ABI layout (`XP2077` in an `extern "C"` signature).
* **Backend support:** the transpiler backend implements these types
  (generated-code preamble in
  `compiler/xphage_codegen_transpiler/include/extended_numeric_preamble.hpp`).
  xpcompiler's XIL backend implements them with the same semantics
  (generated-code preamble in
  `bootstrap/compiler/xpcompiler_codegen_xil/src/numeric*.xh`), and its
  LLVM and Lysogen backends implement them as heap objects over the
  xprt numeric runtime (`xprt/xprt_numeric.c`, linked by the build
  driver when the emitted code references it, loudly when it is
  referenced but not found) with the same semantics, panic messages
  and exit code.

## Not included
Unicode tables (`is_alphabetic`, case mapping), numeric *methods* on the
sized types themselves (`abs`, `pow`, `checked_add`… as method calls — the
`core` module provides the equivalent free functions for `int`:
`abs_int`, `pow_int`, `checked_add/sub/mul/div/neg/abs/pow_int`),
`Vec<u8>` memory packing on the LLVM runtime (elements are stored in 64-bit slots),
overflow-trapping modes.
