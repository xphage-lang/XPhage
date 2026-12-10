# Sized numeric types

A language extension (the book defines only `int`, `float`, `bool`, `str`).
Implemented by the lexer (literals), `compiler/xphage_sema/src/numeric_types.cpp`
(typing, diagnostics, annotations) and all three backends.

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

## Not included
Unicode tables (`is_alphabetic`, case mapping), numeric *methods* on the
sized types themselves (`abs`, `pow`, `checked_add`… as method calls — the
`core` module provides the equivalent free functions for `int`:
`abs_int`, `pow_int`, `checked_add/sub/mul/div/neg/abs/pow_int`),
`Vec<u8>` memory packing on the LLVM runtime (elements are stored in 64-bit slots),
overflow-trapping modes.
