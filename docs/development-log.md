# Changelog

This is the technical record of X-Phage's development. All entries predate
the first stable release, **v0.1.0**: version labels used in older section
headings (the 3.x line and similar) were internal stub milestones, not
shipped releases — see `HISTORY.md`. The entries themselves are the real
record of the work and are kept as written.

---

## [Unreleased — toward v0.1.0]
### Fixed
- **LLVM: `ref` / `mut_ref` forge parameters silently copied the struct** — mutations by the callee were lost (caller state never changed). They are now passed by pointer with copy-in on entry and copy-out before every return (including early returns and the `?` failure path). Regression test: `tests/golden/stdlib/forge_ref_params.xp`; golden suite 138 -> 139 (transpiler 139/139, LLVM 139/139, XIL 137/139 with the 2 known failures unchanged).

### Added
- **`math` module rewritten in XPhage** (`library/math/math.xh`, 89 pulses, all backends): libm via `extern "C"` (23 functions), plain-XPhage helpers (min/max/clamp, gcd/lcm, lerp/smoothstep/map_range, bezier, bit ops incl. `bit_reverse`, `vec2_*`/`vec3_*`), `Vec<float>` statistics returning `Option<float>`, and explicit-state splitmix64 random (`Rng`, `rng_next_u64`/`rng_float`/unbiased `rng_int`/`rng_gaussian`). 305 oracle-generated value-checked cases (`tests/gen/gen_math_tests.py`); golden suite now 145 transpiler / 146 LLVM / 143-of-145 XIL.
### Removed (breaking)
- The C++ `xp_math` prelude (both emitters) and the sema `math_names` list — calling math without `~link "math"` is now an analyzer error.
- String-handle statistics (`*_list(csv: str)`), hidden-state `rand*`, the `Mat4` forge and `mat4_*` declarations (string-handle storage; a typed replacement is impossible on LLVM today), and the false `INF`/`NAN` constants (were 1e308 / 0.0).
### Fixed
- **LLVM: top-level `atom`/`const` scalars silently read as 0** (no storage under an explicit `main`); they are now created in a pre-pass and initialised in main's prologue.
- **LLVM: binding a `Vec<float>` element to an unannotated variable silently made it an integer** (`static_type_of` lacked Vec method result types).

### Fixed
- **XIL: multi-field enum variants (`Point(x,y)`) and several Option/Result instantiations in one program** — the last two known golden failures. Probe lowering now emits one `EnumMatch` per binding with a field index and tuple-aware payload extraction, and each probe binding gets a unique IR name (scoped alias map) so same-named bindings of different types no longer collide in the emitter's hoisted declarations. Golden suite is now fully green on all three backends: 147/147 transpiler, 148/148 LLVM (incl. one LLVM-only check), 147/147 XIL. New tests: `tests/golden/enums/three_field_variant.xp`, `tests/golden/enums/four_instantiations.xp`.

### Added
- **`core` completed** (`library/core/core.xh`, pure XPhage): `Ordering` + `cmp_*`/`partial_cmp_float`, min/max/clamp for int/float/str, `Cmp`/`Default`/`Clone`/`Display`/`Debug` nexuses with impls on primitives, numeric helpers with `checked_*_int -> Option<int>` (overflow documented: plain helpers wrap per NUMERIC_TYPES.md, `pow_int` panics on negative exponent), and minimal `fmt_*`/`fmt_of`/`debug_of`. 708 oracle-generated value-checked cases (`tests/gen/gen_core_tests.py`); golden suite now 151 transpiler / 152 LLVM / 151 XIL, all green. Known gap: instance methods on a `char` receiver do not compile on any backend, so char has no `Clone`/`Display`/`Debug` impl (documented in the module header).
### Fixed
- **LLVM: float `!=` used ordered comparison (FCmpONE)** — `nan != nan` was false on LLVM, true on the C++ backends; now FCmpUNE.
- **LLVM: variables declared inside a loop body overflowed the stack** (allocas emitted per-iteration); declaration allocas are now hoisted to the entry block (12 sites). Regression test: `tests/golden/stdlib/loop_decl_stack.xp`.
- **XIL: integer literals past i64 max emitted without LL/ULL suffix**, leaking a g++ warning into program output; the XIL emitter now suffixes like the AST emitter.

### Fixed
- **LLVM: forge (struct) payloads in enums are now supported** — `Result<T, IoError>` with a forge error was a hard rejection ("enum payload of struct type is not supported"). Forge payloads are stored inline, flattened field by field like nested enums, through the shared field store/load helpers, so construction, probe binding and `?` propagation all work. Self-referential forge payloads get a clear error.
- **`probe` on an Option/Result returned directly by a call now works on both C++ backends** — the monomorphizer only rewrote probe patterns (to the mangled enum name) for identifier subjects, so call subjects fell into non-enum pattern paths (transpiler compared the value to a string; XIL lowered the variant as an operand). A `subject_type_of()` resolver now handles call subjects. The stdlib variable-binding workaround is no longer needed. New golden tests: `enums/forge_payload_result.xp`, `enums/forge_payload_shapes.xp`, `propagate/probe_call_result.xp`, `stdlib/probe_call_result_stdlib.xp`; suite now 155 transpiler / 156 LLVM / 155 XIL, all green.

### Fixed
- **LLVM: forge/enum-typed fields initialised by a construction stored pointer bytes** (SpawnExpr field store bypassed `coerce_value`) — a nested-forge field returned from a function read back garbage, and `probe` on an enum-typed forge field silently matched no arm. Both were silent wrong answers; the field store now uses `coerce_value` like whole-forge values.
- **All backends: by-value type declaration order is now dependency-safe** — a forge using an enum (or another forge) declared later failed or mis-laid-out (XIL/AST transpiler emitted in source order; LLVM laid out with a placeholder slot). XIL and AST emitters now emit types in stable topological order; LLVM pre-creates forge StructTypes before filling bodies.
- **Generic-call inference from computed arguments** (`option_some(x + 1)`) was left unspecialized on all backends while the bare-variable form worked; `infer_arg_type` now resolves identifiers through the tracked `var_types`.
- **Parser: a malformed forge declaration (comma-separated fields) looped forever allocating empty field nodes** — the compiler grew ~500 MB/s and was OOM-killed (~6 GB, ~11 s) without printing its diagnostic. The progress guard is now applied in forge and nexus declaration loops; the error is reported in ~0.015 s with a precise message. Regression tests: `enums/nested_forge_spawn.xp`, `enums/enum_field_forge.xp`, `enums/neg_forge_comma_fields.xp`, `order_independence/order_types_reversed.xp`, `generics/computed_arg_inference.xp`; suite now 160 transpiler / 161 LLVM / 160 XIL, all green.

### Added
- **`io` and `os` rewritten in XPhage with `Result`** — shared `IoError` forge (kind constants 1–8 + `io_error_kind_name()`); every fallible call returns `Result<_, IoError>`, absent-value lookups return `Option`. Native layer is ~35 `xprt_fs_*`/`xprt_sys_*` primitives in libxprt (errno mapped to error kinds); paths, line handling, validated UTC date arithmetic and /proc + /etc/os-release parsing are XPhage. io: 33 public pulses; os: 32 — zero declared-only functions. Generated C++ programs now link libxprt.a. Golden tests `stdlib/io_files`, `stdlib/os_basics`, `stdlib/os_dates` (oracle: `tests/gen/gen_io_os_tests.py`); suite now 163 transpiler / 164 LLVM / 163 XIL, all green.
### Removed (breaking)
- The `xp_fs` C++ io prelude (both emitters) and the sema `io_names` list — io/os without `~link` is now an analyzer error.
- Unimplementable declarations, honestly and documented: argv access (`os_argc/os_arg/os_args` — the generated entry point receives no argv; needs a compiler change), `thread_*`/`Thread`, `Mutex`/`mutex_*`, `atomic_*`, `signal_*` (need function values), `term_*`/`COLOR_*` (no terminal model). io's `env_*` moved to os as `os_env_*`. `os_date/os_time/os_datetime` are UTC (documented).

### Added
- **Typed `collections`** — LLVM runtime `XpHMap`/`XpHSet` in libxprt (open-addressing, int/str keys) plus converged Map/Set/Vec method surface on all three backends, and `library/collections/collections.xh` rewritten as 36 generic XPhage helpers (map/set/vec ops, set algebra, `freq_of`, `group_pairs`). Contracts documented: missing-key `Map.get` panics identically everywhere (module `map_get` returns Option); enumeration order is unspecified (sorted variants shipped); keys are int-family/bool/char/str (float keys are a compile-time error everywhere). Oracle tests via `tests/gen/gen_collections_tests.py`; suite now 171 transpiler / 172 LLVM / 171 XIL, all green.
### Removed (breaking)
- The deprecated string-handle collections API (all handle-based `vec_*`/`map_*`/`set_*`, `queue_*`, `stack_*`, `range*`, `zip`/`enumerate`/`take`/`drop`/`chunk`, higher-order names), its C++ prelude in both emitters (~630 lines), and the sema `collections_names` seeding.
### Fixed
- Generic pulses with qualified container parameters (`mut_ref Vec<...>` etc.) never specialized on any backend (`unify_type` now strips ownership qualifiers); generic-call inference now handles method-call results (`m.keys()`); LLVM records function return source types in the forward-declaration pass and resolves collection method result types for `get`/`get_or`/`set`/Vec accessors.

### Added
- **Command-line arguments**: generated programs on all three backends now receive `argc`/`argv` (captured into libxprt by `xprt_args_init` from the generated main prologue), and `os` provides `os_argc()`, `os_arg(i) -> Option<str>` (None out of range, never a silent ""), and `os_args() -> Vec<str>` — index 0 is the program name as invoked. This reverses the Task 5 removal, which existed only because the entry point received no argv. Golden suite now 173 transpiler / 174 LLVM / 173 XIL, all green.

### Added
- **`json` module** (`library/json/json.xh`, 62 pulses, pure XPhage, all backends): full-grammar parser returning `Result<Json, JsonError>` (byte position + message; strict number grammar, \uXXXX with surrogate pairs, nesting cap 512, duplicate keys last-wins) and a deterministic serializer (compact + pretty, sorted object keys). Representation note (documented in the header): children of Arr/Obj are stored as canonical JSON text because LLVM's Vec/Map slot layer stores one machine word per element, so `Vec<Json>`/`Map<str, Json>` cannot work today — accessors materialize children by parsing. Oracle tests via `tests/gen/gen_json_tests.py` (38 documents, 54 accessor checks, 31 error cases); suite now 176 transpiler / 177 LLVM / 176 XIL, all green.

### Fixed
- **Vec bounds behaviour is now one contract on all three backends.** Before: `Vec.get` out-of-range aborted with a C++ `std::out_of_range` terminate (rc 134) on the C++ backends and silently returned 0/"" on LLVM; `pop` on an empty Vec segfaulted on the C++ backends; `v[i]` silently returned 0 on LLVM even in range and read garbage for -1 on the transpiler. Now get/at/`v[i]`/set/remove_at out-of-range or negative panic with shared messages (`panic: Vec.get: index out of range`, etc., exit 101) and pop on empty panics `Vec.pop: empty Vec` — everywhere. `[]` indexing is implemented as exactly `.get(i)` for Vec receivers; on non-Vec receivers it is a hard error (new diagnostic XP2059). 18 new golden checks; suite now 194 transpiler / 195 LLVM / 194 XIL, all green.

### Added
- **Composite values now work in collections on all backends (Option D).** `Vec<Json>`, `Map<str, Json>`, `Vec<Option<int>>`, `Vec<forge>`, `Set<enum>`, `Map<enum, V>` and nested composites store, retrieve, mutate and pass through functions with identical observable semantics everywhere. On LLVM, composites are boxed behind one isolated conversion pair (`store_element`/`load_element`) with deep-clone value semantics at element and container-parameter boundaries matching the C++ backends; the runtime gained a structural blob-key mode for hash containers (tag+payload words, never raw memory). C++ generated enums/forges gained structural `==`/`!=`/`<`. The scalar fast path and runtime ABI are unchanged; boxes follow the process-lifetime allocation policy.
- **json module migrated to its natural representation** — `Arr(Vec<Json>)`, `Obj(Map<str, Json>)`, with new `json_array`/`json_object` constructors; the canonical-text child workaround is removed. All existing json behaviour (errors, sorted keys, number rules, pretty format) is preserved and covered by the unchanged golden tests plus a new direct-navigation test. Golden suite now 205 transpiler / 206 LLVM / 205 XIL, all green.

### Added
- **Real `net` module.** 16 native `xprt_net_*` socket primitives (POSIX; getaddrinfo connect, listen/accept, timeouts, UDP) under a rewritten `library/net/net.xh`: 26 public pulses, `TcpStream`/`TcpListener`/`UdpSocket`, and an HTTP/1.0 GET client (`http_get`, `http_request`) built only from the TCP layer — zero declared-only. Shared `IoError` kinds extended with 9 `connection_refused`, 10 `timed_out`, 11 `host_not_found`, 12 `connection_closed`; EOF is `Ok("")` from `tcp_recv` and an `Err(connection_closed)` from `tcp_recv_exact` — never a panic or silent default. Golden tests run entirely over single-process loopback (ephemeral ports, byte-verified 6 KB transfer, canned-response HTTP parsing plus a real socket-pair exchange). Documented limits: no TLS, async, HTTP server, or methods besides GET; `str` payloads truncate at NUL, as in `io`. Suite now 208 transpiler / 209 LLVM / 208 XIL, all green.

### Changed
- **Version truthfulness for v0.1.0.** A single source of truth (`VERSION` + `include/xphage/version.hpp`) now drives every emitted version: `--version` prints "X-Phage Language v0.1.0" (was v4.1.0), and the REPL banner, generated-C++ header and IR header agree. `--libs` was audited against `library/README.md` (regex/Mat claims removed; `core`/`solver` added; `crypt`/`ai`/`solver` labelled declared-only). Packaging files, standalone tools and examples corrected; `xphage.pkg` license now matches the tree's AGPL-3.0.

### Added
- **Multiplatform binary distribution via GitHub Releases (Rust-style).** A tag-triggered release workflow builds per-target archives (`xphage-<version>-<triple>.tar.gz`/`.zip` for Linux x86-64, macOS arm64/x86-64, Windows x86-64) on free GitHub-hosted runners and attaches them plus `SHA256SUMS` to the release. Each archive is a self-contained tree: `bin/xphage`, the stdlib `library/` source, and the per-platform runtime binary `xprt/libxprt.a`, with `BUILD-INFO` recording the backends actually built. The compiler now resolves its home relative to the executable when `XPHAGE_HOME` is unset, so an extracted release works from any directory. `scripts/install.sh` is a rustup-style installer (platform detection, checksum verification, installs into the xforge toolchain layout); `RELEASING.md` documents the process and what remains unverified without GitHub/Windows/macOS runners.

## [3.6.0-dev] (string module in XPhage; backend correctness)
### Added
- **`string` module rewritten in XPhage** (`library/string/string.xh`) on the `str`/`char` primitives; no C++ behind it, same source on every backend. ~60 functions: search (`str_find`, `str_find_from`, `str_find_last`, `str_count`, `str_contains`, ...), slicing (`str_slice`, `str_left`, `str_right`, `str_char_at` with negative index), case/trim/reverse/repeat, `str_split` / `str_split_lines` / `str_split_words` (now return `Vec<str>`), `str_join(Vec<str>, sep)`, replace, `str_pad_left/right/center(.., char)`, number<->text (`str_parse_int/float/bool` return `Result`; `str_to_*` panic; `float_to_str_prec`, `str_format_hex/bin`), `str_to_hex` / `hex_to_str` / `str_is_utf8`, `char_is_*` / `char_to_*`. Conventions (byte vs char indices, ASCII-only case mapping, panics) are in the file header.
- `core` module (`Option`, `Result` and `option_*` / `result_*` helpers), `panic(msg)` primitive (stderr, exit 101), `~link` dependencies between stdlib modules.
- Golden suite 126 -> 137, plus ~416 generated value-checked string cases whose expected output comes from a Python oracle.

### Changed (breaking)
- The C++-prelude `string` module is gone (both emitters), with the sema `string_names` / always-available `str_*` whitelist. Calling `str_*` without `~link "string"` is now an analyzer error instead of a link error.
- `str_split` / `str_join` use `Vec<str>` instead of a newline-joined string; `str_pad_*` take a `char`; `str_to_int` etc. panic on bad input (use `str_parse_*`); regex functions (`str_matches`, `str_regex_*`) are removed from the language core.

### Fixed
- **LLVM: `if / elif / else` skipped every `elif`** when an `else` was present (`if n==0 {10} elif n==1 {11} else {12}` gave 12 for n==1).
- **Analyzer: `else` blocks had no scope handling**: a declaration inside `else { ... }` was invisible to the rest of the block, and undefined names there were never reported.
- **C++ backend: unannotated integer bindings were 32-bit** (`shadow n = 0` -> `auto n = 0;`) and wrapped silently past 2^31; integer literals now carry `LL`/`ULL`.
- XIL: `break` / `continue` now work (loop label stack; a `for` has a step block so `continue` still advances); `ref` / `mut_ref` / `own` parameter types map to C++ references and are looked through when classifying a receiver; `Vec.size()` alias; Vec methods on parameters and on `Option.Some(v)` bindings.
- LLVM: variables initialised from a call returning `Vec<T>` keep their element type; an unresolved plain call is an error instead of a silent `0`; `xprt_str_from_char` no longer truncates U+0000.
- **LLVM: top-level `flux` under an explicit `pulse main()` was never created** and unresolved identifiers evaluated to a silent `0`; `flux` globals are now created up front (initialisers in main's prologue) and an unresolved identifier is a hard error. XIL: field access on `mut_ref Struct` params.
- Generic inference from negative literals, arithmetic and call-expression arguments; an explicit `atom x: Result<int, str> = Result.Ok(1)` annotation is now the initializer's type context.

## [3.6.0-dev] - 2026-11-06 (char and the str primitives)
### Added
- **`char`** (a Unicode scalar value): literals `'a'`, `'\n'`, `'\u{1F600}'`, `'é'`; strict type (`XP2050` against ints, `XP2055` for arithmetic/negation, `XP2056` for casts to/from floats or bool); `cast(int, char)` maps invalid scalar values to U+FFFD; printed as UTF-8 by `beam` and f-strings; works in `Vec<char>`, struct fields, parameters, ranges. All three backends.
- **`str` primitives**: `len`, `byte_at`, `char_at`, `char_len_at`, `slice` (UTF-8, byte indices, out-of-range panics), implemented as `xp_str_*` intrinsics on every backend (`xprt_str_*` in libxprt for LLVM); `XP2057`/`XP2058` for other methods / wrong arity.
- String and char literal escapes: `\r \0 \' \{ \xNN \u{...}` (previously only `\n \t \" \\`).
- Golden suite 119 -> 126.

### Fixed
- XIL pasted string literals into C++ with no escaping at all (a string containing `"`, a backslash or a newline did not compile); the AST and XIL emitters now share `xp_cpp_string_literal`, which escapes every control byte and keeps embedded NULs.

## [3.6.0-dev] - 2026-10-27 (Sized numeric types)
### Added
- **Sized numeric types** `i8 i16 i32 i64 isize u8 u16 u32 u64 usize f32 f64` (aliases `int=i64`, `float=f64`, `byte=u8`), literal suffixes (`255u8`, `1.5f32`), digit separators, `0b` binary and normalised hex literals. No implicit conversion between sized types; arithmetic wraps; shifts mask; `cast` defined (saturating float -> int). Spec: `docs/NUMERIC_TYPES.md`.
- New pass `annotate_numeric_types` (`xphage_sema/numeric_types.cpp`), run after monomorphization: types every expression, reports `XP2050`-`XP2054`, annotates the AST for all three backends.
- Parser pre-parses f-string interpolations into the literal's children (`attrs["parts"]`); the typer, monomorphization, trait lowering and the backends all see them (generic calls, `T::f()` and primitive-method calls inside f-strings now work).
- Compound assignment `%= &= |= ^= <<= >>=` (lexer, parser, all backends).
- `xprt_beam_uint`, `xprt_str_from_uint`; generated C++ is compiled with `-fwrapv -Wno-overflow`.
- Impls on sized types (`impl Ord for u8`), `Numeric` bound satisfied by sized types, literal suffixes honoured by generic inference.
- Exact-width FFI signatures; LLVM marshals `str` <-> `const char*` for extern calls.
- Generics: explicit and inferred type arguments accept suffixed/negated sized literals; sized-literal receivers in primitive-method rewriting.
- Spec: `docs/NUMERIC_TYPES.md`.
- Golden suite 102 -> 119.

### Fixed
- XIL: `&`, `|`, `^`, `<<`, `>>` were all emitted as `+`; compound assignment (`x += 5`) stored `5` (the operator was ignored); `cast(...)` lowered to `undef`.
- LLVM: `for x in <collection>` silently ran zero iterations (now a loud error); `%= &= |= ^= <<= >>=` on `int` left the variable unchanged; a typed `for i in 0..n` loop; `extern "C" { ... }` blocks were never declared; hex literals evaluated to 0.

## [3.6.0-dev] - 2026-10-10 (Trait system v2: associated functions, primitive impls)
### Added
- **Associated (receiver-less) functions.** A member written with `pulse` and without a `self` parameter has no receiver: `impl Point { pulse origin() -> Self { ... } }`, `Point::origin()`. Allowed in a `nexus` too (`nexus Default { pulse default() -> Self }`), including static default bodies that call each other through `Self::`. `lower_assoc_functions` (after monomorphization) hoists them to free functions `<Type>__<fn>` and rewrites the calls, so no backend needed to learn about them.
- **`T::f()` in generic bodies**: the head of a path that names a type parameter is substituted by the concrete type during monomorphization.
- **Explicit type arguments on calls**: `make<Tri>()`, `first<int, str>(7, "x")` (token-lookahead in the parser; `a < b` still compares). Needed whenever a type parameter occurs in no argument.
- **Impls on primitives**: `impl Ord for int { cmp(other: Self) -> int { ... } }`, `impl Default for str { pulse default() -> Self { return "" } }`. Their methods become free functions `int__cmp(__self, ...)`; a call on a receiver whose type is known (bounded `a: T` after monomorphization, annotated/initialized local, field, literal, operator, declared return type) is rewritten to it.
- `XP2019` (no such associated function on the type / not provided by the type parameter's bounds); `XP2017` now also reports an associated function implemented as a method and vice versa.
- Runtime: `xprt_str_cmp`.
- Golden suite 92 -> 102.

### Fixed
- LLVM backend: `+` on two strings produced `add ptr` (failed IR verification); `<`/`<=`/`>`/`>=` on strings compared addresses or asserted inside LLVM (`max("pear","apple")` returned `"apple"`); an un-annotated `atom x = <expr>` whose initializer was not one of a few recognised shapes got an `i64` slot (new static expression typer decides the slot type before the initializer is generated).
- Inside a realm, `Self` now expands to the realm-qualified receiver (`Zoo::Lion`), which is the form every backend resolves.

## [3.6.0-dev] - 2026-10-05 (Trait system v1: nexus)
### Added
- **`nexus` is now a working compile-time contract** (language book Chapter 8). New backend-independent pass `xphage_sema/trait_expand.{hpp,cpp}`, run on the merged program before semantic analysis in all three compile entry points:
  - default methods (book 8.4) are cloned into every `impl N for T` that does not override them;
  - `Self` is substituted by the impl's receiver type (parameters, returns, locals, `spawn Self {}`); inside a nexus it is checked per impl.
- Semantic checks, each with its own code: `XP2014` nexus used as a type, `XP2015` impl missing a required method, `XP2016` unknown nexus (in an impl or in a bound), `XP2017` method arity/parameter/return type differs from the nexus, `XP2018` method not a member of the nexus.
- Multiple bounds: `pulse f<T: Named + Aged>(x: T)`; the failing bound is named in `XP2012`.
- Implicit `self` in impl methods is bound in the analyzer (the form the book uses everywhere: `name() -> str { return self.name }`).
- `Makefile` (make-only build, header dependency tracking, optional `LLVM=1 LLVM_ROOT=...`).
- Golden suite 77 -> 92 checks: 15 nexus tests (4 positive, 3 edge, 8 diagnostics).

### Fixed
- Generics: an unannotated `atom d = spawn Dog {}` was not typed, so `describe(d)` left `T` uninferrable and the generic call went unspecialized; `spawn Box<T> {}` inside a generic `impl<T>` was not substituted, producing a bogus `Box__T` (`'T' does not name a type`) for every method that builds a value of its own type.
- AST transpiler: abstract struct emitted for every nexus (return type read from the wrong AST field, so every method was `void`; cannot represent `Self`/generic signatures) - nexus now emits nothing; a field and a method with the same name (the book's own `forge Dog { name }` + `name()`) is a C++ error - colliding fields are emitted as `<name>__f`; `self` alias was only created for methods with an explicit `self` parameter; `const` on call-initialized struct atoms rejected every method call on them; `beam <bool>` printed `1`/`0` instead of `true`/`false` (also XIL).
- XIL: `self.other_method()` passed `T**`; `spawn` ignored non-zero forge field defaults; `atom c = obj.m()` left `c` untyped; methods of realm members were not recognised as methods.
- LLVM backend: impl methods did not exist (no `self` parameter, no call lowering, no forward declaration); nested field access silently evaluated to `0`; **field assignment (`p.x = v`, `self.n += 1`) was silently dropped**; `spawn` ignored field defaults; `xprt_beam_bool` was declared `i1` against the runtime's C `int`, failing IR verification for every `beam <bool expression>`.

## [3.5.2] - 2026-07-02 (Diagnostic Engine + Semantic Analyzer)
### Added
- **Diagnostic Engine** (`xphage_sema/diagnostic.{hpp,cpp}`): structured diagnostics with a stable error code (`XP1000`-`XP9999` ranges, matching the language's own design spec), severity, source span, and rustc-style multi-line rendering — location line, source snippet, `^^^^` underline sized to the actual offending token, and an optional `help:` suggestion line.
- **Semantic Analyzer** (`xphage_sema/semantic_analyzer.{hpp,cpp}`), a standalone compiler pass — `Parser → AST → Semantic Analyzer → Verified AST → (LLVM backend | Transpiler)` — deliberately kept separate from XIL lowering (name resolution and type checking are a different responsibility than building IR; this also keeps the door open for generics/ownership/Fusion UI checks to become their own passes later without re-entangling them with codegen). Two-pass design: declaration collection (so forward references between top-level functions resolve correctly), then body checking with a real scoped `SymbolTable` (`xphage_sema/symbol_table.{hpp,cpp}`) and Levenshtein-based "did you mean?" suggestions.
- Catches, as clean XPhage-level diagnostics instead of leaked C++ compiler errors: undefined variable (`XP2001`), undefined function with a `~link` hint (`XP2002`), calling a non-function (`XP2003`), argument-count mismatch (`XP2004`), duplicate function/type definition with a "previous definition here" secondary location (`XP2010`/`XP2011`), same-scope shadowing warning (`XP2020`), assignment to an immutable `atom` (`XP2030`).
- Wired into **every** compile entry point (`compile()`, `compile_xp()`, `compile_multi()`), and — new in this release — into the **LLVM backend** too via a shared `try_llvm_backend()` helper. Previously `cfg.backend == Backend::LLVM` was checked in exactly one place in the entire codebase, inside `compile()` only, meaning `--backend=llvm` was silently ignored for a plain `.xp` file (the primary, developer-facing format) and for any Mixed-mode merge — only the direct multi-file `.xh`/`.xui`/`.xp0` path could ever reach LLVM codegen. All three compile paths now route through the same semantic-analysis-then-backend-selection sequence.

### Fixed (found while building and testing the above)
- Scientific notation float literals (`1e308`, `6.022e23`) were completely unlexed — silently mis-tokenized as an integer immediately followed by an identifier (`1` then `e308`), with no error.
- `flux` (Phase 2 reactive-state) declarations and the bodies of `absorb`/`emit` blocks were invisible to semantic analysis — every `flux`-declared variable was reported as undefined, and assignments inside an `absorb` body were never checked.
- **Critical**: 7 separate infinite-loop vulnerabilities across the parser's delimiter-separated list-parsing loops (function parameters, extern parameters, call arguments, lambda parameters, weave modifier arguments, struct/spawn fields, interface method parameters) — any malformed input where an element parser could legitimately consume zero tokens (e.g. writing `Type.Member` instead of `Type::Member` in a parameter type) would hang the compiler forever with no timeout and no error. Fixed with a shared `ensure_progress_or_recover()` guard applied at all 7 sites.
- A false-positive "shadows a previous declaration" warning on every top-level `atom`/`shadow`, caused by the semantic analyzer's own two-pass design: Pass 1 (declaration collection) registers top-level `atom`/`shadow` symbols so later top-level code can reference them, but Pass 2 (body checking) was re-declaring the same symbol and finding its own Pass-1 registration, reporting it as shadowing itself.

### XIL status (honest assessment, not a claim of completion)
X-Phage has a real, working internal IR (`xphage_middle/ir_lower.cpp`, `include/xphage/ir.hpp`) with a language-aware instruction set (`Emit`, `Absorb`, `Flux`, `Quantum`, `Chronos`, `Await`, `Yield` alongside conventional `Alloc`/`Load`/`Store`/`Call`/branches) and a functioning AST→IR lowering pass, verified working via `--emit=ir`. **This is not yet a production code-generation path.** Both `transpile_ir()` (`xphage_codegen_transpiler`) and `compile_ir()` (`xphage_codegen_llvm`) — the functions that would consume this IR to emit C++ or LLVM IR respectively — are explicit, self-documenting stubs: `transpile_ir` always emits an empty `int main(){return 0;}` regardless of input ("IR → C++ re-uses the same transpiler (via AST path)" per its own comment), and `compile_ir` unconditionally returns the error "IR module path in Phase 5." Neither is called from anywhere in the real compile pipeline — both real backends (the C++ transpiler and the LLVM backend) still perform their own independent AST-to-output walk, exactly as before this release. Making the IR a real, mandatory part of code generation means writing two new, complete backends over `IRModule`/`IRFunction`/`IRBlock`/`IRInstr` covering the full instruction set and control flow — comparable in scope to writing a second transpiler and a second LLVM codegen pass. This is correctly scoped as future, multi-session work, not something to claim as done.

## [3.5.0] - 2026-06-28 (Stdlib Reality Pass + FFI)
### Added
- **9-module standard library, matching the language book's Appendix C exactly**: `io`, `math`, `string`, `collections`, `net`, `os`, `crypt`, `ai`, `solver` — replacing the previous `core`/`alloc`/`std` scaffold directories, which contained invalid syntax (`#define` with non-constexpr values, undefined `bypass` targets) and were never actually parseable.
- **Real module resolver**: `~link "math"` (and the other 7 linkable modules) now genuinely locates `library/<name>/<name>.xh` on disk, parses it, and merges its declarations into the program being compiled — this did not exist before; `~link` was previously a no-op comment in the generated output regardless of which module name was given.
- **Real runtime implementations**, inlined into generated output and verified end-to-end: full `math` (trig, rounding, interpolation, random, bit ops), most of `string` (search/transform/split/replace/regex/format), most of `io` (file/path/console/env), most of `collections` (Vec/Map/Set/Queue/Stack). `net`/`crypt`/`ai` remain signature-complete but unimplemented pending an external library dependency (libcurl/OpenSSL/a model runtime respectively); `solver` is Phase 10 per the roadmap and intentionally a placeholder. See `library/README.md` for the exact function-by-function status.
- **`extern "C"` / `unsafe {}` FFI**, fully wired through lexer → parser → AST → transpiler → IR lowering → LLVM backend, with `-l`/`-L`/direct `.a`/`.so` linker passthrough — verified by linking and calling into independently-compiled native libraries (proving any C-ABI-compatible code, including a Rust `cdylib` exporting `#[no_mangle] extern "C" fn`, can be called from X-Phage). `str` parameters/return values crossing the FFI boundary are automatically adapted to/from `const char*`.
- **Raw pointer types** (`*mut T`, `*const T`) in type position, for FFI signatures that need them.
- **Compiler error system hardening**: unterminated string/comment literals now report a real error (previously silent corruption); lexer errors are surfaced through every entry point (`compile()`, `compile_xp()`, REPL, f-string interpolation); error-cascade flooding is capped; `sync_to_next_stmt()` recognizes the full statement-starting keyword set.

### Fixed
- `pulse main` with an explicit `-> int`/`-> void` (or no return type at all) now always transpiles to a literal C++ `int main()` — previously emitted `void main()` or `long long main()`, both invalid, silently breaking any program that declared a return type on `main`.
- A latent bug in `ir_lower.cpp`: `cur_fn`/`cur_blk` were never reset after a function finished lowering, so top-level statements following *any* function declaration would silently leak into that function's IR body instead of their own implicit `main()`.
- `~link core/types` (bare slash-path syntax, used throughout `examples/`) now parses; previously only quoted-string `~link` targets worked.
- Top-level `atom NAME: type = <literal>` now correctly becomes a real file-scope C++ constant (with a macro-collision guard for names like `NAN` that collide with `<cmath>`), instead of being silently dropped or duplicated depending on which code path saw it first.

> **Note on the previous [3.4.0] entry below**: it describes a stdlib module set (`core`, `media`, `security`, `ui`) and an `update-stdlib` XPM command that were not present and not functional in the repository at the time this entry was written. The 3.5.0 work above reflects what has actually been built and verified to work, including the test commands used to verify each claim.

## [3.4.0] - 2026-03-24 (Current: Stdlib & XPM Edition)
### Added
- **Full Standard Library (stdlib)**: Production‑ready modules for `core`, `math`, `io`, `net`, `data`, `media`, `security`, and `ui`.  
- **XPM (X-Phage Package Manager)**: Enhanced with `update-stdlib` command to fetch the entire standard library from GitHub.  
- **Subdirectory Support**: `sync_module` now handles nested modules (e.g., `net/http`).  
- **Improved Error Handling**: Clear color‑coded feedback and iOS sandbox protection.  
- **REPL Banner**: Interactive shell now shows ASCII art, version, developer info, and `help` command.

### Changed
- **Linker Intelligence**: The `~link` directive now searches both `stdlib/` and `modules/` for includes.  
- **Project Init**: `xphage init` creates the `stdlib/` folder structure automatically.  
- **Documentation**: Added in‑line comments to all stdlib files for better IDE support.

### Fixed
- **Windows ARM64**: Correct MSVC environment setup via `ilammy/msvc-dev-cmd`.  
- **Linux ARM64**: Native builds on Ubuntu 24.04 ARM runners.  
- **LLVM Compatibility**: Supports LLVM 16 through 22+ with version‑aware code.


## [3.3.0] - 2026-02-16 (Current: Titan Docker Edition)
### Added
- **Docker Hub Integration**: Official image hosted at `cybernahid/xphage` for zero-dependency setup.
- **Automated Docker CI/CD**: GitHub Actions now auto-builds and pushes images to Docker Hub on every release tag.
- **ARM64 Architecture Support**: Enhanced `build.sh` and `install.sh` to support Linux ARM64 (Termux/Raspberry Pi).
- **Universal Installer**: Redesigned `install.sh` with better OS detection and error handling.
- **Project Scaffolding**: Added `xphage init` command to generate standard project structure automatically.

## [3.2.0] - 2026-02-15 (Titan Optimized Edition)
### Added
- **LLVM Native Backend**: Integrated Clang/LLVM toolchain as the primary compiler backend, enabling `-O3` level machine code optimization for maximum performance.
- **SHA256 Integrity Verification**: Automated security checksum generation for all distributed binaries to ensure supply-chain protection.
- **Hardware Acceleration Hooks**: Added native triggers for Vulkan-based GPU pipelines and NPU neural synchronization within `core_ops`.
- **Multi-Platform CI/CD**: Updated GitHub Actions workflow to automatically provision LLVM environments and build for Windows, Linux, macOS, Android (ARM64), and iOS.
- **Unified Build System**: Refined `build.sh` to handle cross-compilation and native LLVM flag management across all five supported architectures.

### Changed
- **Performance Tuning**: Transitioned from standard GCC flags to LLVM-specific optimization flags for faster execution of `.xp0` logic.
- **Workflow Permissions**: Fixed 403 errors in GitHub Actions by implementing explicit `contents: write` permissions for release generation.

## [3.1.0] - 2026-02-14 (Titan Fusion Edition)
### Added
- **Tri-File Ecosystem**: Formal separation of concerns into `.xp0` (Execution), `.xh` (Logic/Headers), and `.xui` (UI Schematics).
- **Titan Fusion UI Engine**: Implementation of a Declarative UI Tree (Virtual DOM) with GPU direct rendering capabilities.
- **Recursive UI Parsing**: Added `parse_ui_block` in the core engine to support deeply nested UI components and complex layouts.
- **Enhanced Linker**: Intelligent file resolution system with support for local, module-based, and stdlib paths.
- **XPM Cloud Sync**: Automated fetching of missing modules from the AeonCoreX-Lab global registry using `curl`.
- **New UI Tokens**: Added support for `Z_Plane`, `Input`, and `@NeuralComposition` in the Lexer.

### Changed
- **Lexer 3.1**: Updated to handle structural tokens like `:`, `,`, and recursive braces `{}` for UI mapping.
- **Memory 2.0**: Enhanced Dual-Layer memory to support a Global Universal Registry alongside local Shadow RAM.

## [3.0.1] - 2026-02-12 (Omni-God Edition)
### Added
- **Quantum Threading**: Multi-threaded parallel processing via `launch_quantum_process`.
- **Chronos Sync**: Real-time hardware clock synchronization for zero-latency streaming.
- **Ether Protocol**: Direct decentralized cloud uplink for encrypted data relay.
- **Vortex/Void Wipe**: Implementation of Blackhole protocols for instant memory purging and session security.
- **Omni Panic System**: Detailed reporting for `atom` (immutable) memory violation attempts.

## [3.0.0] - 2026-02-05 (Singularity Upgrade)
### Added
- **Hardware Bypass**: Kernel-level direct hardware access skipping OS overhead.
- **Full ALU Core**: Native support for complex arithmetic operations.
- **Matrix Buffer**: High-speed data structures for processing large-scale media streams.

## [2.1.0] - 2026-01-20 (Ghost Memory Update)
### Added
- **Ghost Memory Protocol**: Introduction of `shadow` (mutable) and `atom` (strict immutable) memory types.

## [1.0.0] - 2025-12-15 (The Beginning)
### Added
- **Core Architecture**: Initial release of the Lexer, Parser, and Memory Management systems.
