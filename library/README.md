# X-Phage Standard Library

Eleven canonical modules — the ten below plus `core` (`library/core/core.xh`,
covered in its own section at the end) — laid out the way Rust lays out its
own standard library: one directory per module, one `.xh` per module
declaring its public signatures:

```
library/
├── core/core.xh
├── io/io.xh
├── math/math.xh
├── string/string.xh
├── collections/collections.xh
├── json/json.xh
├── net/net.xh
├── os/os.xh
├── crypt/crypt.xh
├── ai/ai.xh
└── solver/solver.xh
```

`fusion-ui` is **not** part of this directory — it is planned as a Spore
package, not a built-in stdlib module (neither XPM nor Spore exists yet).

## How `~link` resolves a module

`~link "math"` (or any of the other ten names above) is resolved by the
compiler at compile time:

1. The `.xh` file at `library/<name>/<name>.xh` is located and parsed,
   the same way any other source file is.
2. Its declarations (function signatures, `forge` types, `atom`
   constants) are merged into the program being compiled.
3. What the declarations DO depends on the module. `core`, `string`,
   `math`, `io`, `os`, `collections` and `json` are written in XPhage: the `.xh`
   merged in step 2 *is* the implementation (math's elementary functions
   are libm and io/os/net's syscalls are xprt primitives, both reached
   through `extern "C"` blocks in the module source). `crypt` is
   the same shape over OpenSSL EVP primitives in xprt, loaded at
   runtime. The remaining modules (`ai`, `solver`) are signature
   lists only, with no implementation yet — calling an `ai` pulse
   is a hard compile-time error (XP2072), never a silent stub.
   See "Implementation status" below.

Module root resolution order (first match wins): `--library-path=` flag,
`$XPHAGE_HOME/library`, a path relative to the running executable, then
`./library`.

## Implementation status — honest, function-by-function

Matching the ecosystem specification's own discipline (Section 21.2):
distinguish clearly between "the signature exists" and "calling it does
something." Every function below either has a real, tested
implementation, or is forward-declared only (a hard compile-time
error, XP2072, if called — not silently wrong behavior).

| Module | Real implementation | Forward-declared only (not yet implemented) |
|---|---|---|
| **math** | Written in XPhage (`math/math.xh`), same source on every backend: libm via `extern "C"` (sqrt/cbrt/pow/exp/log family, rounding, trig/hyperbolic), float helpers (abs/sign/fract/to_rad/to_deg), min/max/clamp (int and float), gcd/lcm, interpolation (lerp/smoothstep/smootherstep/map_range/bezier), bit operations (including bit_reverse), `Vec2`/`Vec3` operations, statistics on `Vec<float>` (`stat_*`, returning `Option`, `None` on empty), and reproducible random numbers with explicit state (`Rng`, `rng_*`, splitmix64). 305 value-checked cases in the golden suite (Python oracle), identical on all three backends | Removed, deliberately: `mat4_*`/`Mat4` (its storage was a newline-separated string — a string-handle API; the honest Vec-backed form cannot work on LLVM yet, where forge-field method calls and `Vec.set` are unsupported), the hidden-state `rand*` API (not reproducible across backends), the `*_list(csv: str)` statistics, and the fake `INF`/`NAN` constants (spelled 1e308 and 0.0; neither was what it claimed) |
| **string** | Written in XPhage (`string/string.xh`), same source on every backend: search, slicing (byte and character indices), case (ASCII), trim, reverse, repeat, `str_split`/`split_lines`/`split_words` returning `Vec<str>`, join, replace, padding with a `char`, `str_parse_int/float/bool` returning `Result`, `str_to_*` (panic on bad input), number formatting (`float_to_str_prec`, hex, binary), hex <-> UTF-8, `char_*` classifiers. ~416 value-checked cases in the golden suite | Regular expressions were removed from the language core (they need a regex engine; a package). No Unicode case/class tables (ASCII only) |
| **io** | Written in XPhage (`io/io.xh`), same source on every backend, over `extern "C"` syscall primitives in xprt (`xprt_fs_*`): file read/write/append/copy/move/delete/size, directory create/list, temp file/dir, console I/O (`print`/`println`/`eprint`/`eprintln`/`input`), and lexical path utilities (join/basename/dirname/extension/stem/normalize/absolute). Every fallible call returns `Result<_, IoError>` (forge defined here, shared with `os`): never ""/false for failure. Golden tests exercise the full surface including error kinds, with self-cleaning temp trees | Streaming/buffered readers, file watching, permissions. The environment helpers that used to be declared here moved to `os` (`os_env_*`) |
| **os** | Written in XPhage (`os/os.xh`), same source on every backend, over `extern "C"` primitives in xprt (`xprt_sys_*`): platform/arch/hostname/username/cpu count, process (pid/ppid/exit/exec/exec_detach/sleep), cwd/chdir, home/config/temp dirs, environment (`os_env_get` -> `Option`, `os_env_set` -> `Result`), program arguments (`os_argc`/`os_arg` -> `Option`/`os_args`; index 0 is the program name as invoked, captured by the generated entry point into xprt on every backend), and UTC time (ms/ns timestamps, civil-date conversion both ways with validation, `os_date`/`os_time`/`os_datetime` in UTC). Linux /proc-backed values (os_name, cpu model, RAM, uptime) are parsed in XPhage. Removed, deliberately: threads/Mutex/atomics (need function values), signals (need function values), `term_*`/`COLOR_*` (presentation sugar, no terminal model) | Local (non-UTC) time — needs a timezone story |
| **collections** | Written in XPhage (`collections/collections.xh`), same source on every backend: 36 typed generic helpers over the builtin `Vec`/`Map`/`Set` types and their methods — `map_get` (returns `Option`, never a silent default) / `map_get_or` / `map_put` / `map_remove` (previous value as `Option`), `map_merge_into`, set algebra (`set_union` / `set_intersect` / `set_diff` / `set_is_subset` / `set_equals`), `vec_contains` / `vec_index_of` / `vec_count` / `vec_sorted` / `vec_reversed` / `vec_dedup`, `vec_sum_int` / `vec_min_int` / `vec_max_int`, counting (`freq_of`) and grouping without closures (`group_pairs`, parallel key/value Vecs). The builtin method surface is converged on all three backends: Map `set`/`get`/`get_or`/`has`/`remove` (count)/`len`/`clear`/`is_empty`/`keys`/`values`, Set `add`/`has`/`remove`/`len`/`clear`/`is_empty`/`to_vec`, Vec `set`/`clear`/`is_empty`/`remove_at`/`pop`. `Map.get` on a missing key panics identically everywhere. Enumeration order is **unspecified** (sorted on the C++ backends, hash order on LLVM); `keys()[i]` pairs with `values()[i]`, and sorted variants (`map_keys_sorted`, `set_to_sorted_vec`, `vec_sorted`) give deterministic order. Keys/elements: int-family, bool, char, or str — float keys are a compile-time error on every backend. The LLVM runtime Map/Set is an open-addressing hash table in xprt | The entire legacy string-handle API (all `vec_*`/`map_*`/`set_*` handle functions, `queue_*`, `stack_*`, `range`/`zip`/`enumerate`/`take`/`drop`/`chunk`) — removed with its transpiler prelude and analyzer seeding; calling those names is now an undeclared-identifier error. Higher-order helpers (`vec_map`, `vec_filter`, `vec_reduce`, `vec_each`, `vec_sort_by`, `partition`, `take_while`, `drop_while`, `option_map`, `result_map`) — need first-class function values, which the language does not have yet. No separate queue type (a Vec with `remove_at(0)` covers the pattern) |
| **json** | Written in XPhage (`json/json.xh`), same source on every backend: full JSON grammar — `json_parse` -> `Result<Json, JsonError>` (byte position + message; all escapes incl. `\uXXXX` surrogate pairs; invalid input is always an `Err`, never a panic or partial value), `json_stringify` (compact) / `json_stringify_pretty` (2-space), constructors, builders (`json_push`/`json_set`, functional), `Option` accessors (`json_get`/`json_at`/`json_len`/`json_keys`/`json_as_*`), and deep `json_equal`. Object keys are NOT order-preserved (Map-backed); the serializer emits keys sorted for determinism, and duplicate keys keep the last value. Numbers are `float`: integral values in `int` range print as integers and round-trip exactly; other numbers print with the language's 6-significant-digit float rendering, so round-trip is exact for the value the printed text denotes (see the module header for the full rule, incl. `-0.0` -> `0` and non-finite -> `null`). Representation: composite `Json` variants hold their children directly — `Arr(Vec<Json>)` / `Obj(Map<str, Json>)` — with `json_array(Vec<Json>)` / `json_object(Map<str, Json>)` constructors and direct navigation via `json_at`/`json_get`. (An earlier version stored children as canonical serialized text because the LLVM backend's collection slots held one word per element and could not store enum/forge elements; composite collection storage — enums/forges as Vec elements, Map values, Set elements and Map keys, with structural key comparison — has since landed on all three backends, and the module migrated to the natural representation with every observable behaviour preserved.) Oracle: Python's `json` module (`tests/gen/gen_json_tests.py`), identical on all three backends | — |
| **net** | Written in XPhage (`net/net.xh`), same source on every backend, over `extern "C"` socket primitives in xprt (`xprt_net_*`, POSIX sockets on Linux/macOS and Winsock2 on Windows — no libcurl): blocking TCP (`tcp_connect`/`tcp_listen`/`tcp_accept`/`tcp_send`/`tcp_send_all`/`tcp_recv`/`tcp_recv_exact`, per-socket timeouts, local/peer address getters), UDP (`udp_bind`/`udp_socket`/`udp_send_to`/`udp_recv_from` with the sender address in the returned `UdpPacket`), `dns_resolve`, a full HTTP client (`http_get`/`http_post`/`http_put`/`http_patch`/`http_delete`/`http_request_full`: custom headers, request bodies, chunked decoding, `http_header` lookup) and a blocking HTTP server (`http_server_listen`/`http_server_accept` -> `HttpExchange`, `http_respond`/`http_respond_text`/`http_respond_json`, `http_query_param`; one connection at a time, malformed requests get 400), and TLS/HTTPS via OpenSSL loaded at runtime by xprt (`tls_connect`/`tls_accept`/`https_get`/`https_post`/`https_server_accept`; verification on by default, `*_insecure` explicit; kind 13 tls_error when OpenSSL is absent or verification fails). Every fallible call returns `Result<_, IoError>` with the network kinds 9-13 (connection_refused / timed_out / host_not_found / connection_closed / tls_error, defined in `io` where the shared kind table lives). EOF contract: `tcp_recv` returns `Ok("")` exactly at peer close; `tcp_recv_exact` makes an early EOF an `Err(connection_closed)`. Golden tests are single-process loopback pairs (listen on 127.0.0.1:0, connect to self through the backlog, accept, exchange) — no external network. Removed, deliberately (all were declared-only in the old stub): WebSocket (needs function values for its callbacks), the global HTTP configuration setters, `http_download`/`http_upload` (composable from `io` + `http_get`), the `url_*` helpers and the `json_*` helpers the stub declared here (JSON lives in `json`), and `dns_reverse` | — |
| **crypt** | Written in XPhage (`crypt/crypt.xh`), same source on every backend, over `extern "C"` primitives in xprt (`xprt_crypt_*`) that load OpenSSL's EVP layer (libcrypto) at runtime — never hand-rolled crypto, no `-lssl`/`-lcrypto` link dependency, loud panic naming the install when OpenSSL 3/4 is absent: SHA-256/512 (SHA-1/MD5 legacy), HMAC-SHA256, streamed file SHA-256, AES-256-GCM (hex key/IV, ciphertext‖tag hex, `""` on authentication failure), RSA 2048–8192 PEM keys with OAEP-SHA256 encryption and PSS-SHA256 signatures, Ed25519 sign/verify (raw hex keys — the registry-signing primitive), X25519 shared secret, secure random bytes/int (rejection-sampled, no modulo bias)/token, UUID v4/v7, and hex/base64/base64url/base32 encoding (no OpenSSL needed). Binary values are hex; `str` payloads truncate at NUL like io/net. Golden suite: published hash/HMAC/encoding vectors, RFC 8032 Ed25519 and RFC 7748 X25519 vectors, deterministic AES-GCM ciphertext, RSA roundtrips, identical on all three backends | Removed, deliberately (all were declared-only in the old stub; none is declared now): `argon2_*`/`bcrypt_*` (password hashing is not in OpenSSL 3.0's EVP surface — a dedicated KDF dependency, a package) and `hash_blake3` (not an OpenSSL digest) |
| **ai** | — | Everything — needs a model-runtime integration (GGUF/ONNX or similar). Declared only: calling any pulse is XP2072 at compile time |
| **solver** | — | Everything — Phase 10 per the language roadmap; this module exists only so `~link "solver"` resolves cleanly, not because an implementation is imminent. Declared only (one data forge, no pulses) |

`ai` is signature-complete (the full API surface from the book is
declared) but has no runtime behind it yet — it needs a model
runtime that isn't available to link against in every environment
by default, so calling it is XP2072 rather than a linker error.
(`net` and `crypt` used to be in this group; both turned out to
need no link-time dependency at all — POSIX sockets/Winsock2 and
runtime-loaded OpenSSL in xprt sufficed.)

## Reusing existing C/C++/Rust code

X-Phage is not limited to its own standard library. Any C-ABI-compatible
function — from a C library, a C++ library exposing an `extern "C"`
boundary, or a Rust `cdylib`/`staticlib` exporting functions as
`#[no_mangle] extern "C" fn ...` — can be called directly:

```xphage
extern "C" {
    pulse sqlite3_open(filename: str, db: *mut void) -> int
    pulse my_rust_function(a: int, b: int) -> int
}
```

Compile with the library linked in:

```bash
xphage build src/main.xp0 -L/path/to/libs -lmy_library
```

`str` parameters and return values crossing an `extern "C"` boundary are
automatically adapted to/from `const char*` — XPhage code keeps using
ordinary strings; the compiler inserts the `.c_str()` / wrapping for you.
Verified for C-ABI integer/float widths and `str` marshalling; raw pointer
types and structs by value across the FFI boundary are still open (see
`docs/STDLIB_ROADMAP.md`, item 0.8).

## core (new) -- Option<T> and Result<T, E>, written in XPhage

`~link "core"` -- real generic enums plus `option_*` / `result_*` helpers, in
`library/core/core.xh`. Unlike the other modules this one is XPhage source, not
a signature list backed by the compiler's C++ prelude, so every backend (C++,
XIL, LLVM) compiles the same code and behaves the same. It is also what the
`?` operator is defined on, and `panic(msg)` (always available, exits 101) is
what its `*_unwrap` / `*_expect` use. `collections` depends on it and loads it
for you. See the header of `core/core.xh` for what is deliberately absent
(`option_map` and friends need function values, which the language lacks).

core also provides: `Ordering` and comparison (`cmp_int` / `cmp_float` /
`cmp_str`, `partial_cmp_float` for NaN, `min_*` / `max_*` / `clamp_*`, and the
`Cmp` nexus with impls for int/float/str); the `Default` nexus (impls for
int, float, bool, str, char, u64) and `Clone` nexus (impls for the same
types except char -- instance methods on a `char` receiver do not compile
on any backend yet, a recorded compiler gap); numeric helpers (`abs_int`,
`abs_float`, `sign_int`, `pow_int`, and `checked_add/sub/mul/div/neg/abs/
pow_int` returning `Option`, with the wrapping/panicking rules documented
in the file header); and a minimal `fmt`: the `Display` / `Debug` nexuses
plus `fmt_*` free functions rendering exactly as `beam` / f-strings do (no
format-specifier language). 708 value-checked cases (Python oracle:
`tests/gen/gen_core_tests.py`) run identically on all three backends.

**Direction for the rest of the library:** write modules in XPhage on top of a
small set of native primitives, instead of adding more C++ to the prelude. The
prelude was duplicated (AST path and XIL path) and prelude-only functions were
unavailable on the LLVM backend; that is why every completed module above is
XPhage source (with `extern "C"` primitives) rather than prelude code.

### Measured status (automated probe: one generated program per scalar-typed signature, C++ backend)

| module | declared | compiles and runs | notes |
|---|---|---|---|
| core | 14 enums/helpers + cmp/Default/Clone/numeric/fmt (see above) | all | XPhage source; every function exercised by the golden suite (708 oracle cases for the additions); identical on all three backends |
| string | ~60 | all | XPhage source; ~416 value-checked cases (Python oracle) on all three backends |
| io | 33 public pulses + IoError forge + 12 kind atoms (kinds 9-12 are the network kinds, defined here because the kind table is shared with `net`) | all | XPhage source over xprt `extern "C"` primitives; golden suite exercises files/dirs/paths/error kinds on all three backends; fallible calls return `Result<_, IoError>` |
| math | 89 | all | XPhage source (libm via `extern "C"`); 305 value-checked cases (Python oracle) on all three backends |
| collections | 36 | all | XPhage source (generic helpers over builtin Vec/Map/Set; zero declared-only, verified mechanically); golden suite: method-surface checks + a 35-check Python-oracle freq/group/set-algebra scenario, identical on all three backends; the string-handle API and its prelude/seeding are removed (analyzer errors verified in the suite) |
| os | 35 public pulses (+14 osx_* private helpers) | all | XPhage source over xprt `extern "C"` primitives; golden suite (incl. a 29-case Python-oracle date suite and argv checks with harness-supplied arguments) on all three backends; threads/signals/terminal declarations removed (see the os row above) |
| net | 66 public pulses + 10 forges (over 16 `xprt_net_*` primitives) | all | XPhage source; golden suite exercises TCP/UDP single-process loopback pairs, the HTTP parser, client/server loopback exchanges (POST/headers/query/404/400/chunked), and the error kinds (refused / timed_out / host_not_found / connection_closed) on all three backends; the old stub's 54 declared-only signatures were removed, not implemented (see the net row above) |
| crypt | 33 public pulses + 2 forges (over 21 `xprt_crypt_*` primitives) | all | XPhage source over runtime-loaded OpenSSL EVP; golden suite: published vectors + RFC 8032/7748 + RSA/AES roundtrips on all three backends; argon2/bcrypt/blake3 declarations removed, not implemented (see the crypt row above) |
| ai | 95 | 0 | declared only; calling one is XP2072 (verified in the golden suite) |

LLVM has none of ai. (`core`, `string`, `math`, `io`, `os`, `collections`, `json`, `net` and `crypt` are XPhage source and run on all three backends.)
