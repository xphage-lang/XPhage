# XPhage Standard Library

Twenty-nine canonical modules — the twenty-eight below plus `core` (`library/core/core.xh`,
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
├── algo/algo.xh
├── json/json.xh
├── net/net.xh
├── os/os.xh
├── process/process.xh
├── clock/clock.xh
├── filelock/filelock.xh
├── signal/signal.xh
├── mmap/mmap.xh
├── crypt/crypt.xh
├── task/task.xh
├── gfx/gfx.xh
├── csv/csv.xh
├── regex/regex.xh
├── datetime/datetime.xh
├── world/world.xh
├── ffi/ffi.xh
├── bytes/bytes.xh
├── toml/toml.xh
├── semver/semver.xh
├── diagnostics/diagnostics.xh
├── agent/agent.xh
├── ai/ai.xh
└── solver/solver.xh
```

`fusion-ui` is **not** part of this directory — it is planned as a Spore
package, not a built-in stdlib module.

## How `~link` resolves a module

`~link "math"` (or any of the other twenty-eight names above) is resolved by the
compiler at compile time:

1. The `.xh` file at `library/<name>/<name>.xh` is located and parsed,
   the same way any other source file is.
2. Its declarations (function signatures, `forge` types, `atom`
   constants) are merged into the program being compiled.
3. What the declarations DO depends on the module. `core`, `string`,
   `math`, `io`, `os`, `process`, `clock`, `filelock`, `signal`, `mmap`, `collections`, `algo`, `json`, `csv`, `regex`, `datetime`, `world`, `bytes`, `toml`, `semver`, `diagnostics` and `agent` are written in XPhage: the `.xh`
   merged in step 2 *is* the implementation (math's elementary functions
   are libm and io/os/process/clock/net's syscalls are xprt primitives, both reached
   through `extern "C"` blocks in the module source). `crypt` is
   the same shape over OpenSSL EVP primitives in xprt, loaded at
   runtime; `task` is the same shape over the `xprt_task_*`
   OS-thread primitives in xprt; `gfx` is the same shape over
   SDL2 + OpenGL loaded at runtime by xprt. The remaining modules (`ai`, `solver`) are signature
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
| **string** | Written in XPhage (`string/string.xh`), same source on every backend: search, slicing (byte and character indices), case (ASCII), trim, reverse, repeat, `str_split`/`split_lines`/`split_words` returning `Vec<str>`, join, replace, padding with a `char`, `str_parse_int/float/bool` returning `Result`, `str_to_*` (panic on bad input), number formatting (`float_to_str_prec`, hex, binary), hex <-> UTF-8, `char_*` classifiers, ordering/hashing for symbol tables and interning (`str_compare`: byte-wise lexicographic -1/0/1, the Rust `str` Ord / Go `strings.Compare` model; `str_hash`: deterministic FNV-1a 64 with a fixed seed, identical on every backend/run, explicitly NOT cryptographic or hash-flooding resistant), and `StringBuilder` (`sb_new`/`sb_push*`/`sb_build`: pieces join once, linear assembly instead of quadratic `out = out + piece`). ~453 value-checked cases in the golden suite | Regular expressions live in the `regex` module (below), not the language core. No Unicode case/class tables (ASCII only) |
| **io** | Written in XPhage (`io/io.xh`), same source on every backend, over `extern "C"` syscall primitives in xprt (`xprt_fs_*`): file read/write/append/copy/move/delete/size, directory create/list, recursive `io_walk_dir` (deterministic depth-first order, depth-capped), `io_write_atomic` (sibling temp + rename; original untouched on failure), `io_remove_all` (recursive, idempotent `Ok(false)` when absent), temp file, unique temp directory creation (`io_make_temp_dir`), file metadata (`io_mtime_ms`/`io_set_mtime_ms`, `io_permissions`/`io_set_permissions` with `IO_PERM_*` constants, `io_is_symlink`, `io_read_link` returning the stored target, `io_create_symlink`, `io_is_executable`, `io_canonical_path` with symlinks resolved and an error when missing; Windows limits -- read-only-only permissions, no stored-target readback, symlink privilege -- are documented in `io.xh`), console I/O (`print`/`eprint`/`input`, whole-stdin `io_read_stdin`/`io_read_stdin_lines`, file `io_read_lines`; `beam` is the canonical newline output, there is no `println`/`eprintln`), and lexical path utilities (join/join_all/basename/dirname/extension/stem/with_extension/with_file_name/normalize/absolute/is_absolute, plus component-level `path_components`/`path_strip_prefix`/`path_relative_to` returning `Option` — POSIX `/` separator only, `\\` is an ordinary character except that `path_is_absolute` also recognises a Windows drive prefix). Every fallible call returns `Result<_, IoError>` (forge defined here, shared with `os`): never ""/false for failure. Golden tests exercise the full surface including error kinds, with self-cleaning temp trees | Streaming/buffered readers, file watching. The environment helpers that used to be declared here moved to `os` (`os_env_*`) |
| **os** | Written in XPhage (`os/os.xh`), same source on every backend, over `extern "C"` primitives in xprt (`xprt_sys_*`): platform/arch/hostname/username/cpu count, process (pid/ppid/exit/exec/exec_detach/sleep, `os_capture` -> `Result<ProcOutput, IoError>` with exact stdout + exit code, `-N` on signal death, `Err` only when unspawnable), cwd/chdir, home/config/temp dirs, environment (`os_env_get` -> `Option`, `os_env_set`/`os_env_remove` -> `Result`, removal idempotent, `os_env_all` -> snapshot `Map<str, str>` of every variable), terminal detection (`os_stdin_is_tty`/`os_stdout_is_tty`/`os_stderr_is_tty`), PATH lookup (`os_which` -> `Option`), program arguments (`os_argc`/`os_arg` -> `Option`/`os_args`; index 0 is the program name as invoked, captured by the generated entry point into xprt on every backend), and UTC time (ms/ns timestamps, civil-date conversion both ways with validation, `os_date`/`os_time`/`os_datetime` in UTC). Linux /proc-backed values (os_name, cpu model, RAM, uptime) are parsed in XPhage. Threads/Mutex/atomics live in `task` (below), not here. Signals live in the `signal` module (pollable counters, no handler callbacks), not here. Removed, deliberately: `term_*`/`COLOR_*` (presentation sugar, no terminal model) | Local (non-UTC) time — needs a timezone story |
| **process** | Written in XPhage (`process/process.xh`), same source on every backend, over `extern "C"` fork/execvp primitives in xprt (`xprt_proc_*`): argv subprocesses with no shell anywhere — `proc_run`/`proc_run_stdin`/`proc_run_in`/`proc_run_timeout` -> `Result<ProcResult, IoError>` (exit code or `-N` on signal death, stdout and stderr captured separately and exactly, binary-safe, `timed_out` flag; a missing program is `Err(not_found)` reported by the child through an error pipe at spawn, never a fake exit 127), and the supervision shape `proc_spawn` -> `Child` with `proc_communicate` (concurrent stdin feed + stdout/stderr drain via poll, so a full pipe cannot deadlock), `proc_wait`, `proc_try_wait` -> `Option` (status cached, pipes kept so communicate-after-poll still captures), `proc_kill` (Ok(false) when already exited), `proc_pid`, `PROC_SIG_*` constants. Handles are generation-checked; a consumed/forged handle panics by name. Arguments reach the program exactly as written (spaces/quotes/`$` uninterpreted — the compiler-driver form `os_exec`/`os_capture` shell strings cannot give). Golden suite: exact values on all three backends | POSIX only (Linux/macOS/BSD/Android): Windows/WASI spawn returns `Err(other)` naming the platform, shell forms in `os` remain there. No per-child environment map (inherits; set with `os_env_set` before spawn), no process-group kill (signal goes to the child pid only; a timeout kills the child, grandchildren holding the pipes stop the drain but are not signalled), no streaming read/write API (communicate is whole-input/whole-output), dropping a `Child` without waiting leaks the handle slot and leaves a zombie |
| **clock** | Written in XPhage (`clock/clock.xh`), same source on every backend, over `extern "C"` monotonic-clock primitives in xprt (`xprt_clock_*`: `CLOCK_MONOTONIC` + `nanosleep` on POSIX, QueryPerformanceCounter on Windows): `clock_now` -> `Instant`, `clock_elapsed_ns/us/ms`, raw `clock_monotonic_ns/us/ms`, `clock_since_ns`/`clock_add_ns` exact arithmetic, deadlines (`clock_deadline_after_ns/us/ms`, signed `clock_remaining_ns`, `clock_expired`, `clock_sleep_until`), precise `clock_sleep_ns`/`clock_sleep_us` that sleep AT LEAST the requested interval (POSIX resumes `nanosleep` on the remainder after EINTR, so a signal handler cannot shorten it; Windows Sleeps the bulk and spins the final ~2 ms on the counter instead of rounding up to a ~15.6 ms timer tick), and `clock_resolution_ns`. This is the interval clock `os_time_ms`/`os_time_ns` (wall clock, steppable by NTP/manual changes) cannot be: timeouts, benchmarks and retry delays belong here. Golden suite: monotonic/at-least/deadline invariants + exact arithmetic on all three backends | The epoch is unspecified — readings mean nothing across processes or reboots, only differences in one run. Reported resolution is granularity, not a wake-up promise: scheduling can always overshoot a sleep (never undershoot). Whether suspended time counts is the platform clock's choice (Linux `CLOCK_MONOTONIC` excludes it, Windows QPC includes it). No `clock_sleep_ms` duplicate of `os_sleep` |
| **filelock** | Written in XPhage (`filelock/filelock.xh`), same source on every backend, over `extern "C"` lock primitives in xprt (`xprt_lock_*`: `flock(2)` on POSIX, `LockFileEx` on Windows): advisory whole-file locks between processes — `filelock_exclusive`/`filelock_shared` (blocking), `filelock_try_exclusive`/`filelock_try_shared` (contention is `Ok(None)`, never an Err — the single-instance shape), `filelock_exclusive_timeout`/`filelock_shared_timeout` (monotonic deadline, backoff retry), `filelock_release` (exactly once; stale/forged handle panics by name), `filelock_probe` (snapshot: is an exclusive lock held), path/mode inspectors. The lock file is created when missing; the OS releases the lock when the holder exits, crash included. Golden suite: shared coexistence, exclusive contention both ways, timeout waits-then-gives-up, probe, error kinds — exact on all three backends and Lysogen, cross-process contention verified against a Python `flock` holder | POSIX locks are advisory (a process that never asks can still write), belong to the open file description (a second acquire in the same process contends; no re-entrancy, no atomic upgrade), and are not fair; Windows locks are mandatory for other handles' I/O, so lock a dedicated `.lock` file, not data you rewrite by rename. Local files only — network filesystems may emulate or lack `flock`. At most 64 locks held at once. WASI: every acquire is `Err(other)` naming the sandbox |
| **signal** | Written in XPhage (`signal/signal.xh`), same source on every backend, over `extern "C"` signal primitives in xprt (`xprt_signal_*`: `sigaction`/`SA_RESTART` on POSIX, CRT `signal()` on Windows): OS signals as pollable counters, never handler callbacks — the runtime handler only bumps a `volatile sig_atomic_t` (the one async-signal-safe thing), and the program polls where its state is consistent: `signal_watch`/`signal_pending`/`signal_count`/`signal_take`/`signal_clear`/`signal_wait_timeout` (monotonic deadline), the shutdown pair `signal_watch_shutdown`/`signal_shutdown_requested`/`signal_take_shutdown` (SIGINT+SIGTERM, SIGINT wins), `signal_ignore`/`signal_default` (default clears the count), `signal_raise` (to self), `signal_name`/`signal_from_name`, `signal_supported`, and twelve canonical `SIGNAL_*` ids (INT/TERM/HUP/QUIT/USR1/USR2/PIPE/ALRM/CHLD/WINCH/TSTP/CONT — XPhage ids, not OS numbers, which differ by platform; no KILL/STOP, uncatchable). Golden suite: self-raised watch/raise/wait/take, ignore, default+rewatch, shutdown pair, names and error kinds — exact on transpiler/XIL/LLVM/Lysogen | Standard signals do not queue: counts are deliveries observed, a lower bound on arrivals (key shutdown logic on > 0). Polling latency is the program's choice; blocking runtime calls resume after the handler (`SA_RESTART`/EINTR-resume) and the arrival is noticed at the next poll. One disposition per signal per process. Windows: SIGINT/SIGTERM only (CRT emulation; SIGTERM raise-only in practice), the rest `Err(other)`; WASI: no signals, all `Err(other)` |
| **mmap** | Written in XPhage (`mmap/mmap.xh`), same source on every backend, over `extern "C"` mmap primitives in xprt (`xprt_mmap_*`: POSIX `mmap`/`msync`/`munmap`, `MAP_SHARED`): memory-mapped files with bounds-checked byte access, no raw pointer escapes — `mmap_open_read`/`mmap_open_read_write` (existing file at its size), `mmap_create` (create/truncate to an exact length, destructive like `io_write`), `mmap_len` fixed at open, `mmap_get`/`mmap_set` zero-copy single bytes, `mmap_read_slice`/`mmap_write_slice` copied binary-safe windows (all-or-nothing), `mmap_flush` (`msync` `MS_SYNC`; read-only Ok), `mmap_close` exactly once (syncs read-write first). Golden suite: 8192-byte pattern checksum (Python oracle), slice patch persistence across close/reopen, bounds/read-only/empty/directory/missing error kinds — exact on transpiler/XIL/LLVM/Lysogen | Length never resizes (close, extend, remap). Another process truncating the file under a live mapping raises SIGBUS on touch past the new end — inherent to mmap, documented; hold a `filelock` when writers must be excluded. Empty/non-regular files refused; at most 64 mappings per process. POSIX only: Windows (`CreateFileMapping` not implemented yet) and WASI opens are `Err(other)` naming the platform |
| **collections** | Written in XPhage (`collections/collections.xh`), same source on every backend: 36 typed generic helpers over the builtin `Vec`/`Map`/`Set` types and their methods — `map_get` (returns `Option`, never a silent default) / `map_get_or` / `map_put` / `map_remove` (previous value as `Option`), `map_merge_into`, entry/iteration (`map_entries`, `map_get_or_insert`/`_with`, `map_update`, `map_update_or_insert`, `map_each`/`set_each`), set algebra (`set_union` / `set_intersect` / `set_diff` / `set_is_subset` / `set_equals`), `vec_contains` / `vec_index_of` / `vec_count` / `vec_sorted` / `vec_reversed` / `vec_dedup`, `vec_sum_int` / `vec_min_int` / `vec_max_int`, counting (`freq_of`) and grouping without closures (`group_pairs`, parallel key/value Vecs). The builtin method surface is converged on all three backends: Map `set`/`get`/`get_or`/`has`/`remove` (count)/`len`/`clear`/`is_empty`/`keys`/`values`, Set `add`/`has`/`remove`/`len`/`clear`/`is_empty`/`to_vec`, Vec `set`/`clear`/`is_empty`/`remove_at`/`pop`. `Map.get` on a missing key panics identically everywhere. Enumeration order is **unspecified** (sorted on the C++ backends, hash order on LLVM); `keys()[i]` pairs with `values()[i]`, and sorted variants (`map_keys_sorted`, `set_to_sorted_vec`, `vec_sorted`) give deterministic order. Keys/elements: int-family, bool, char, or str — float keys are a compile-time error on every backend. The LLVM runtime Map/Set is an open-addressing hash table in xprt | The entire legacy string-handle API (all `vec_*`/`map_*`/`set_*` handle functions, `queue_*`, `stack_*`, `range`/`zip`/`enumerate`/`take`/`drop`/`chunk`) — removed with its transpiler prelude and analyzer seeding; calling those names is now an undeclared-identifier error. Higher-order helpers are provided now that closures are first-class values: `vec_map`/`vec_filter`/`vec_fold`/`vec_reduce`/`vec_any`/`vec_all`/`vec_find`/`vec_position`/`vec_take`/`vec_drop`/`vec_take_while`/`vec_drop_while`/`vec_partition`/`vec_zip`/`vec_enumerate`/`vec_sort_by`/`vec_sorted_desc`/`vec_min_by`/`vec_max_by`/`vec_chunk`/`vec_flatten`/`vec_flat_map`/`vec_unique`/`vec_binary_search`/`map_map_values`, plus `option_map`/`option_and_then`/`option_filter`/`option_or_else`/`option_flatten` and `result_map`/`result_map_err`/`result_and_then`/`result_or_else` in `core`. When a closure changes the element type, annotate its return type and give the binding a type (the compiler does not infer a fresh type parameter from a closure body alone). No separate queue type (a Vec with `remove_at(0)` covers the pattern) |
| **algo** | Written in XPhage (`algo/algo.xh`), same source on every backend, ~linking `collections` for the small helpers that stay canonical there (`vec_sorted`, `vec_sort_by`, `vec_binary_search`, `vec_index_of`): stable merge sort (`algo_sort`/`algo_sort_desc`), `algo_is_sorted`, bounds (`algo_lower_bound`/`algo_upper_bound`/`algo_count_sorted`), generic selection (`algo_min`/`algo_max` + index variants, `algo_kth_smallest` quickselect, `algo_median_int`), prefix sums (`algo_prefix_sum_int`/`_float`, `algo_range_sum_int`), binary min-heap / priority queue over a plain `Vec<T>` (`heap_push`/`heap_pop`/`heap_peek`/`heapify`/`heap_sort`, `pq_*` aliases), union-find (`UnionFind`, `uf_new`/`uf_find`/`uf_union`/`uf_connected`/`uf_components`/`uf_size_of`, path compression + union by size), graphs over adjacency lists (`graph_bfs`/`graph_dfs`/`graph_topo_sort` -> `Option` on cycle/`graph_has_cycle`/`graph_dijkstra` with -1 for unreachable and a named panic on negative weights, `graph_bellman_ford`/`graph_floyd_warshall`/`graph_astar`, `graph_kruskal`/`graph_prim`, `graph_scc`), undirected structure over the same adjacency list (`graph_components`, `graph_bipartite_coloring` -> `Option` on odd cycle/self-loop, `graph_cuts`/`graph_bridges`/`graph_articulation_points` -- one iterative Tarjan low-link pass, parallel edges handled by edge id, one-sided listings read as undirected edges), Knuth-Morris-Pratt byte-offset search (`algo_kmp_search`/`algo_kmp_first`, overlapping matches), `algo_next_permutation_int`, `algo_rotate_left`. Absence is `Option.None`; invalid node/union-find indices panic by name. Golden suite checked against a Python oracle (algo3 brute-force: edge/node removal), identical on transpiler, XIL and LLVM | No comparator/key-function heap variant (min/max only); no path reconstruction for Dijkstra/Bellman-Ford/Floyd-Warshall (A* returns its path); no parallel algorithms |
| **json** | Written in XPhage (`json/json.xh`), same source on every backend: full JSON grammar — `json_parse` -> `Result<Json, JsonError>` (byte position + message; all escapes incl. `\uXXXX` surrogate pairs; invalid input is always an `Err`, never a panic or partial value), `json_stringify` (compact) / `json_stringify_pretty` (2-space), constructors, builders (`json_push`/`json_set`, functional), `Option` accessors (`json_get`/`json_at`/`json_len`/`json_keys`/`json_as_*`), and deep `json_equal`. Object keys are NOT order-preserved (Map-backed); the serializer emits keys sorted for determinism, and duplicate keys keep the last value. Numbers are `float`: integral values in `int` range print as integers and round-trip exactly; other numbers print with the language's 6-significant-digit float rendering, so round-trip is exact for the value the printed text denotes (see the module header for the full rule, incl. `-0.0` -> `0` and non-finite -> `null`). Representation: composite `Json` variants hold their children directly — `Arr(Vec<Json>)` / `Obj(Map<str, Json>)` — with `json_array(Vec<Json>)` / `json_object(Map<str, Json>)` constructors and direct navigation via `json_at`/`json_get`. (An earlier version stored children as canonical serialized text because the LLVM backend's collection slots held one word per element and could not store enum/forge elements; composite collection storage — enums/forges as Vec elements, Map values, Set elements and Map keys, with structural key comparison — has since landed on all three backends, and the module migrated to the natural representation with every observable behaviour preserved.) Oracle: Python's `json` module (`tests/gen/gen_json_tests.py`), identical on all three backends | — |
| **csv** | Written in XPhage (`csv/csv.xh`), same source on every backend, no native code: RFC 4180 `csv_parse` -> `Result<Vec<Vec<str>>, str>` (quoted fields with embedded delimiter/newlines/doubled quotes, CRLF or LF records, strict errors for unterminated quotes, quotes inside unquoted fields, and characters after a closing quote — never a partial parse), `csv_stringify` (quotes exactly when required, CRLF records), header records (`csv_parse_records` -> `Vec<Map<str, str>>`, duplicate headers and field-count mismatches are `Err`; `csv_stringify_records`), `csv_escape_field`, and single-ASCII-byte delimiter variants (`csv_parse_delim`/`csv_stringify_delim`, e.g. tab/semicolon). A blank line parses as a record with one empty field. Golden suite checks valid input against Python's `csv` module and the strict-error contract on all three backends | No streaming reader, no dialect sniffing, no type inference (fields stay `str`) |
| **regex** | Written in XPhage (`regex/regex.xh`), same source on every backend including Lysogen, no native code: a Thompson NFA engine (Pike VM simulation), so matching is linear-time in the text length with no catastrophic backtracking. `regex_compile`/`regex_compile_flags` (flags `i`/`m`/`s`) -> `Result<Regex, str>` with the pattern byte position on error; `regex_find`/`regex_find_from`/`regex_find_all` -> `RegexMatch` (text, byte start/end, capture groups with -1 for non-participating), `regex_is_match`/`regex_full_match`, `regex_replace_all` (`$0`..`$9`, `$$`), `regex_split`, `regex_escape`, `regex_group`. Syntax: literals, `.`, `^`/`$`, classes with ranges/negation/POSIX `[:alpha:]` (POSIX classes stay ASCII), Unicode `\d\w\s` and complements (categories Nd / L,M,N,Pc / Unicode whitespace, Unicode 15.0 tables), `\xHH` (codepoint U+00HH), `\uXXXX` / `\u{XXXXXX}`, `\b`/`\B` word boundaries, capturing and `(?:...)` groups, alternation, greedy/lazy `*`/`+`/`?`/`{m,n}` (counts <= 1000). Matching is over Unicode codepoints in UTF-8 text (`.` and classes see whole codepoints; invalid bytes are distinct units that only `.`/negated classes/literal bytes match); match offsets stay byte offsets. Leftmost-first semantics. Case-insensitive folding is simple swap-case for ASCII/Latin-1/Greek/Cyrillic. Golden suite cross-checked against Python's `re` for the shared subset plus a Unicode case, identical on all backends | No backreferences and no lookahead/lookbehind — the price of the linear-time guarantee; both are compile errors naming the construct, never silent mis-matches. No grapheme clusters, no normalization (precomposed/decomposed forms do not match), no full Unicode case folding (no multi-codepoint folds such as ß→ss) |
| **datetime** | Written in XPhage (`datetime/datetime.xh`), same source on every backend including Lysogen, over the `os` clock primitive (`os_time_ms`): UTC `DateTime` (civil fields + `epoch_ms`) and `Duration` forges, `datetime_now_utc`, `datetime_from_epoch_ms`/`_seconds`, validated `datetime_new`/`datetime_date` (`Result<_, str>`, 2023-02-29 is an error, never a rollover), ISO 8601 `datetime_parse_iso8601` (date, `T`/space time, fractional seconds, `Z` or fixed `+HH:MM` offsets) and `datetime_format_iso8601`/`datetime_format_offset`, strftime-style `datetime_format` (`%Y %m %d %H %M %S %f %j %A %a %B %b %p %I %%`, unknown tokens are Err), weekday/day-of-year/leap-year/days-in-month, `datetime_add`/`_add_ms`/`_add_seconds`/`_add_days`/`datetime_diff`/`datetime_compare`, and `duration_*` constructors/arithmetic/`duration_format`. Proleptic Gregorian, every day exactly 86400 seconds. Golden suite cross-checked against Python's `datetime` (UTC), identical on all backends | No timezone database and no local-time guessing — fixed UTC offsets only where explicit. No leap seconds. `datetime_new` accepts years 0..9999 |
| **world** | Written in XPhage (`world/world.xh`), same source on every backend: generational handles (Lysogen Phase 3) — `World<T>` dense slot table with free-list reuse, `Handle<T>` = slot index + generation + world tag; `world_add/get/require/remove/set/update/alive/len/is_empty/clear/handles`, `handle_null/is_null/eq`. Removal bumps the slot generation, so a stale handle never reads the slot's new occupant (ABA-safe): `world_get` returns `Option.None`, `world_require` panics naming the handle; a handle from another world (tag mismatch) is rejected identically. Values read by copy, writes go through `world_set`/`world_update` | Handle fields are visible (no field privacy yet) — forging one gains nothing, the full index+generation+tag triple must match a live slot. A World is single-threaded aggregate state like a Vec; handles are plain ints and may cross task boundaries, resolving needs the issuing world |
| **ffi** | Written in XPhage (`ffi/ffi.xh`), same source on every backend, over `task` atomics: FFI contract guards (Lysogen Phase 6) — `ffi_callback_new`/`ffi_callback_fn`/`ffi_callback_revoke`/`ffi_callback_alive`/`ffi_callback_free` guard a stored callback's lifetime (a late call after revoke returns -1 without touching the work or its captures), plus `ffi_require_len`/`ffi_require_nonnull_word` runtime contract checks for wrapper pulses. The compiler side is the extern `contract { nonnull(p) length(p, n) owner(caller) free(none) thread(safe) callback(scoped) }` clause: malformed or provably violated contracts are XP3017, a pointer/callback extern with no contract warns XP3018, and `--unsafe-report` counts contract coverage per zone | A contract cannot verify the foreign implementation; a lying contract is still a bug. Revoke cannot preempt a call already running |
| **net** | Written in XPhage (`net/net.xh`), same source on every backend, over `extern "C"` socket primitives in xprt (`xprt_net_*`, POSIX sockets on Linux/macOS and Winsock2 on Windows — no libcurl): blocking TCP (`tcp_connect`/`tcp_listen`/`tcp_accept`/`tcp_send`/`tcp_send_all`/`tcp_recv`/`tcp_recv_exact`, per-socket timeouts, local/peer address getters), UDP (`udp_bind`/`udp_socket`/`udp_send_to`/`udp_recv_from` with the sender address in the returned `UdpPacket`), `dns_resolve`, a full HTTP client (`http_get`/`http_post`/`http_put`/`http_patch`/`http_delete`/`http_request_full`: custom headers, request bodies, chunked decoding, `http_header` lookup) and a blocking HTTP server (`http_server_listen`/`http_server_accept` -> `HttpExchange`, `http_respond`/`http_respond_text`/`http_respond_json`, `http_query_param`; one connection at a time, malformed requests get 400), and TLS/HTTPS via OpenSSL loaded at runtime by xprt (`tls_connect`/`tls_accept`/`https_get`/`https_post`/`https_server_accept`; verification on by default, `*_insecure` explicit; kind 13 tls_error when OpenSSL is absent or verification fails). Every fallible call returns `Result<_, IoError>` with the network kinds 9-13 (connection_refused / timed_out / host_not_found / connection_closed / tls_error, defined in `io` where the shared kind table lives). EOF contract: `tcp_recv` returns `Ok("")` exactly at peer close; `tcp_recv_exact` makes an early EOF an `Err(connection_closed)`. Payloads are binary-safe (explicit-length sends, exact-byte receives; embedded NULs round-trip over TCP/UDP/TLS/HTTP bodies). Also: `url_parse`/`http_get_url`/`https_get_url`, `http_request_follow` (redirects), and `http_server_serve_concurrent` (one OS task per exchange). Golden tests are single-process loopback pairs (listen on 127.0.0.1:0, connect to self through the backlog, accept, exchange) — no external network. Resilience/streaming: TCP_NODELAY/keepalive, backoff GET retry honouring Retry-After, token-bucket rate limiter, circuit breaker, Server-Sent Events, URL/form/multipart encoding, auth headers. WebSocket client and server (RFC 6455: `ws_connect`/`wss_connect`, `ws_server_accept`/`wss_server_accept`, text/binary, fragmentation, ping/pong, close handshake, protocol violations as `Err(invalid_input)`), persistent HTTP keep-alive connections (`http_connect`/`https_connect`, Content-Length/chunked framing, buffered leftovers) and a `CookieJar` (RFC 6265 domain/path/secure/expiry) ship in v0.1.3. Removed, deliberately (all were declared-only in the old stub): the global HTTP configuration setters, `http_download`/`http_upload` (composable from `io` + `http_get`), the `url_*` helpers and the `json_*` helpers the stub declared here (JSON lives in `json`), and `dns_reverse` | — |
| **crypt** | Written in XPhage (`crypt/crypt.xh`), same source on every backend, over `extern "C"` primitives in xprt (`xprt_crypt_*`) that load OpenSSL's EVP layer (libcrypto) at runtime — never hand-rolled crypto, no `-lssl`/`-lcrypto` link dependency, loud panic naming the install when OpenSSL 3/4 is absent: SHA-256/512, SHA3-256/512, BLAKE2b512 (SHA-1/MD5 legacy), HMAC-SHA256/512, ChaCha20-Poly1305 and AES-GCM AEAD with AAD, HKDF/PBKDF2/scrypt password records, HOTP/TOTP, JWT HS256, constant-time compare, streamed file SHA-256, AES-256-GCM (hex key/IV, ciphertext‖tag hex, `""` on authentication failure), RSA 2048–8192 PEM keys with OAEP-SHA256 encryption and PSS-SHA256 signatures, Ed25519 sign/verify (raw hex keys — the registry-signing primitive), X25519 shared secret, secure random bytes/int (rejection-sampled, no modulo bias)/token, UUID v4/v7, and hex/base64/base64url/base32 encoding (no OpenSSL needed). Binary values are hex; `str` payloads truncate at NUL like io/net. Golden suite: published hash/HMAC/encoding vectors, RFC 8032 Ed25519 and RFC 7748 X25519 vectors, deterministic AES-GCM ciphertext, RSA roundtrips, identical on all three backends | `argon2_*`/`bcrypt_*` remain undeclared (not in OpenSSL's EVP surface; scrypt/PBKDF2 are the password KDFs) and `hash_blake3` (not an OpenSSL digest; BLAKE2 is provided) |
| **task** | Written in XPhage (`task/task.xh`), same source on every backend, over `extern "C"` primitives in xprt (`xprt_task_*`: pthread on POSIX, Win32 CreateThread + SRWLOCK + condition variables on Windows, no winpthread dependency): OS-thread tasks from `pulse() -> int` closures (`task_spawn`/`task_join`, the int is the result; `task_map_int`, `task_current_id`, `task_yield`), bounded int channels with backpressure (`task_channel`/`task_send`/`task_recv` -> `Option`/`task_recv_or`/`task_close`), an atomic int (`task_atomic`/`get`/`set`/`add`/`swap`/`cas`), and a closure-guarded mutex (`task_mutex`/`task_with_lock` — the unlock cannot be forgotten, not recursive). Handles are generation-checked: double-join, self-join, send-after-close, recursive lock and use-after-free panic by name. Runtime thread-safety: string/closure-env refcounts are atomic, io/os/net/crypt result slots are per-task (thread-local), OpenSSL loading is once-only under a lock. Golden suite: deterministic join/channel/atomic/mutex results (no timing assertions) plus concurrent-crypt vector checks, identical on all three backends; Lysogen runs the same surface (native case `24_task`) | This is threads, not async/await: no event loop, futures or async I/O; cancellation is cooperative (Echo token) and structured concurrency is EchoScope (nursery join/cancel_join) — blocking calls block their task. Channels/atomics carry `int` only. A panic in any task exits the process (101); unjoined tasks die unspecifiedly at exit. Mutable-global/flux access from a child is XP3015 and ref/mut_ref/raw-pointer capture is XP3016 (Lysogen Phase 6); a closure forwarded through a parameter is a trusted boundary |
| **gfx** | Written in XPhage (`gfx/gfx.xh`), same source on every backend, over `extern "C"` primitives in xprt (`xprt_gfx_*`) that load SDL2 (window, 2D renderer, keyboard/mouse events) and OpenGL (basic 3D triangles) at runtime — no `-lSDL2`/`-lGL` link dependency, and a machine without SDL2 gets `gfx_available() == false` plus a named `gfx_last_error()` instead of a loader failure: packed-int colors (`gfx_color`/`gfx_color_r/g/b/a`), `gfx_open`/`gfx_close`/`gfx_poll` (quit/Escape), `gfx_clear`/`gfx_rect`/`gfx_line`/`gfx_point`/`gfx_circle`/`gfx_present`, `gfx_read_pixel` (headless-verifiable drawing), `gfx_open_3d` + immediate-mode colored triangles in NDC (`gfx_3d_clear`/`gfx_3d_vertex`/`gfx_3d_present`/`gfx_3d_read_pixel`), perspective-projection helpers for wireframe 3D over the 2D renderer, `gfx_delay`/`gfx_ticks`, plus Vulkan (`gfx_vk_*`, loader runtime-loaded the same way): instance/device enumeration, compute buffers (embedded multiply shader or a custom SPIR-V compute shader from file) and offscreen rendering (render target with clear + colored triangles, embedded or custom SPIR-V fragment shader, exact pixel readback), with named errors when no loader/driver exists. Golden suite: exact color/projection math plus dummy-video-driver drawing with exact pixel readback when SDL2 is present and the honest absent path when it is not; GL triangle verified under Xvfb locally (CI has no display, so no window test is faked there) | Basic binding, not an engine and not Fusion UI: one window, main task only, no text rendering (no SDL_ttf), image loading, audio, matrices/camera/shaders/textures yet; Vulkan has no window swapchain yet (offscreen rendering only) |
| **bytes** | Written in XPhage (`bytes/bytes.xh`), same source on every backend: binary encoding for object files and wire formats — `ByteBuffer`/`ByteReader` with endian fields, LEB128 varints + zigzag, length-prefixed framing, alignment, CRC-32 and FNV-1a; readers never advance the cursor on failure. Golden `bytes_bootstrap` (Python oracle), with `BitSet`/`Interner`/`Arena` in `collections` | — |
| **toml** | Written in XPhage (`toml/toml.xh`), same source on every backend, no native code: TOML 1.0 `toml_parse` -> `Result<Toml, TomlError>` (byte position + message; key/value pairs, bare/quoted/dotted keys, [tables], [[arrays of tables]], all four string forms with escapes and line-ending backslash, decimal/hex/octal/binary integers with underscores, floats with inf/nan, booleans, validated datetimes kept as canonical text, nested arrays, single-line inline tables; spec redefinition rules enforced — duplicate keys, redeclared tables, dotted/inline extension and static-array extension are all Err, never partial documents) and deterministic `toml_stringify` (sorted keys, scalars before [tables] before [[arrays]]), plus constructors/accessors/`toml_get_path`/`toml_equal`. Golden `toml_semver` cross-checked against Python's `tomllib` (valid docs must parse there, invalid docs must be rejected there) | Integers are signed 64-bit (overflow is Err); floats print with the 6-significant-digit rendering, so round-trip is exact only for values that text denotes; -0.0 parses to 0.0 and the sign of nan is not preserved; comments and original key order are not preserved |
| **semver** | Written in XPhage (`semver/semver.xh`), same source on every backend, no native code: Semantic Versioning 2.0.0 — strict `semver_parse` (no leading zeros, no empty identifiers, a leading `v` is rejected), `semver_format`, precedence `semver_compare`/`semver_equal`/`semver_less` (build metadata ignored), `semver_bump_major`/`_minor`/`_patch`, and `semver_satisfies` constraints (comma-AND of `=`/`!=`/`>`/`>=`/`<`/`<=`/`^`/`~`, bare exact, partial/wildcard ranges; malformed constraints are Err, never silent false). Golden `toml_semver` against an independent Python oracle, including the spec's prerelease ordering chain | Prerelease handling in constraints is precedence only — no npm-style rule hiding prereleases from ranges; core components must fit an `int` |
| **diagnostics** | Written in XPhage (`diagnostics/diagnostics.xh`), same source on every backend, no native code: source maps and compiler-style diagnostic rendering for xpcompiler and other tools that point at source text — byte-offset `SourceSpan` [lo, hi) with len/empty/contains/merge/slice, `SourceMap` (precomputed line starts, binary-search `source_map_pos`, reverse `source_map_offset_at` returning `Option`, line text/count) plus one-off `source_pos_at`/`source_line_text`/`source_offset_at` forms, `Diagnostic` (code, `Severity` Error/Warning/Note/Help, message, span, optional secondary span+label, suggestion, help) with `diagnostic_emit` in xpcompiler's `diag_emit` shape, and the compiler's own two renderings: `diagnostic_format` (the stage-0 block — `error[XP2001]: message`, `--> file:line:col`, gutter snippet with `^` underline, multi-line first/`...`/last form, `-` secondary, suggestion/help lines) and `diagnostic_format_oneline` (xpcompiler's `file:line:col: error[XP2001]: message`). Columns count bytes, matching xpcompiler's `span_line_col`; out-of-range offsets clamp, a nonexistent line/column is `Option.None`. Golden `diagnostics` against an independent Python oracle (line/column/caret positions computed from the source bytes), identical on transpiler, XIL, LLVM and Lysogen | No ANSI colour (the driver's layer, as in stage-0), no secondary span in a different file than the primary, no JSON/LSP encoding or `--explain` texts, no display-width/Unicode column counting (tabs print as-is and are not expanded, as in stage-0), source text is passed in (no disk reading) |
| **agent** | Written in XPhage (`agent/agent.xh`), same source on every backend: capability-safe agent primitives — capability tokens, schema-typed tools, budget contract, replayable trace; see `docs/agent-language.md` | — |
| **ai** | — | Everything — needs a model-runtime integration (GGUF/ONNX or similar). Declared only: calling any pulse is XP2072 at compile time |
| **solver** | — | Everything — Phase 10 per the language roadmap; this module exists only so `~link "solver"` resolves cleanly, not because an implementation is imminent. Declared only (one data forge, no pulses) |

`ai` is signature-complete (the full API surface from the book is
declared) but has no runtime behind it yet — it needs a model
runtime that isn't available to link against in every environment
by default, so calling it is XP2072 rather than a linker error.
(`net` and `crypt` used to be in this group; both turned out to
need no link-time dependency at all — POSIX sockets/Winsock2 and
runtime-loaded OpenSSL in xprt sufficed.)

Recent additions across existing modules (all XPhage source, identical on
every backend, golden-checked against a Python oracle): `string` gained
`str_split_once`/`str_rsplit_once`, `str_strip_prefix`/`str_strip_suffix`,
`str_common_prefix`, `str_capitalize`, `char_is_hexdigit`,
`str_url_encode`/`str_url_decode` (RFC 3986 component form, `+` stays a
plus), `str_parse_int_radix`/`int_to_str_radix` (bases 2-36) and
`str_levenshtein` (byte-wise). `io` gained `path_is_absolute`,
`path_with_extension`, `io_write_lines` and `io_append_line`. `os` gained
`os_is_leap_year`, `os_weekday`/`os_weekday_name` (UTC) and
`os_format_duration_ms`. `json` gained `json_at_path` (dotted
key/index navigation returning `Option`) and `json_merge` (shallow,
`None` unless both sides are objects). `math` gained
`float_is_nan`/`float_is_infinite`/`float_is_finite`, overflow-scaled
`hypot`, `math_isqrt` (`Option`, `None` on negative) and `gcd_all`.

v0.1.3 additions: `task` gained typed Echo results (`EchoStr`,
`EchoFloat`, `EchoBool` beside the int `Echo`, same
spawn/cancellable/poll/wait/cancel/free contract; aggregate
results use `EchoAgg<T>` with an explicit type argument at
spawn, e.g. `echo_agg_spawn<Vec<str>>(...)`, wait copies out so
waiting twice yields independent values), and `gfx` gained bitmap-font text
(`gfx_text`, 6x9 ASCII, integer scales), uncompressed 24/32-bit
BMP image load/blit, and PCM 8/16-bit WAV audio over SDL's audio
queue. No TrueType/Unicode shaping or PNG/JPEG/MP3/OGG decoding
is claimed.

## Reusing existing C/C++/Rust code

XPhage is not limited to its own standard library. Any C-ABI-compatible
function — from a C library, a C++ library exposing an `extern "C"`
boundary, or a Rust `cdylib`/`staticlib` exporting functions as
`#[no_mangle] extern "C" fn ...` — can be called directly:

```xphage
extern "C" {
    pulse sqlite3_open(filename: str, db: *mut *mut void) -> int
    pulse my_rust_function(a: int, b: int) -> int
}
```

Compile with the library linked in:

```bash
xphage build src/main.xp0 -L/path/to/libs -lmy_library
```

A `pulse() -> int` parameter crosses an `extern "C"` boundary as a
pointer to a refcounted box `{ int64_t (*fn)(void* env); void* env; }`
(the ABI `task_spawn`/`task_with_lock` are built on): the callee
retains the box if it keeps it and releases that retain
(`xprt_closure_retain`/`xprt_closure_release`) when done; an empty
closure crosses as `NULL`. Every other closure shape in an extern
signature is a hard compile-time error on every backend.

`str` parameters and return values crossing an `extern "C"` boundary are
automatically adapted to/from `const char*` — XPhage code keeps using
ordinary strings; the compiler inserts the `.c_str()` / wrapping for you.
Verified status (each row compiled and run on transpiler, XIL,
LLVM and Lysogen):

| FFI shape | transpiler | XIL | LLVM | Lysogen |
|---|---|---|---|---|
| int/float/bool params + returns, sized widths (`i32` etc.) | ✓ | ✓ | ✓ | ✓ |
| `str` param (`const char*`) and `str` return | ✓ | ✓ | ✓ | ✓ |
| `pulse() -> int` closure parameter (task box, above) | ✓ | ✓ | ✓ | ✓ |
| user library via `-L<dir> -l<name>` | ✓ | ✓ | ✓ | ✓ |
| libc symbol whose name collides with a C++ header declaration (`labs`, `getenv`, …) at a different width | ✓ (`_xp_extern_` alias + asm label) | ✓ | ✓ | ✓ |
| raw pointer types (`*mut T` / `*const T` params, returns, locals) | ✓ | ✓ | ✓ | ✓ |
| forge by value (fields recursively sized ints, int/float/f32, bool, char, raw pointers, nested forges) | ✓ | ✓ | ✓ (SysV/AAPCS64/Win64 classification) | ✓ (SysV x86_64 + AAPCS64) |
| forge with str/Vec/Map/Set/enum/closure fields, container/tuple params, other closure shapes, closure returns | hard error XP2077/XP2076 | hard error | hard error | hard error |

Raw pointers are the FFI escape hatch, with explicit rules:
`cast(p, int)` / `cast(addr, *mut void)` / `cast(p, *mut int)`
reinterpret between pointers and integers (casting a pointer
to/from `float`/`str`/`bool` is XP2064); any pointer converts
implicitly to `*mut void`/`*const void`, and `*mut T` to
`*const T`, while dropping const or typing a `void*` needs a
cast; pointers compare with `==`/`!=`/`<`/`<=`/`>`/`>=` but do
no arithmetic (XP2064 — cast to `int`, offset in bytes, cast
back, so the arithmetic is visible). `&variable` takes the
address of a plain local (the out-parameter shape:
`sqlite3_open(name, &db)` with `db: *mut void`), and `*p`
dereferences a typed pointer for reading. There is no
assignment through a dereference, no address-of a field/index/
temporary, and no lifetime tracking: a raw pointer is exactly
as unsafe as in C, and the stdlib modules themselves still use
int handles over xprt primitives rather than exposing pointers.
Libc functions whose names collide at a different width work
directly: the C++ backends declare them under an `_xp_extern_`
alias bound to the real symbol by asm label. A forge passed or
returned by value must be C-representable (XP2077 otherwise);
its layout is the equivalent C struct's, classified per target
ABI on LLVM/native.

## core (new) -- Option<T> and Result<T, E>, written in XPhage

`~link "core"` -- real generic enums plus `option_*` / `result_*` helpers, in
`library/core/core.xh`. Unlike the other modules this one is XPhage source, not
a signature list backed by the compiler's C++ prelude, so every backend (C++,
XIL, LLVM) compiles the same code and behaves the same. It is also what the
`?` operator is defined on, and `panic(msg)` (always available, exits 101) is
what its `*_unwrap` / `*_expect` use. `collections` depends on it and loads it
for you. See the header of `core/core.xh` for what is deliberately absent.
`option_map`/`result_map`/`and_then` and friends are provided at the end
of `core.xh` now that closures are first-class values.

core also provides: `Ordering` and comparison (`cmp_int` / `cmp_float` /
`cmp_str`, `partial_cmp_float` for NaN, `min_*` / `max_*` / `clamp_*`, and the
`Cmp` nexus with impls for int/float/str); the `Default` nexus (impls for
int, float, bool, str, char, u64) and `Clone` nexus (impls for the same
types except char); numeric helpers (`abs_int`,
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
| string | 95 public pulses + StringBuilder | all | XPhage source; ~453 value-checked cases (Python oracle) on all three backends |
| io | 33 public pulses + IoError forge + 13 kind atoms (kinds 9-13 are the network/TLS kinds, defined here because the kind table is shared with `net`) | all | XPhage source over xprt `extern "C"` primitives; golden suite exercises files/dirs/paths/error kinds on all three backends; fallible calls return `Result<_, IoError>` |
| math | 89 | all | XPhage source (libm via `extern "C"`); 305 value-checked cases (Python oracle) on all three backends |
| collections | 36 | all | XPhage source (generic helpers over builtin Vec/Map/Set; zero declared-only, verified mechanically); golden suite: method-surface checks + a 35-check Python-oracle freq/group/set-algebra scenario, identical on all three backends; the string-handle API and its prelude/seeding are removed (analyzer errors verified in the suite) |
| os | 35 public pulses (+14 osx_* private helpers) | all | XPhage source over xprt `extern "C"` primitives; golden suite (incl. a 29-case Python-oracle date suite and argv checks with harness-supplied arguments) on all three backends; threads live in `task`; signals/terminal declarations removed (see the os row above) |
| clock | 18 public pulses + 1 forge (over 3 `xprt_clock_*` primitives) | all | XPhage source over xprt `extern "C"` primitives; golden suite (monotonic non-decreasing over 10000 reads, at-least precise sleep, deadline expiry, exact Instant arithmetic) on all three backends; wall-clock time stays in `os`/`datetime` |
| filelock | 12 public pulses + 1 forge + 2 mode atoms (over 2 `xprt_lock_*` primitives) | all | XPhage source over xprt `extern "C"` primitives; golden suite (shared/exclusive contention, try/timeout/probe, error kinds) on all three backends and Lysogen; advisory on POSIX, mandatory-range on Windows, WASI Err(other) |
| signal | 15 public pulses + 12 SIGNAL_* atoms (over 5 `xprt_signal_*` primitives) | all | XPhage source over xprt `extern "C"` primitives; golden suite (self-raised watch/raise/wait/take, ignore/default, shutdown pair, names, error kinds) on transpiler/XIL/LLVM/Lysogen; counts are deliveries observed (standard signals coalesce), Windows INT/TERM only, WASI Err(other) |
| mmap | 13 public pulses + 1 forge + 2 mode atoms (over 6 `xprt_mmap_*` primitives) | all | XPhage source over xprt `extern "C"` primitives; golden suite (pattern checksum Python oracle, slice windows, bounds/read-only errors, close-sync persistence) on transpiler/XIL/LLVM/Lysogen; POSIX mmap only, Windows/WASI Err(other), external truncation SIGBUS hazard documented |
| net | 71 public pulses + 11 forges (over `xprt_net_*`/`xprt_tls_*` primitives) | all | XPhage source; golden suite exercises TCP/UDP single-process loopback pairs, binary-safe payloads (embedded NUL/high bytes), the HTTP parser, client/server loopback exchanges (POST/headers/query/404/400/chunked), URL parsing, redirect following, the concurrent server, and the error kinds (refused / timed_out / host_not_found / connection_closed) on all three backends; the old stub's 54 declared-only signatures were removed, not implemented (see the net row above) |
| crypt | 33 public pulses + 2 forges (over 21 `xprt_crypt_*` primitives) | all | XPhage source over runtime-loaded OpenSSL EVP; golden suite: published vectors + RFC 8032/7748 + RSA/AES roundtrips on all three backends; argon2/bcrypt/blake3 declarations removed, not implemented (see the crypt row above) |
| task | 21 public pulses (over 20 `xprt_task_*` primitives) | all | XPhage source; golden suite (deterministic spawn/join/channel/atomic/mutex + panic-by-name cases) on all three backends, same surface on Lysogen; threads, not async/await (see the task row above) |
| gfx | 64 public pulses + 15 color/key atoms (over 21 `xprt_gfx_*` + 21 `xprt_vk_*` primitives) | all | XPhage source over runtime-loaded SDL2/OpenGL; golden helpers + headless dummy-driver pixel checks (absent-path accepted where SDL2 is not installed), GL verified under Xvfb locally; Vulkan compute + custom SPIR-V shaders + offscreen rendering verified on lavapipe (exact pixel readback; absent path accepted without a driver) |
| csv | 7 public pulses | all | XPhage source, no native code; golden suite vs Python `csv` oracle + strict-error cases on all three backends |
| regex | 13 public pulses + 2 forges | all | XPhage source, no native code; Thompson NFA (Pike VM), golden suite vs Python `re` oracle + compile-error cases on all three backends and Lysogen |
| datetime | 34 public pulses + 2 forges | all | XPhage source over the `os` clock; golden suite vs Python `datetime` (UTC) oracle + strict-error cases on all three backends and Lysogen |
| world | 15 public pulses + 2 forges | all | XPhage source; golden suite: basic/graph-cycle/foreign+null/stale+foreign panic/type-mismatch (XP2013) on transpiler, XIL, LLVM and Lysogen, ASan/UBSan/LSan clean; churn benchmark `benchmarks/world_churn.xp` |
| json | 63 | all | XPhage source; golden suite exercises parse/serialize/builders/accessors and error positions on all three backends |
| diagnostics | 32 public pulses + 4 forges + Severity enum | all | XPhage source, no native code; golden suite vs Python oracle (positions/carets from source bytes) on transpiler, XIL, LLVM and Lysogen |
| ai | 95 | 0 | declared only; calling one is XP2072 (verified in the golden suite) |
| solver | 0 pulses (one data forge) | 0 | declared only; placeholder so `~link "solver"` resolves |

LLVM has none of ai. (`core`, `string`, `math`, `io`, `os`, `process`, `clock`, `filelock`, `signal`, `mmap`, `collections`, `json`, `csv`, `regex`, `datetime`, `world`, `net`, `crypt`, `task` and `gfx` are XPhage source and run on all three backends.)
