// ============================================================
// xphage_linker
// stdlib module linking for XPhage
// Note: XPM is a separate repo — zero dependency here
// AeonCoreX Lab
// ============================================================
#include "linker.hpp"
#include "xphage/runtime.hpp"
#include <iostream>
#include <unordered_map>

namespace xphage::linker {

// ── Stdlib module descriptor ──────────────────────────────────
struct StdlibModule {
    std::string link_flag;   // -lssl, -lcurl, etc.
    std::string header_hint; // which header to include in generated code
    std::string note;
};

// This table is the --libs listing. Its descriptions MUST match
// library/README.md (the stdlib source of truth): a module is only
// described with a real surface if that surface is implemented and
// tested; declared-only modules are labelled DECLARED ONLY, exactly
// as the README labels them. `fusion-ui` is deliberately absent —
// per the README it is not a stdlib module (planned as a Spore
// package), so it must not be advertised here.
static const std::unordered_map<std::string, StdlibModule> STDLIB_MODULES = {
    { "core",        { "", "", "Option/Result helpers, Ordering/cmp, Default/Clone, checked numeric helpers, minimal fmt; XPhage source in library/core" } },
    { "io",          { "", "xprt (xprt_fs_*)", "file/dir/path/console I/O, Result<_, IoError>; XPhage source in library/io" } },
    { "math",        { "-lm", "<cmath>", "libm trig/exp/log/pow/sqrt, Vec2/Vec3 ops, statistics on Vec<float>, explicit-state Rng; XPhage source in library/math" } },
    { "string",      { "", "<string>", "search/slice/case/trim/split/join/replace, Result-returning parsing; XPhage source in library/string" } },
    { "collections", { "", "", "typed generic helpers over builtin Vec/Map/Set; XPhage source in library/collections" } },
    { "algo",        { "", "", "algorithms: merge sort/bounds/quickselect, prefix sums, binary heap/priority queue, union-find, graph BFS/DFS/topo/Dijkstra, KMP search; XPhage source in library/algo" } },
    { "json",        { "", "", "JSON parse/serialize, Result<Json, JsonError>; XPhage source in library/json" } },
    { "net",         { "", "xprt (xprt_net_*)", "TCP/UDP sockets + minimal HTTP/1.0 client, Result<_, IoError>; XPhage source in library/net" } },
    { "os",          { "", "xprt (xprt_sys_*)", "platform/env/process/argv/UTC time; XPhage source in library/os" } },
    { "crypt",       { "", "xprt (xprt_crypt_*, OpenSSL EVP loaded at runtime)", "hash/HMAC, AES-256-GCM, RSA OAEP/PSS, Ed25519, X25519, secure random, UUID, hex/base64/base32; XPhage source in library/crypt" } },
    { "task",        { "", "xprt (xprt_task_*, OS threads)", "spawn/join OS-thread tasks from pulse() -> int closures, bounded int channels, atomic int, closure-guarded mutex; XPhage source in library/task" } },
    { "gfx",         { "", "xprt (xprt_gfx_*, SDL2 + OpenGL loaded at runtime)", "window + 2D drawing + basic GL triangles via runtime-loaded SDL2 (no link-time dependency); XPhage source in library/gfx" } },
    { "csv",         { "", "", "RFC 4180 CSV parse/stringify + header records, Result<_, str>; XPhage source in library/csv" } },
    { "regex",       { "", "", "regular expressions: Thompson NFA (Pike VM) in XPhage, captures, classes, flags i/m/s, linear-time matching; library/regex" } },
    { "datetime",    { "", "", "UTC DateTime/Duration, ISO 8601 parse/format, fixed offsets, strftime-style format; XPhage source in library/datetime" } },
    { "world",       { "", "", "generational handles: World<T> slot table + Handle<T> (index+generation+world tag), stale/foreign handle detection; XPhage source in library/world" } },
    { "process",     { "", "xprt (xprt_proc_*, fork/execvp)", "argv subprocesses: proc_run/proc_spawn/communicate/wait/try_wait/kill, stdin feed, separate stdout/stderr capture, timeout; POSIX only; XPhage source in library/process" } },
    { "clock",       { "", "xprt (xprt_clock_*, CLOCK_MONOTONIC/QPC)", "monotonic Instant, elapsed/deadline arithmetic, precise sleep (at-least, EINTR-resumed); XPhage source in library/clock" } },
    { "filelock",    { "", "xprt (xprt_lock_*, flock/LockFileEx)", "advisory whole-file locks between processes: shared/exclusive, try (contention is Ok(None)), timeout, probe; XPhage source in library/filelock" } },
    { "signal",    { "", "xprt (xprt_signal_*, sigaction/CRT signal)", "OS signals as pollable counters (watch/pending/take/wait_timeout, shutdown pair, ignore/default/raise); no handler callbacks; XPhage source in library/signal" } },
    { "mmap",      { "", "xprt (xprt_mmap_*, mmap/msync)", "memory-mapped files with bounds-checked byte access (open_read/open_read_write/create, get/set, slice windows, flush/close); no raw pointer escapes; POSIX only, Windows/WASI Err(other); XPhage source in library/mmap" } },
    { "proptest",    { "", "", "property-based testing: seeded generators, greedy shrinking to a smaller counterexample, seed replay; XPhage source in library/proptest" } },
    { "glob",        { "", "", "shell-style path patterns: fnmatch name match, segment path match with **, brace alternation, character classes, sorted filesystem expansion; XPhage source in library/glob" } },
    { "agent",       { "", "", "capability-safe agent primitives: capability tokens, schema-typed tools, budget contract, replayable trace; XPhage source in library/agent" } },
    { "ffi",         { "", "", "FFI contract guards: callback lifetime guard (revoke -> late calls return -1), runtime length/nonnull checks; XPhage source in library/ffi" } },
    { "bytes",       { "", "", "binary encoding: ByteBuffer/ByteReader, endian fields, LEB128 varints + zigzag, length-prefixed framing, CRC-32/FNV-1a; XPhage source in library/bytes" } },
    { "toml",        { "", "", "TOML 1.0 parse/serialize: tables, arrays of tables, dotted keys, datetimes, Result<Toml, TomlError>; XPhage source in library/toml" } },
    { "semver",      { "", "", "Semantic Versioning 2.0.0: strict parse, precedence compare, ^/~/wildcard constraints; XPhage source in library/semver" } },
    { "diagnostics", { "", "", "source maps + compiler-style diagnostic rendering: byte span -> line/col, caret snippet, stage-0 block and xpcompiler one-line formats; XPhage source in library/diagnostics" } },
    { "agent",       { "", "", "capability-safe agent primitives: Capability/Tool/Budget/Trace values; XPhage source in library/agent" } },
    { "ai",          { "", "", "DECLARED ONLY — signatures, no implementation yet (needs a model runtime); library/ai" } },
    { "solver",      { "", "", "DECLARED ONLY — signatures, no implementation yet; library/solver" } },
};

std::vector<std::string> resolve_link_flags(const std::vector<std::string>& imports) {
    std::vector<std::string> flags;
    for (auto& imp : imports) {
        auto it = STDLIB_MODULES.find(imp);
        if (it == STDLIB_MODULES.end()) continue;
        if (!it->second.link_flag.empty())
            flags.push_back(it->second.link_flag);
    }
    return flags;
}

std::vector<std::string> resolve_headers(const std::vector<std::string>& imports) {
    std::vector<std::string> headers;
    for (auto& imp : imports) {
        auto it = STDLIB_MODULES.find(imp);
        if (it == STDLIB_MODULES.end()) continue;
        if (!it->second.header_hint.empty())
            headers.push_back(it->second.header_hint);
    }
    return headers;
}

void list_stdlib_modules() {
    std::cout << "\n  XPhage Standard Library Modules\n";
    std::cout << "  ─────────────────────────────────\n";
    for (auto& [name, mod] : STDLIB_MODULES) {
        std::cout << "  ~link \"" << name << "\"\n"
                  << "    " << mod.note << "\n"
                  << "    link: " << (mod.link_flag.empty() ? "(none)" : mod.link_flag) << "\n\n";
    }
}

} // namespace xphage::linker

// ── Legacy XPhageLinker bridge ─────────────────────────────────
void XPhageLinker::link_library(const std::string& lib_name,
                                 XPhageRuntime& runtime) {
    runtime.write_global("__linked_" + lib_name, "1");
    std::cout << "[linker] ~link \"" << lib_name << "\" resolved\n";
}
