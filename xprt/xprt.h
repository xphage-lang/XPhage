// ============================================================
// xprt.h — XPhage Runtime Library
// Provides: string ops, EventBus, Flux, proc, env
// Compiled as a static C library; called from LLVM IR
// AeonCoreX Lab
// ============================================================
#pragma once
#ifndef XPRT_H
#define XPRT_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

// ── XpStr: heap-managed string (ref-counted) ─────────────────
typedef struct {
    char*    data;
    int64_t  len;
    int64_t  cap;
    /* Deterministic refcount (Stage 5): a fresh XpStr starts at 0
       (an unowned temporary); codegen retains it when it lands in
       an owned slot (binding, parameter, field, container element)
       and releases it when that slot dies or is overwritten. The
       string is freed when a release brings the count to 0.
       Temporaries that never land in a slot simply leak, which is
       safe; a double release is the bug this convention prevents
       by construction (every retain is a deep_clone_value). */
    int64_t  refcount;
} XpStr;
/* Capsule arena (Lysogen Memory Model, Phase 2): a lexical
   region whose aggregate allocations bump-allocate from arena
   chunks and are released in bulk at exit. Capsules nest and
   are thread-local. The compiler (XP3009) proves no aggregate
   allocated inside a capsule escapes it. Outside any capsule
   allocation is plain malloc, unchanged. */
void    xprt_capsule_enter(void);
void    xprt_capsule_exit(void);
void*   xprt_capsule_alloc(int64_t bytes); /* 16-byte aligned */
int64_t xprt_capsule_bytes(void);  /* innermost capsule bytes */
int64_t xprt_capsule_depth(void);  /* nesting depth, this thread */

void    xprt_str_retain(XpStr* s);
void    xprt_str_release(XpStr* s);  // frees at 0; NULL-safe

/* Closure environments: xprt_env_alloc returns a zeroed block of
   `bytes` with a header in front of it: an int64 refcount starting
   at 0 (same convention as XpStr) plus an optional destructor for
   the captured snapshot values, run when a release brings the
   count to 0, just before the block is freed. Retain on copy,
   release on slot death/overwrite. */
void*   xprt_env_alloc(int64_t bytes);
void*   xprt_env_alloc_dtor(int64_t bytes, void (*dtor)(void* env));
/* Native closure box: allocated with xprt_env_alloc(16), holding
   {fn ptr, env ptr}. Retain/release the box; release frees the
   env (running its capture destructor) and then the box. */
void    xprt_closure_retain(void* box);
void    xprt_closure_release(void* box);  // NULL-safe
void    xprt_env_retain(void* env);
void    xprt_env_release(void* env);  // NULL-safe

XpStr*  xprt_str_new(const char* literal);
XpStr*  xprt_str_from_int(int64_t v);
XpStr*  xprt_str_from_uint(uint64_t v);
/* char (Unicode scalar value) and the `str` byte/char primitives (UTF-8 text) */
void    xprt_beam_char(int32_t c);
XpStr*  xprt_str_from_char(int32_t c);
int8_t  xprt_str_byte_at(XpStr* s, int64_t i);
int32_t xprt_str_char_at(XpStr* s, int64_t i);
int64_t xprt_str_char_len_at(XpStr* s, int64_t i);
XpStr*  xprt_str_slice(XpStr* s, int64_t a, int64_t b);
XpStr*  xprt_str_from_float(double v);
XpStr*  xprt_str_from_bool(int v);
XpStr*  xprt_str_concat(XpStr* a, XpStr* b);
/* Independent copy (value semantics: every owned str slot holds
   its own buffer, like std::string on the C++ backends — a clone
   is a copy, never a shared retain). NULL clones to NULL. */
XpStr*  xprt_str_clone(XpStr* s);
/* `s = s + rhs` / `s += rhs` fast path: appends rhs to a IN
   PLACE, growing its capacity geometrically, and returns a.
   Codegen emits this only when the assignment target is exactly
   the left operand's slot, so the target's old value is being
   replaced by the result and no other slot can observe the
   mutation (value copies are independent buffers; a ref
   parameter cannot be assigned to, and a mut_ref target is the
   caller's slot by design). a may be NULL (a default str),
   rhs may be a itself (s = s + s). The result is owned by the
   target slot exactly as a was: no retain/release pairing. */
XpStr*  xprt_str_append_assign(XpStr* a, XpStr* b);
XpStr*  xprt_str_append_cstr(XpStr* a, const char* b, int64_t blen);
XpStr*  xprt_str_concat_cstr(XpStr* a, const char* b);
XpStr*  xprt_str_format(const char* fmt, ...); // f-string helper
int64_t xprt_str_len(XpStr* s);
int     xprt_str_eq(XpStr* a, XpStr* b);
/* Lexicographic, byte-wise (std::string::compare): <0, 0, >0. Null sorts as "". */
int     xprt_str_cmp(XpStr* a, XpStr* b);
int     xprt_str_eq_cstr(XpStr* s, const char* c);
XpStr*  xprt_str_trim(XpStr* s);
XpStr*  xprt_str_upper(XpStr* s);
XpStr*  xprt_str_lower(XpStr* s);
XpStr*  xprt_str_replace(XpStr* s, XpStr* from, XpStr* to);
void    xprt_str_free(XpStr* s);
const char* xprt_str_cstr(XpStr* s);

// ── Beam (print) ──────────────────────────────────────────────
void xprt_beam_str(XpStr* s);
void xprt_beam_int(int64_t v);
void xprt_beam_uint(uint64_t v);
void xprt_beam_float(double v);
void xprt_beam_bool(int v);
void xprt_beam_newline(void);

// ── Scan (input) ──────────────────────────────────────────────
XpStr*  xprt_scan_str(void);
int64_t xprt_scan_int(void);
double  xprt_scan_float(void);

// ── EventBus: typed emit/absorb ──────────────────────────────
typedef void (*XpHandler)(const char* event, const char* data);
void xprt_absorb(const char* event, XpHandler handler);
void xprt_emit(const char* event, const char* data);
void xprt_emit_flush(void);           // drain all pending events

// ── Flux: reactive state ──────────────────────────────────────
typedef void* XpFlux;
typedef void (*XpFluxCb)(XpFlux flux);
XpFlux  xprt_flux_new_int(int64_t v);
XpFlux  xprt_flux_new_float(double v);
XpFlux  xprt_flux_new_str(XpStr* v);
void    xprt_flux_set_int(XpFlux f, int64_t v);
void    xprt_flux_set_float(XpFlux f, double v);
void    xprt_flux_set_str(XpFlux f, XpStr* v);
int64_t xprt_flux_get_int(XpFlux f);
double  xprt_flux_get_float(XpFlux f);
XpStr*  xprt_flux_get_str(XpFlux f);
void    xprt_flux_subscribe(XpFlux f, XpFluxCb cb);
void    xprt_flux_free(XpFlux f);

// ── XpVec: dynamic array ─────────────────────────────────────
/* Small-vector inline storage (Lysogen Memory Model, Phase 5):
 * a fresh Vec is ONE allocation — the 32-byte header followed
 * immediately by XP_VEC_INLINE element words, with `data`
 * pointing at that inline buffer (cap == XP_VEC_INLINE). The
 * header is padded to 32 bytes so the inline words start at a
 * 16-byte boundary whenever the allocation itself is 16-byte
 * aligned (capsule arena always; mainstream malloc), keeping
 * the element stream SIMD-friendly. Growth past the inline
 * capacity moves `data` to its own allocation; a clone is also
 * a single allocation (header + cap words). Generated code
 * addresses data/len/cap at offsets 0/8/16 — those offsets are
 * a stable layout contract and must not move; the pad word at
 * offset 24 is reserved. */
#define XP_VEC_INLINE 8
typedef struct {
    /* Element slots are fixed 8-byte words on EVERY target
     * (ints/bools/chars by value, floats bit-cast, pointers as
     * the pointer value) — generated code loads/stores i64
     * slots inline. On a 32-bit target (wasm32) sizeof(void*)
     * is 4, so the array must NOT be void**: that allocated
     * half the slot width and Vec growth wrote out of bounds. */
    uint64_t* data;
    int64_t  len;
    int64_t  cap;
    int64_t  reserved; /* pad to 32 bytes: inline data alignment */
} XpVec;

XpVec*  xprt_vec_new(void);
void    xprt_vec_push(XpVec* v, void* item);
/* Word variants: the full 8-byte slot, no pointer truncation
 * on 32-bit targets. Codegen uses these. */
void     xprt_vec_push_word(XpVec* v, uint64_t item);
uint64_t xprt_vec_get_word(XpVec* v, int64_t i);
uint64_t xprt_vec_pop_word(XpVec* v);
void     xprt_vec_set_word(XpVec* v, int64_t i, uint64_t item);
uint64_t xprt_vec_remove_at_word(XpVec* v, int64_t i);
void*   xprt_vec_get(XpVec* v, int64_t i);               // panics (xprt_panic) when i is out of range
void*   xprt_vec_pop(XpVec* v);                          // panics when the Vec is empty
int64_t xprt_vec_len(XpVec* v);
void    xprt_vec_free(XpVec* v);
XpVec*  xprt_vec_clone(const XpVec* v);
void    xprt_vec_set(XpVec* v, int64_t i, void* item);   // panics (xprt_panic) when i is out of range
void    xprt_vec_clear(XpVec* v);
/* Grow capacity to at least n elements in one allocation
 * (Lysogen Phase 7: Vec.reserve / profile-guided presizing).
 * No-op when n <= cap or n <= 0; length and elements unchanged. */
void    xprt_vec_reserve(XpVec* v, int64_t n);
/* Profile-guided optimization runtime (Lysogen Phase 7).
 * xprt_pgo_init(path) arms training counters and registers an
 * atexit writer; xprt_pgo_hit(key) counts one execution of the
 * instrumented site named by key (compiler-generated, e.g.
 * "pulse|main|main.xp|3"). The profile file is plain text:
 * one "hit <key> <count>" line per site plus "alloc|<name> <n>"
 * allocation/cache counters. Both are no-ops until init, so a
 * non-training binary pays one predictable branch. */
void    xprt_pgo_init(const char* path);
void    xprt_pgo_hit(const char* key);
/* Cheap counters: register a compiler-assigned site id once,
 * then count hits by id (atomic increment, no string lookup). */
void    xprt_pgo_register(int64_t id, const char* key);
void    xprt_pgo_hit_id(int64_t id);
void*   xprt_vec_remove_at(XpVec* v, int64_t i);         // panics when i is out of range
_Noreturn void xprt_panic(XpStr* msg);   // print `panic: <msg>` to stderr, exit(101)   // independent copy (by-value parameter semantics)

// ── XpHMap / XpHSet: typed hash containers ──────────────────
// Insertion-ordered hash tables backing the language's builtin
// Map<K, V> / Set<T> types on the LLVM and native backends (the
// C++ backends use the generated _xp_map / _xp_set, same
// semantics). Keys and values are 8-byte slots in
// the same convention as XpVec elements: integers/bools/chars are
// stored by value, floats as their bit pattern, and pointers
// (str, Vec, Map, Set, ...) as the pointer itself. A table is
// created either in "str key" mode — keys are XpStr* and are
// hashed and compared BY CONTENT — or in integer mode, where the
// slot bits are the key. Enumeration (xprt_hmap_keys / values /
// xprt_hset_to_vec) returns entries in INSERTION order on every
// backend: overwriting a key keeps its original position, and a
// removed-then-reinserted key moves to the end. Sorted order is
// available explicitly (the collections module's sorted
// variants). xprt_hmap_get on a missing
// key panics via xprt_panic, matching Map.get's contract on the
// C++ backends.
typedef void XpHMap;
typedef void XpHSet;
XpHMap*  xprt_hmap_new(int64_t str_key);
XpHMap*  xprt_hmap_new_blob(int64_t key_words);   // composite keys: slot points to key_words flattened words, hashed/compared by content
/* Descriptor-aware blob keys: the slot points to the key's word
   block and `desc` describes its layout (see xprt_agg_clone
   grammar, plus B<inner> for a word that points to a nested
   block). Hashing/equality follow the descriptor, so a str
   field hashes by CONTENT, not by pointer — the plain blob
   mode above compared raw words and could not find a forge/enum
   key with a str field unless the identical string object was
   reused. */
XpHMap*  xprt_hmap_new_blob_desc(const char* desc);
XpHSet*  xprt_hset_new_blob_desc(const char* desc);
void     xprt_hmap_set(XpHMap* m, uint64_t key, uint64_t val);
int      xprt_hmap_has(XpHMap* m, uint64_t key);
uint64_t xprt_hmap_get(XpHMap* m, uint64_t key);
uint64_t xprt_hmap_get_or(XpHMap* m, uint64_t key, uint64_t dflt);
int      xprt_hmap_remove(XpHMap* m, uint64_t key);   // 1 if an entry was removed
int64_t  xprt_hmap_len(XpHMap* m);
void     xprt_hmap_clear(XpHMap* m);
XpVec*   xprt_hmap_keys(XpHMap* m);
XpVec*   xprt_hmap_values(XpHMap* m);
XpHMap*  xprt_hmap_clone(const XpHMap* m);
void     xprt_hmap_free(XpHMap* m);
XpHSet*  xprt_hset_new(int64_t str_elem);
XpHSet*  xprt_hset_new_blob(int64_t key_words);   // composite elements: same blob-key mode as xprt_hmap_new_blob
int      xprt_hset_add(XpHSet* s, uint64_t elem);     // 1 if newly inserted
int      xprt_hset_has(XpHSet* s, uint64_t elem);
int      xprt_hset_remove(XpHSet* s, uint64_t elem);  // 1 if an element was removed
int64_t  xprt_hset_len(XpHSet* s);
void     xprt_hset_clear(XpHSet* s);
XpVec*   xprt_hset_to_vec(XpHSet* s);
XpHSet*  xprt_hset_clone(const XpHSet* s);
void     xprt_hset_free(XpHSet* s);

/* ── Aggregate deep copy / equality (native backend) ──────────
   Descriptor grammar (one char per scalar kind, <> nesting):
     i int/bool/char   f float   s str   k closure   p pointer
     V<elem>           Vec
     M<key,value>      Map
     S<elem>           Set
     F<f0,f1,...>      forge/tuple block (one word per field)
     E<v0;v1;...>      enum block (word 0 = tag, then payload;
                       each vi is a comma list of payload descs)
   xprt_agg_clone deep-copies per descriptor (str slots copied,
   closure slots retained); xprt_agg_eq is structural equality. A NULL
   aggregate clones to an empty aggregate of the same shape.
   xprt_agg_free is the exact inverse of xprt_agg_clone: it
   releases str/closure slots, recursively frees nested
   aggregates, then frees the container/block itself. It is
   NULL-safe. The caller must own the value uniquely (every
   slot in it was copied in by clone/copy semantics); freeing
   a value that aliases another owner's slots is a double
   free. `p` (raw pointer / opaque) slots are never freed. */
void*   xprt_agg_clone(void* v, const char* desc);
/* Assign src into the EXISTING forge/enum block dst in place
   (`self = value` inside a method: the caller's block keeps its
   identity, its contents become a deep copy of src). The old
   contents are released per descriptor; alias-safe (src may be
   dst itself or share slots with it). */
void    xprt_agg_assign(void* dst, void* src, const char* desc);
/* Force heap allocation for copies whose target lives
   outside the active capsule (element/field/store copies);
   nestable, per-thread. */
void    xprt_alloc_heap_push(void);
void    xprt_alloc_heap_pop(void);
int     xprt_agg_eq(void* a, void* b, const char* desc);
/* Lexicographic ordering per descriptor (forge fields in
   declaration order, enum tag then payload, str by content,
   containers element-wise): <0, 0, >0. Matches the C++
   backends' generated operator<. */
int     xprt_agg_cmp(void* a, void* b, const char* desc);
/* Ordering over a composite key block by key-layout descriptor
   (the xprt_hmap_new_blob_desc grammar). */
int     xprt_key_cmp(void* a, void* b, const char* desc);
void    xprt_agg_free(void* v, const char* desc);
/* Free one owned word per its descriptor (the element/value
   half of xprt_agg_free: "s" releases, "V<...>" frees the Vec,
   scalars are no-ops). NULL-safe. */
void    xprt_word_free(uint64_t w, const char* desc);
/* FFI struct-by-value marshal between a native forge word block
   and the equivalent C struct layout (descriptor grammar in
   xprt.c). Used by the Lysogen backend's extern calls. */
int64_t xprt_ffi_size(const char* desc);
void    xprt_ffi_pack(void* block, const char* desc, void* buf);
void    xprt_ffi_unpack(void* buf, const char* desc, void* block);

/* Displaced-element freeing container operations (native
   backend): identical semantics to the plain operations, but
   the value a container stops owning is freed deterministically
   per its descriptor instead of leaking — Vec.set/clear, the
   overwritten Map value and the duplicate incoming Map key /
   Set element, Map/Set remove and clear. Safe under value-copy
   semantics: every escape from a container (get, keys, values,
   assignment, parameter, return) copies, so the
   container's slot is the unique owner of the displaced word. */
void    xprt_vec_set_free(XpVec* v, int64_t i, void* item, const char* desc);
void    xprt_vec_clear_free(XpVec* v, const char* desc);
void    xprt_hmap_set_free(XpHMap* m, uint64_t key, uint64_t val,
                           const char* kdesc, const char* vdesc);
int     xprt_hmap_remove_free(XpHMap* m, uint64_t key,
                              const char* kdesc, const char* vdesc);
void    xprt_hmap_clear_free(XpHMap* m, const char* kdesc, const char* vdesc);
int     xprt_hset_add_free(XpHSet* s, uint64_t elem, const char* desc);
int     xprt_hset_remove_free(XpHSet* s, uint64_t elem, const char* desc);
void    xprt_hset_clear_free(XpHSet* s, const char* desc);

// ── XpMap: string→void* hash map ─────────────────────────────
typedef void* XpMap;
XpMap   xprt_map_new(void);
void    xprt_map_set(XpMap m, const char* key, void* val);
void*   xprt_map_get(XpMap m, const char* key);
int     xprt_map_has(XpMap m, const char* key);
void    xprt_map_free(XpMap m);

// ── Process capture (proc keyword) ───────────────────────────
XpStr*  xprt_proc(const char* cmd);

// ── Environment (env keyword) ────────────────────────────────
XpStr*  xprt_env_get(const char* key);

// ── Math helpers ─────────────────────────────────────────────
int64_t xprt_min_i64(int64_t a, int64_t b);
int64_t xprt_max_i64(int64_t a, int64_t b);
int64_t xprt_clamp_i64(int64_t v, int64_t lo, int64_t hi);
double  xprt_pow(double b, double e);

// ── Chrono (chronos keyword) ─────────────────────────────────
void    xprt_chronos(int64_t ms);

// ── Bypass (system call) ─────────────────────────────────────
void    xprt_bypass(const char* cmd);


// ── FS / SYS primitives (io / os stdlib modules) ─────────────
// Fallible fs/sys calls return int64 status: 0 ok, else an
// IoError kind code (1 NotFound, 2 PermissionDenied,
// 3 AlreadyExists, 4 IsDirectory, 5 NotDirectory, 6 NotEmpty,
// 7 InvalidInput, 8 Other). String results go to a shared
// scratch slot read via xprt_fs_result(); the message for the
// most recent failure via xprt_fs_errmsg(). write/append/copy
// instead return bytes (>= 0) on success or -kind on failure.
const char* xprt_fs_result(void);
/* Binary-safe result-slot readback (embedded NULs included). */
int64_t xprt_fs_result_len(void);
int64_t xprt_fs_result_byte(int64_t i);
const char* xprt_byte_str(int64_t v);
const char* xprt_fs_errmsg(void);
int64_t xprt_fs_last_kind(void);
int64_t xprt_fs_read(const char* path);
int64_t xprt_fs_write(const char* path, const char* content);
int64_t xprt_fs_write_len(const char* path, const char* content, int64_t len);
int64_t xprt_fs_append_len(const char* path, const char* content, int64_t len);
int64_t xprt_fs_append(const char* path, const char* content);
int64_t xprt_fs_remove(const char* path);
int64_t xprt_fs_mkdir(const char* path);
int64_t xprt_fs_mkdir_all(const char* path);
int64_t xprt_fs_copy(const char* src, const char* dst);
int64_t xprt_fs_rename(const char* src, const char* dst);
int64_t xprt_fs_list(const char* path);
int64_t xprt_fs_size(const char* path);
int64_t xprt_fs_exists(const char* path);
int64_t xprt_fs_is_dir(const char* path);
int64_t xprt_fs_is_file(const char* path);
int64_t xprt_fs_mtime_ms(const char* path);
int64_t xprt_fs_set_mtime_ms(const char* path, int64_t ms);
int64_t xprt_fs_is_symlink(const char* path);
int64_t xprt_fs_is_executable(const char* path);
int64_t xprt_fs_canonical(const char* path);
/* Mode bits (07777) or -1 + last_kind; set validates the range. */
int64_t xprt_fs_permissions(const char* path);
int64_t xprt_fs_set_permissions(const char* path, int64_t mode);
/* Stored symlink target via the result slot (POSIX; Windows
 * reports kind 8, not implemented). Create allows dangling. */
int64_t xprt_fs_read_link(const char* path);
int64_t xprt_fs_create_symlink(const char* target, const char* link_path);
int64_t xprt_fs_temp_file(void);
int64_t xprt_sys_cwd(void);
int64_t xprt_sys_chdir(const char* path);
int64_t xprt_sys_env_get(const char* key);
int64_t xprt_sys_env_set(const char* key, const char* val);
int64_t xprt_sys_env_remove(const char* key);
/* Whole-environment snapshot for os_env_all: snapshot returns
 * the pair count (sorted by key, first duplicate wins); pairs
 * are read back by index until the next snapshot on this
 * thread. Out-of-range indices read as "". */
int64_t xprt_sys_env_snapshot(void);
const char* xprt_sys_env_key_at(int64_t i);
const char* xprt_sys_env_value_at(int64_t i);
int64_t xprt_sys_isatty(int64_t fd);
const char* xprt_sys_temp_dir(void);
const char* xprt_sys_home_dir(void);
const char* xprt_sys_platform(void);
const char* xprt_sys_arch(void);
int64_t xprt_sys_is_64bit(void);
int64_t xprt_sys_hostname(void);
int64_t xprt_sys_username(void);
int64_t xprt_sys_cpu_count(void);
int64_t xprt_sys_cpu_model(void);
int64_t xprt_sys_ram_mb(int64_t want_free);
int64_t xprt_sys_uptime_ms(void);
int64_t xprt_sys_time_ms(void);
int64_t xprt_sys_time_ns(void);
/* CLOCK primitives (clock module): monotonic nanoseconds from an
 * unspecified epoch (CLOCK_MONOTONIC on POSIX, QPC on Windows --
 * never stepped by NTP/manual changes, unlike xprt_sys_time_*),
 * the clock's reported resolution, and a sleep of AT LEAST ns
 * (ns <= 0 is a no-op; POSIX resumes nanosleep after EINTR,
 * Windows Sleeps the bulk and spins the final ~2 ms).
 * Only differences between readings are meaningful. */
int64_t xprt_clock_monotonic_ns(void);
int64_t xprt_clock_resolution_ns(void);
void    xprt_clock_sleep_ns(int64_t ns);
/* FILELOCK primitives (filelock module): advisory whole-file
 * locks for cooperating processes (flock(2) on POSIX,
 * LockFileEx on Windows). acquire opens/creates the file and
 * returns a generation-checked handle (> 0), 0 when a
 * nonblocking request found an incompatible lock held, or
 * -kind (the IoError kinds) on failure. mode: 1 shared,
 * 2 exclusive. release unlocks and closes exactly once; a
 * stale/forged handle panics by name. WASI has no file locks:
 * acquire returns -8 (other) naming the platform. */
int64_t xprt_lock_acquire(const char* path, int64_t mode, int64_t blocking);
int64_t xprt_lock_release(int64_t handle);
/* SIGNAL primitives (signal module): OS signals as pollable
 * counters, never callbacks -- the handler only bumps a
 * volatile sig_atomic_t (async-signal-safe), XPhage code
 * polls/takes at points it chooses. Ids are the module's
 * canonical SIGNAL_* 1..12, mapped to OS numbers here (they
 * differ by platform); no SIGKILL/SIGSTOP, uncatchable.
 * disposition mode: 0 default (clears count), 1 ignore,
 * 2 watch. Fallible calls return 0 or -kind. POSIX: all
 * twelve via sigaction/SA_RESTART. Windows: SIGINT/SIGTERM
 * only via the CRT, the rest -8 (other). WASI: none, -8. */
int64_t xprt_signal_disposition(int64_t id, int64_t mode);
int64_t xprt_signal_take(int64_t id);
int64_t xprt_signal_peek(int64_t id);
int64_t xprt_signal_raise(int64_t id);
int64_t xprt_signal_supported(int64_t id);
/* MMAP primitives (mmap module): memory-mapped regular
 * files, bounds-checked byte access, no raw pointer escapes.
 * open mode: 1 read-only, 2 read-write; create_len > 0
 * (mode 2) creates/truncates to exactly that length first,
 * 0 maps the existing file at its size then (empty and
 * non-regular files are refused). Length is fixed at open.
 * get returns 0..255 or -kind; set/flush return 0 or -kind
 * (set on a read-only mapping is -2). Handles are
 * generation-checked; close consumes exactly once (stale
 * panics by name) and msyncs read-write mappings first.
 * POSIX mmap/msync MAP_SHARED; Windows/WASI open is -8
 * (other) naming the platform. */
int64_t xprt_mmap_open(const char* path, int64_t mode, int64_t create_len);
int64_t xprt_mmap_len(int64_t handle);
int64_t xprt_mmap_get(int64_t handle, int64_t i);
int64_t xprt_mmap_set(int64_t handle, int64_t i, int64_t v);
int64_t xprt_mmap_flush(int64_t handle);
int64_t xprt_mmap_close(int64_t handle);
/* Program arguments: the generated entry point calls
 * xprt_args_init(argc, argv) before any user code runs; the
 * values are copied, so the runtime owns them. Index 0 is the
 * program name as invoked. xprt_arg_get returns "" for an
 * out-of-range index (callers check xprt_arg_count first). */
void    xprt_args_init(int argc, char** argv);
int64_t xprt_arg_count(void);
const char* xprt_arg_get(int64_t i);
// ── NET primitives (net stdlib module) ──────────────────────
// Same contract as the fs/sys primitives above: status calls
// return 0 ok / an IoError kind (the fs kinds 1-8 plus the net
// kinds 9 ConnectionRefused, 10 TimedOut, 11 HostNotFound,
// 12 ConnectionClosed); calls whose success value is a count or
// a descriptor return it (>= 0) or -kind on failure. Received
// bytes go to the shared scratch slot read via xprt_fs_result()
// (read it immediately, exactly as with xprt_fs_read); the peer
// address of the most recent accept / udp_recv_from goes to a
// net-private slot read via xprt_net_last_peer(). Failure text
// via xprt_fs_errmsg(). Sockets are plain fds; all calls are
// blocking by default (timeouts via xprt_net_set_timeouts);
// xprt_net_set_nonblocking + xprt_net_wait give readiness-based
// async IO on the same sockets.
const char* xprt_net_last_peer(void);
int64_t xprt_net_resolve(const char* host);
int64_t xprt_net_tcp_connect(const char* host, int64_t port);
int64_t xprt_net_tcp_listen(const char* host, int64_t port);
int64_t xprt_net_accept(int64_t fd);
int64_t xprt_net_local_port(int64_t fd);
int64_t xprt_net_local_addr(int64_t fd);
int64_t xprt_net_peer_addr(int64_t fd);
int64_t xprt_net_send(int64_t fd, const char* data);
int64_t xprt_net_send_len(int64_t fd, const char* data, int64_t len);
int64_t xprt_net_recv(int64_t fd, int64_t max);
int64_t xprt_net_close(int64_t fd);
int64_t xprt_net_set_timeouts(int64_t fd, int64_t recv_ms, int64_t send_ms);
/* Async IO readiness: set_nonblocking toggles O_NONBLOCK (status
   0/kind); wait polls one socket for events (1=readable,
   2=writable) up to timeout_ms (-1 = forever) and returns the
   ready mask (0 = timeout) or -kind. A nonblocking recv/send/
   accept that would block fails with kind 10 (timed_out). */
int64_t xprt_net_set_nonblocking(int64_t fd, int64_t on);
int64_t xprt_net_set_option(int64_t fd, int64_t opt, int64_t val);
int64_t xprt_net_wait(int64_t fd, int64_t events, int64_t timeout_ms);
int64_t xprt_net_udp_socket(void);
int64_t xprt_net_udp_bind(const char* host, int64_t port);
int64_t xprt_net_udp_send_to(int64_t fd, const char* host, int64_t port, const char* data);
int64_t xprt_net_udp_send_to_len(int64_t fd, const char* host, int64_t port, const char* data, int64_t len);
int64_t xprt_net_udp_recv_from(int64_t fd, int64_t max);
int64_t xprt_sys_pid(void);
int64_t xprt_sys_ppid(void);
int64_t xprt_sys_exec(const char* cmd);
int64_t xprt_sys_exec_detach(const char* cmd);
/* Run cmd via the shell, capturing stdout exactly (binary-safe,
 * no trailing-newline strip) into the result slot. Returns 0 when
 * the command ran (whatever its exit code), otherwise an IoError
 * kind when it could not be spawned at all. The exit code of a
 * command that ran is read back with xprt_sys_capture_code():
 * >= 0 is the exit status, -N means killed by signal N (POSIX). */
int64_t xprt_sys_capture(const char* cmd);
int64_t xprt_sys_capture_code(void);
/* PROC primitives (process module): argv subprocesses, no shell.
 * Stage argv (clear/push), spawn (handle > 0 or -kind; a child
 * that cannot exec reports its errno through an error pipe, so
 * a missing program is -1 not_found at spawn, never exit 127).
 * communicate feeds stdin + drains stdout (result slot) and
 * stderr (xprt_proc_stderr slot) concurrently, optional SIGKILL
 * deadline; code via xprt_proc_code() (>= 0 exit, -N signal).
 * wait returns the code or -1000-kind; try_wait returns
 * INT32_MAX while running, else the cached code; kill returns
 * 1 sent / 0 already exited / -kind. Consumed/forged handles
 * panic by name. POSIX only: Windows/WASI spawn is -8. */
void    xprt_proc_argv_clear(void);
void    xprt_proc_argv_push(const char* arg);
int64_t xprt_proc_spawn(const char* cwd);
int64_t xprt_proc_pid(int64_t handle);
int64_t xprt_proc_communicate(int64_t handle, const char* data, int64_t len, int64_t timeout_ms);
int64_t xprt_proc_wait(int64_t handle);
int64_t xprt_proc_try_wait(int64_t handle);
int64_t xprt_proc_kill(int64_t handle, int64_t sig);
int64_t xprt_proc_code(void);
int64_t xprt_proc_timed_out(void);
const char* xprt_proc_stderr(void);
int64_t xprt_proc_stderr_len(void);
int64_t xprt_proc_stderr_byte(int64_t i);
/* Read stdin to EOF exactly (binary-safe) into the result slot.
 * Returns 0; a second call at EOF yields the empty slot. */
int64_t xprt_sys_read_stdin(void);
void    xprt_sys_exit(int64_t code);
const char* xprt_sys_read_line(const char* prompt);
void    xprt_print(const char* msg);
void    xprt_println(const char* msg);
void    xprt_eprint(const char* msg);
void    xprt_eprintln(const char* msg);


// ── CRYPT primitives (crypt stdlib module) ───────────────────
// OpenSSL EVP loaded at runtime (libcrypto), never hand-rolled.
// Status calls return 0 ok / kind (7 invalid input, 8 crypto
// failure incl. OpenSSL absent); results in xprt_fs_result(),
// second result (private key) in xprt_crypt_result2(); verify
// calls return 1 valid / 0 invalid. Binary values are hex.
const char* xprt_crypt_result2(void);
int64_t xprt_crypt_hash(const char* algo, const char* data);
int64_t xprt_crypt_hash_file(const char* path);
int64_t xprt_crypt_hmac(const char* algo, const char* data, const char* key);
int64_t xprt_crypt_rand_bytes(int64_t n);
int64_t xprt_crypt_rand_int(int64_t lo, int64_t hi);
int64_t xprt_crypt_uuid(int64_t version);
int64_t xprt_crypt_aes_encrypt(const char* plain, const char* key_hex, const char* iv_hex);
int64_t xprt_crypt_aes_decrypt(const char* ct_hex, const char* key_hex, const char* iv_hex);
int64_t xprt_crypt_rsa_generate(int64_t bits);
int64_t xprt_crypt_rsa_encrypt(const char* data, const char* public_pem);
int64_t xprt_crypt_rsa_decrypt(const char* ct_hex, const char* private_pem);
int64_t xprt_crypt_rsa_sign(const char* data, const char* private_pem);
int64_t xprt_crypt_rsa_verify(const char* data, const char* sig_hex, const char* public_pem);
int64_t xprt_crypt_ed25519_generate(void);
int64_t xprt_crypt_ed25519_sign(const char* msg, const char* private_hex);
int64_t xprt_crypt_ed25519_verify(const char* msg, const char* sig_hex, const char* public_hex);
int64_t xprt_crypt_x25519_generate(void);
int64_t xprt_crypt_x25519_shared(const char* our_private_hex, const char* their_public_hex);
int64_t xprt_crypt_encode(const char* kind, const char* data);
int64_t xprt_crypt_decode(const char* kind, const char* data);
int64_t xprt_crypt_rand_token(int64_t n);
int64_t xprt_crypt_aes_encrypt_aad(const char* p,const char* k,const char* iv,const char* aad);
int64_t xprt_crypt_aes_decrypt_aad(const char* c,const char* k,const char* iv,const char* aad);
int64_t xprt_crypt_chacha_encrypt(const char* p,const char* k,const char* n,const char* aad);
int64_t xprt_crypt_chacha_decrypt(const char* c,const char* k,const char* n,const char* aad);
int64_t xprt_crypt_hkdf_sha256(const char* ikm_hex,const char* salt_hex,const char* info,int64_t out_len);
int64_t xprt_crypt_pbkdf2_sha256(const char* pass,const char* salt_hex,int64_t iter,int64_t out_len);
int64_t xprt_crypt_scrypt(const char* pass,const char* salt_hex,int64_t n,int64_t r,int64_t p,int64_t out_len);
int64_t xprt_crypt_hotp(const char* secret_hex,int64_t counter,int64_t digits);
int64_t xprt_crypt_const_time_eq(const char* a,const char* b);
int64_t xprt_crypt_hmac_b64url(const char* data,const char* key);

// ── TASK primitives (task stdlib module: OS threads) ────────
// A spawned task runs a closure box { int64_t (*fn)(void* env);
// void* env; } -- the C ABI of an XPhage `pulse() -> int` value
// (see fn_type.hpp is_c_callback_type). xprt_task_spawn retains
// the box and releases that retain when the task finishes, so
// the closure (and its captured snapshot) outlives the spawner
// even if the spawning binding dies first. Handles are opaque
// int64 ids (generation-encoded: a stale/joined/freed handle is
// a panic, never a silent alias of a new object). Misuse --
// joining twice, joining yourself, sending on a closed channel,
// using a freed channel/atomic/mutex, locking a mutex you
// already hold -- panics (exit 101) with a named message.
// Channels are bounded (capacity >= 1): send blocks while full,
// recv blocks while empty; after close, recv drains the buffer
// and then reports closed via xprt_task_recv_ok() == 0 (a
// thread-local flag set by the recv call on the same thread).
int64_t xprt_task_spawn(void* closure_box);
int64_t xprt_task_join(int64_t handle);
int64_t xprt_task_current_id(void);
void    xprt_task_yield(void);
int64_t xprt_task_channel(int64_t capacity);
void    xprt_task_send(int64_t channel, int64_t value);
int64_t xprt_task_recv(int64_t channel);
int64_t xprt_task_recv_ok(void);
void    xprt_task_close(int64_t channel);
void    xprt_task_channel_free(int64_t channel);
int64_t xprt_task_atomic_new(int64_t initial);
int64_t xprt_task_atomic_get(int64_t atomic_);
void    xprt_task_atomic_set(int64_t atomic_, int64_t value);
int64_t xprt_task_atomic_add(int64_t atomic_, int64_t delta); // returns the NEW value
int64_t xprt_task_atomic_swap(int64_t atomic_, int64_t value); // returns the OLD value
int64_t xprt_task_atomic_cas(int64_t atomic_, int64_t expected, int64_t desired); // 1 if swapped
void    xprt_task_atomic_free(int64_t atomic_);
int64_t xprt_task_mutex_new(void);
int64_t xprt_task_with_lock(int64_t mutex, void* closure_box);
void    xprt_task_mutex_free(int64_t mutex);
// Result slot for typed Echo (task module): one byte string + one
// double, generation-checked handle like the other task handles.
// The extern str ABI is const char*, so the value crosses with an
// explicit length both ways (NUL bytes survive); get_str returns
// the slot's buffer (valid until free), get_len/get_byte are the
// exact-bytes readback.
int64_t xprt_task_slot_new(void);
void    xprt_task_slot_set_str(int64_t slot, const char* v, int64_t len);
const char* xprt_task_slot_get_str(int64_t slot);
int64_t xprt_task_slot_get_len(int64_t slot);
int64_t xprt_task_slot_get_byte(int64_t slot, int64_t i);
void    xprt_task_slot_set_float(int64_t slot, double v);
double  xprt_task_slot_get_float(int64_t slot);
void    xprt_task_slot_free(int64_t slot);

// ── GFX primitives (gfx stdlib module: SDL2 + OpenGL) ───────
// SDL2 (window, 2D renderer, events) and OpenGL (basic 3D
// triangles) are loaded at RUNTIME (dlopen/LoadLibrary), like
// OpenSSL for crypt/TLS: no link-time dependency, and a machine
// without SDL2 gets a named error from xprt_gfx_last_error(),
// never a loader failure. One window at a time; call from the
// main task (SDL's own requirement on several platforms).
// Colors are packed int64 0xRRGGBBAA. Status calls return 1 on
// success, 0 on failure (message in xprt_gfx_last_error()).
int64_t xprt_gfx_available(void);   // 1 if SDL2 loads
const char* xprt_gfx_last_error(void);
int64_t xprt_gfx_open(const char* title, int64_t w, int64_t h, int64_t gl);
void    xprt_gfx_close(void);
int64_t xprt_gfx_poll(void);        // 1 while running, 0 on quit/escape
int64_t xprt_gfx_key_down(int64_t scancode);
int64_t xprt_gfx_mouse_x(void);
int64_t xprt_gfx_mouse_y(void);
int64_t xprt_gfx_mouse_down(void);  // button bitmask
void    xprt_gfx_clear(int64_t color);
void    xprt_gfx_rect(int64_t x, int64_t y, int64_t w, int64_t h, int64_t color);
void    xprt_gfx_line(int64_t x1, int64_t y1, int64_t x2, int64_t y2, int64_t color);
void    xprt_gfx_point(int64_t x, int64_t y, int64_t color);
void    xprt_gfx_present(void);
int64_t xprt_gfx_read_pixel(int64_t x, int64_t y); // packed color, -1 if unreadable
void    xprt_gfx_gl_clear(int64_t color);
void    xprt_gfx_gl_vertex(double x, double y, double z, int64_t color);
void    xprt_gfx_gl_present(void);
int64_t xprt_gfx_gl_read_pixel(int64_t x, int64_t y);
void    xprt_gfx_delay(int64_t ms);
int64_t xprt_gfx_ticks(void);
// Images (uncompressed 24/32-bit BMP) and audio (PCM WAV) over
// the same runtime-loaded SDL2. Handles are slot+generation ints;
// 0 on failure (message in xprt_gfx_last_error()).
int64_t xprt_gfx_image_load_bmp(const char* path);
int64_t xprt_gfx_image_width(int64_t handle);
int64_t xprt_gfx_image_height(int64_t handle);
int64_t xprt_gfx_image_draw(int64_t handle, int64_t x, int64_t y);
void    xprt_gfx_image_free(int64_t handle);
int64_t xprt_gfx_audio_load_wav(const char* path);
int64_t xprt_gfx_audio_play(int64_t handle);
int64_t xprt_gfx_audio_playing(void);
void    xprt_gfx_audio_stop(void);
void    xprt_gfx_audio_free(int64_t handle);

// ── Vulkan primitives (gfx module, runtime-loaded) ──────────
// libvulkan/vulkan-1.dll loaded at runtime like SDL2/OpenSSL:
// no link-time dependency. Subset: instance + physical-device
// enumeration, compute buffers (embedded multiply shader or a
// caller-supplied SPIR-V compute shader from file), and
// offscreen rendering (render target: clear + colored
// triangles, embedded shaders or a caller-supplied SPIR-V
// fragment shader, pixel readback). No window surface/
// swapchain yet. Status 1 ok / 0 fail (xprt_vk_last_error()).
int64_t xprt_vk_available(void);
const char* xprt_vk_last_error(void);
int64_t xprt_vk_init(void);
void    xprt_vk_shutdown(void);
int64_t xprt_vk_device_count(void);
const char* xprt_vk_device_name(int64_t index);
int64_t xprt_vk_device_type(int64_t index);
const char* xprt_vk_api_version(void);
int64_t xprt_vk_buffer_new(int64_t count);
void    xprt_vk_buffer_set(int64_t handle, int64_t index, int64_t value);
int64_t xprt_vk_buffer_get(int64_t handle, int64_t index);
int64_t xprt_vk_compute_mul(int64_t handle, int64_t factor);
/* Custom SPIR-V compute shader from file. Contract: entry
   "main", binding 0 = int32 storage buffer, push constants
   {int32 push; int32 count}; groups_x = X workgroups. */
int64_t xprt_vk_compute_spirv_file(int64_t handle, const char* path,
                                   int64_t groups_x, int64_t push_value);
void    xprt_vk_buffer_free(int64_t handle);
/* Offscreen render target. Triangles use Vulkan NDC
   (x -1..1 left..right, y -1..1 top..bottom) and packed
   0xRRGGBBAA colors. Fragment shader contract: entry "main",
   input location 0 = vec4 color, output location 0 = vec4.
   xprt_vk_target_pixel returns packed 0xRRGGBBAA or -1. */
int64_t xprt_vk_target_new(int64_t w, int64_t h);
void    xprt_vk_target_clear(int64_t handle, int64_t color);
int64_t xprt_vk_target_triangle(int64_t handle,
                                double x1, double y1, double x2, double y2,
                                double x3, double y3, int64_t color);
int64_t xprt_vk_target_fragment_file(int64_t handle, const char* path);
int64_t xprt_vk_target_render(int64_t handle);
int64_t xprt_vk_target_pixel(int64_t handle, int64_t x, int64_t y);
void    xprt_vk_target_free(int64_t handle);

// ── GC / arena (Phase 8+) ────────────────────────────────────
void    xprt_gc_collect(void);

// ── Extended numeric types (decimal / bigint / SIMD) ─────────
// Declarations live in xprt_numeric.h, included here so a
// consumer of the runtime header sees the whole surface.
#include "xprt_numeric.h"

#ifdef __cplusplus
}
#endif
#endif // XPRT_H
