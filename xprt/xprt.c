// ============================================================
// xprt.c — XPhage Runtime Library
// Production implementation: strings, events, flux, proc, env
// AeonCoreX Lab
// ============================================================
#define _DEFAULT_SOURCE   /* useconds_t, popen */
#if !defined(__OpenBSD__) && !defined(__DragonFly__)
  /* OpenBSD: _POSIX_C_SOURCE hides BSD types (u_long in
   * sys/sysctl.h) and no feature macro restores them; the
   * default visibility there is what this file needs.
   * DragonFly: same story, worse -- with _POSIX_C_SOURCE (and
   * a hand-defined __BSD_VISIBLE, which is an output of
   * sys/cdefs.h there, not an input) its headers hide even
   * POSIX.1-2008 names this file uses (SA_RESTART in
   * signal.h, realpath in stdlib.h), so the runtime did not
   * compile at all. Default visibility is correct there. */
  #define _POSIX_C_SOURCE 200809L
#endif
#if defined(__FreeBSD__) || defined(__OpenBSD__)
  /* _POSIX_C_SOURCE alone hides BSD extensions this file uses
   * (sysctlbyname, gettimeofday, u_int in sys/sysctl.h). */
  #define __BSD_VISIBLE 1
#endif
#ifdef __NetBSD__
  #define _NETBSD_SOURCE
#endif
#ifdef __APPLE__
  /* Without this, _POSIX_C_SOURCE hides Darwin extensions this
   * file uses (NI_MAXHOST/NI_MAXSERV, _SC_NPROCESSORS_ONLN). */
  #define _DARWIN_C_SOURCE
#endif
#include "xprt.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <ctype.h>
#include <math.h>
#include <time.h>
#include <errno.h>

#ifdef _WIN32
  #ifndef WIN32_LEAN_AND_MEAN
    #define WIN32_LEAN_AND_MEAN
  #endif
  #ifndef NOMINMAX
    #define NOMINMAX
  #endif
  /* Winsock2 must precede windows.h, which otherwise pulls in
   * the Winsock 1 header and conflicts with it. The net
   * primitives at the end of this file are Winsock2-backed. */
  #include <winsock2.h>
  #include <ws2tcpip.h>
  #include <windows.h>
  #include <direct.h>   /* _mkdir, _getcwd, _chdir */
  #include <io.h>       /* _open, _close, _fileno */
  #include <process.h>  /* _getpid */
  #include <tlhelp32.h> /* parent-pid lookup */
  /* A function, not a bare Sleep cast: Sleep((DWORD)-1) is
   * Sleep(INFINITE), so a negative sleep must never reach it. */
  static void xprt_sleep_ms_impl(int64_t ms) {
      if (ms > 0) Sleep((DWORD)ms);
  }
  #define xprt_sleep_ms(ms) xprt_sleep_ms_impl(ms)
  /* MSVC has no POSIX names for these; map to the CRT equivalents.
     All _WIN32-only: POSIX builds are untouched. */
  #define strdup _strdup
  #define fileno _fileno
  #define getpid _getpid
  #define getcwd _getcwd
  #define chdir _chdir
  #define open _open
  #define close _close
  #define popen _popen
  #define pclose _pclose
  #ifndef S_ISREG
    #define S_ISREG(m) (((m) & S_IFMT) == S_IFREG)
  #endif
  #ifndef S_ISDIR
    #define S_ISDIR(m) (((m) & S_IFMT) == S_IFDIR)
  #endif
  #ifndef ENOTDIR
    #define ENOTDIR 20
  #endif
  #ifndef EISDIR
    #define EISDIR 21
  #endif
  #ifndef ENAMETOOLONG
    #define ENAMETOOLONG 36
  #endif
  /* MSVC has struct timespec but no clock_gettime. */
  static int xp_clock_gettime(struct timespec* ts) {
      FILETIME ft; GetSystemTimeAsFileTime(&ft);
      unsigned long long v = ((unsigned long long)ft.dwHighDateTime << 32) | ft.dwLowDateTime;
      v -= 116444736000000000ULL; /* 1601 -> 1970 epoch, 100ns units */
      ts->tv_sec = (time_t)(v / 10000000ULL);
      ts->tv_nsec = (long)((v % 10000000ULL) * 100);
      return 0;
  }
  #define clock_gettime(clk, ts) xp_clock_gettime(ts)
#else
  #include <unistd.h>
  #if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
    #include <sys/types.h>
    #include <sys/sysctl.h>   /* sysctlbyname (hw.*, kern.boottime) */
    #include <sys/time.h>     /* struct timeval (kern.boottime) */
  #endif
  /* nanosleep, not usleep: usleep was removed in POSIX.1-2008
   * and FreeBSD/CheriBSD hide it under _POSIX_C_SOURCE. */
  static void xprt_sleep_ms_impl(int64_t ms) {
      if (ms <= 0) return;
      struct timespec ts, rem;
      ts.tv_sec = (time_t)(ms / 1000);
      ts.tv_nsec = (long)((ms % 1000) * 1000000);
      /* Resume on the unslept remainder after EINTR: a signal
       * handler running mid-sleep must not shorten the sleep. */
      while (nanosleep(&ts, &rem) != 0) {
          if (errno != EINTR) break;
          ts = rem;
      }
  }
  #define xprt_sleep_ms(ms) xprt_sleep_ms_impl(ms)
#endif


// ─────────────────────────────────────────────────────────────
// Threading primitives (task module) + thread-safety basics
//
// Real OS threads: pthread on POSIX, Win32 (CreateThread +
// SRWLOCK + CONDITION_VARIABLE, kernel32 only -- no winpthread
// link dependency) on Windows. This block is the only place
// that knows which; everything below uses xp_mutex_t/xp_cond_t.
//
// Thread-safety contract for the rest of xprt:
//   * XpStr / closure-env refcounts are ATOMIC (below), so a
//     value captured by a spawned closure can be retained and
//     released from several tasks without corrupting the count.
//     The string/env CONTENTS are immutable after creation
//     except a captured `shadow` slot, whose mutation is the
//     program's own data race to avoid (use task atomic /
//     channel / mutex) -- exactly like a mutable global.
//   * The fs/net/crypt scratch slots (result, errmsg, last
//     kind, peer, result2) are THREAD-LOCAL: each task has its
//     own, so io/os/net/crypt calls from concurrent tasks do
//     not overwrite each other's results.
//   * OpenSSL loading (TLS + crypt) is mutex-guarded once-only;
//     TLS handle allocation is mutex-guarded. One socket/TLS
//     handle used from two tasks at once is the program's race
//     (the OS calls themselves are thread-safe; interleaving is
//     unspecified).
//   * EventBus handlers and Flux objects are NOT synchronized:
//     register/subscribe before spawning, or guard with a task
//     mutex. Program arguments are read-only after init.
//   * panic (xprt_panic) exits the whole process (101) from
//     whichever task panics; there is no per-task unwinding.
// ─────────────────────────────────────────────────────────────
#ifndef _WIN32
  #include <pthread.h>
  #include <sched.h>
#endif
#ifdef _MSC_VER
  #define XP_TLS __declspec(thread)
#else
  #define XP_TLS _Thread_local
#endif

/* Atomic int64 helpers (refcounts, task atomics). */
static int64_t xp_atomic_add(int64_t* p, int64_t d) {
#ifdef _MSC_VER
    return (int64_t)InterlockedAdd64((volatile LONG64*)p, (LONG64)d);
#else
    return __atomic_add_fetch(p, d, __ATOMIC_ACQ_REL);
#endif
}
static int64_t xp_atomic_load(int64_t* p) {
#ifdef _MSC_VER
    return (int64_t)InterlockedCompareExchange64((volatile LONG64*)p, 0, 0);
#else
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
#endif
}
static int64_t xp_atomic_swap(int64_t* p, int64_t v) {
#ifdef _MSC_VER
    return (int64_t)InterlockedExchange64((volatile LONG64*)p, (LONG64)v);
#else
    return __atomic_exchange_n(p, v, __ATOMIC_ACQ_REL);
#endif
}
static int xp_atomic_cas(int64_t* p, int64_t expected, int64_t desired) {
#ifdef _MSC_VER
    return InterlockedCompareExchange64((volatile LONG64*)p,
                                        (LONG64)desired, (LONG64)expected) == (LONG64)expected;
#else
    return __atomic_compare_exchange_n(p, &expected, desired, 0,
                                       __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
#endif
}

#ifdef _WIN32
typedef SRWLOCK xp_mutex_t;
#define XP_MUTEX_INIT SRWLOCK_INIT
static void xp_mutex_init(xp_mutex_t* m) { InitializeSRWLock(m); }
static void xp_mutex_lock(xp_mutex_t* m) { AcquireSRWLockExclusive(m); }
static void xp_mutex_unlock(xp_mutex_t* m) { ReleaseSRWLockExclusive(m); }
typedef CONDITION_VARIABLE xp_cond_t;
static void xp_cond_init(xp_cond_t* c) { InitializeConditionVariable(c); }
static void xp_cond_wait(xp_cond_t* c, xp_mutex_t* m) {
    SleepConditionVariableSRW(c, m, INFINITE, 0);
}
static void xp_cond_signal(xp_cond_t* c) { WakeConditionVariable(c); }
static void xp_cond_broadcast(xp_cond_t* c) { WakeAllConditionVariable(c); }
#else
typedef pthread_mutex_t xp_mutex_t;
#define XP_MUTEX_INIT PTHREAD_MUTEX_INITIALIZER
static void xp_mutex_init(xp_mutex_t* m) { pthread_mutex_init(m, NULL); }
static void xp_mutex_lock(xp_mutex_t* m) { pthread_mutex_lock(m); }
static void xp_mutex_unlock(xp_mutex_t* m) { pthread_mutex_unlock(m); }
typedef pthread_cond_t xp_cond_t;
static void xp_cond_init(xp_cond_t* c) { pthread_cond_init(c, NULL); }
static void xp_cond_wait(xp_cond_t* c, xp_mutex_t* m) { pthread_cond_wait(c, m); }
static void xp_cond_signal(xp_cond_t* c) { pthread_cond_signal(c); }
static void xp_cond_broadcast(xp_cond_t* c) { pthread_cond_broadcast(c); }
#endif

/* Guards one-time OpenSSL loading (TLS + crypt) and TLS handle
   allocation, so first use from several tasks at once is safe. */
static xp_mutex_t xp_load_mutex = XP_MUTEX_INIT;

// ─────────────────────────────────────────────────────────────
// Capsule arena (Lysogen Memory Model, Phase 2)
//
// A capsule is a lexical region whose aggregate allocations
// (str / Vec / Map / Set / forge / enum / flux blocks created
// through the xp_alloc wrappers below) are bump-allocated from
// arena chunks and released in bulk when the capsule exits —
// no per-object free, no GC, deterministic cleanup at the
// block boundary. The checker (XP3009) proves no aggregate
// allocated inside a capsule escapes it, so bulk release can
// never dangle a live value; scalar results and output cross
// the boundary freely.
//
// Capsules nest (innermost wins) and are thread-local: an Echo
// task starts with an empty stack. While no capsule is active
// xp_alloc is plain malloc, so ordinary code is unchanged.
// xp_free/xp_realloc recognise arena pointers by chunk range
// (a global registry, so a free on any thread is safe) and
// become no-op / copy-to-new-block respectively; growth of an
// arena block therefore never reallocs arena memory, and the
// abandoned space is reclaimed at capsule exit.
// ─────────────────────────────────────────────────────────────
typedef struct XpChunk {
    struct XpChunk* next;   /* next chunk of the same capsule */
    struct XpChunk* reg_next; /* global registry list */
    char*  base;            /* usable start (after this header) */
    size_t cap;             /* usable bytes */
    size_t used;            /* bump offset */
} XpChunk;
typedef struct XpCapsule {
    struct XpCapsule* parent;
    XpChunk* chunks;        /* newest first */
    size_t   next_chunk;    /* size of the next chunk to add */
    int64_t  bytes;         /* total bump-allocated bytes */
} XpCapsule;

static XP_TLS XpCapsule* xp_capsule_top = NULL;
static xp_mutex_t xp_capsule_reg_mutex = XP_MUTEX_INIT;
static XpChunk*   xp_capsule_registry = NULL; /* all live chunks */
static int64_t    xp_capsule_live = 0;        /* atomic: chunk count */
/* PGO counters (defined with the PGO section below). */
static int64_t xp_pgo_enabled;
static int64_t xp_pgo_capsule_enter;
static int64_t xp_pgo_capsule_live_bytes;
static void xp_pgo_capsule_alloc_bytes(int64_t n);

static void xp_capsule_oom(void) {
    fprintf(stderr, "panic: capsule arena out of memory\n");
    exit(101);
}

void xprt_capsule_enter(void) {
    XpCapsule* c = (XpCapsule*)malloc(sizeof(XpCapsule));
    if (!c) xp_capsule_oom();
    c->parent = xp_capsule_top;
    c->chunks = NULL;
    c->next_chunk = 64 * 1024;
    c->bytes = 0;
    xp_capsule_top = c;
    if (xp_atomic_load(&xp_pgo_enabled))
        xp_atomic_add(&xp_pgo_capsule_enter, 1);
}

void xprt_capsule_exit(void) {
    XpCapsule* c = xp_capsule_top;
    if (!c) return; /* unbalanced exit: nothing to release */
    xp_capsule_top = c->parent;
    /* Unregister every chunk before freeing any of them, so a
       concurrent xp_free range check never sees a chunk whose
       memory is already gone. */
    xp_mutex_lock(&xp_capsule_reg_mutex);
    for (XpChunk* ch = c->chunks; ch; ch = ch->next) {
        XpChunk** pp = &xp_capsule_registry;
        while (*pp && *pp != ch) pp = &(*pp)->reg_next;
        if (*pp) { *pp = ch->reg_next; xp_atomic_add(&xp_capsule_live, -1); }
    }
    xp_mutex_unlock(&xp_capsule_reg_mutex);
    if (xp_atomic_load(&xp_pgo_enabled))
        xp_atomic_add(&xp_pgo_capsule_live_bytes, -c->bytes);
    XpChunk* ch = c->chunks;
    while (ch) { XpChunk* n = ch->next; free(ch); ch = n; }
    free(c);
}

/* Bump-allocate `bytes` (16-byte aligned) from the innermost
   capsule, or malloc when no capsule is active. Never returns
   NULL: allocation failure is a panic, like other xprt OOM. */
void* xprt_capsule_alloc(int64_t bytes) {
    if (bytes < 0) xp_capsule_oom();
    size_t n = ((size_t)bytes + 15) & ~(size_t)15;
    if (n == 0) n = 16;
    XpCapsule* c = xp_capsule_top;
    if (!c) {
        void* p = malloc(n);
        if (!p) xp_capsule_oom();
        return p;
    }
    XpChunk* ch = c->chunks;
    if (!ch || ch->used + n > ch->cap) {
        size_t cap = c->next_chunk;
        if (cap < n) cap = n;
        if (cap > (size_t)-1 - sizeof(XpChunk) - 16) xp_capsule_oom();
        ch = (XpChunk*)malloc(sizeof(XpChunk) + 16 + cap);
        if (!ch) xp_capsule_oom();
        ch->base = (char*)(((uintptr_t)(ch + 1) + 15) & ~(uintptr_t)15);
        ch->cap = cap;
        ch->used = 0;
        ch->next = c->chunks;
        c->chunks = ch;
        if (c->next_chunk < 1024 * 1024) c->next_chunk *= 2;
        xp_mutex_lock(&xp_capsule_reg_mutex);
        ch->reg_next = xp_capsule_registry;
        xp_capsule_registry = ch;
        xp_atomic_add(&xp_capsule_live, 1);
        xp_mutex_unlock(&xp_capsule_reg_mutex);
    }
    void* p = ch->base + ch->used;
    ch->used += n;
    c->bytes += (int64_t)n;
    if (xp_atomic_load(&xp_pgo_enabled))
        xp_pgo_capsule_alloc_bytes((int64_t)n);
    return p;
}

/* Bytes bump-allocated by the innermost capsule (0 outside). */
int64_t xprt_capsule_bytes(void) {
    return xp_capsule_top ? xp_capsule_top->bytes : 0;
}
/* Nesting depth of capsules on this thread (0 outside). */
int64_t xprt_capsule_depth(void) {
    int64_t d = 0;
    for (XpCapsule* c = xp_capsule_top; c; c = c->parent) d++;
    return d;
}

/* ── Profile-guided optimization counters (Lysogen Phase 7) ──
   Training builds (--pgo-generate) call xprt_pgo_init once from
   main, register each site id -> key once, and count hits with
   xprt_pgo_hit_id (one atomic increment per hit; the earlier
   per-hit mutex + strcmp on the site string cost ~11x training
   overhead on probe_dispatch). An atexit writer dumps the
   counts as plain text for --pgo-use (profile format v2; the
   hit lines are unchanged, so v1 profiles still load).
   Allocation/cache counters (Vec creations, capsule entries,
   peak live capsule bytes) ride along so the profile doubles
   as the allocation report. Until init runs every hook is one
   predictable branch on xp_pgo_enabled, so ordinary binaries
   pay nothing measurable. A panic (exit 101 via xprt_panic,
   which calls exit) still runs atexit, so a training run that
   panics late still writes the counts gathered so far. */
typedef struct XpPgoSite {
    struct XpPgoSite* next;
    char* key;
    int64_t count;
} XpPgoSite;
static char* xp_pgo_path = NULL;
static XpPgoSite* xp_pgo_sites = NULL;
/* Cheap counters (profile format v2): the compiler assigns each
   instrumented site a small integer id; main registers id -> key
   once, and a hit is one atomic increment of counts[id] — no
   mutex, no strcmp on the site string per execution. The old
   string-keyed list remains for xprt_pgo_hit compatibility. */
static char** xp_pgo_keys = NULL;
static int64_t* xp_pgo_counts = NULL;
static int64_t xp_pgo_nsites = 0;
static int64_t xp_pgo_cap = 0;
static xp_mutex_t xp_pgo_mutex = XP_MUTEX_INIT;
static int64_t xp_pgo_vec_new = 0;
static int64_t xp_pgo_vec_reserve = 0;
static int64_t xp_pgo_capsule_peak_bytes = 0;

static void xp_pgo_write(void) {
    if (!xp_pgo_path) return;
    FILE* f = fopen(xp_pgo_path, "w");
    if (!f) return;
    fprintf(f, "# xphage profile v2 (Lysogen Phase 7 PGO)\n");
    xp_mutex_lock(&xp_pgo_mutex);
    for (XpPgoSite* s = xp_pgo_sites; s; s = s->next)
        fprintf(f, "hit %s %lld\n", s->key, (long long)s->count);
    for (int64_t i = 0; i < xp_pgo_nsites; i++) {
        int64_t c = xp_atomic_load(&xp_pgo_counts[i]);
        if (c > 0 && xp_pgo_keys[i])
            fprintf(f, "hit %s %lld\n", xp_pgo_keys[i],
                    (long long)c);
    }
    xp_mutex_unlock(&xp_pgo_mutex);
    fprintf(f, "alloc|vec_new %lld\n",
            (long long)xp_atomic_load(&xp_pgo_vec_new));
    fprintf(f, "alloc|vec_reserve %lld\n",
            (long long)xp_atomic_load(&xp_pgo_vec_reserve));
    fprintf(f, "alloc|capsule_enter %lld\n",
            (long long)xp_atomic_load(&xp_pgo_capsule_enter));
    fprintf(f, "alloc|capsule_peak_bytes %lld\n",
            (long long)xp_atomic_load(&xp_pgo_capsule_peak_bytes));
    fclose(f);
}
void xprt_pgo_init(const char* path) {
    if (!path || xp_atomic_load(&xp_pgo_enabled)) return;
    xp_pgo_path = strdup(path);
    if (!xp_pgo_path) return;
#if defined(__ELF__) && !defined(__wasm__)
    /* glibc/BSD libc exports __cxa_atexit dynamically; plain
       atexit lives in libc_nonshared.a, which the Lysogen
       linker does not pull, so an atexit reference there is an
       undefined symbol at load time. */
    extern int __cxa_atexit(void (*)(void*), void*, void*);
    /* NULL handle: run at process exit, never at dlclose --
       exactly the profile writer's lifetime. (__dso_handle
       comes from crtbegin, which Lysogen-linked binaries do
       not carry.) */
    __cxa_atexit((void (*)(void*))xp_pgo_write, NULL, NULL);
#else
    atexit(xp_pgo_write);
#endif
    xp_atomic_swap(&xp_pgo_enabled, 1);
}
void xprt_pgo_register(int64_t id, const char* key) {
    if (id < 0 || !key) return;
    xp_mutex_lock(&xp_pgo_mutex);
    if (id >= xp_pgo_cap) {
        int64_t cap = xp_pgo_cap ? xp_pgo_cap : 64;
        while (cap <= id) cap *= 2;
        char** keys = (char**)realloc(xp_pgo_keys,
                                      (size_t)cap * sizeof(char*));
        int64_t* counts = (int64_t*)realloc(xp_pgo_counts,
                                            (size_t)cap * sizeof(int64_t));
        if (!keys || !counts) { xp_mutex_unlock(&xp_pgo_mutex); return; }
        for (int64_t i = xp_pgo_cap; i < cap; i++) {
            keys[i] = NULL; counts[i] = 0;
        }
        xp_pgo_keys = keys;
        xp_pgo_counts = counts;
        xp_pgo_cap = cap;
    }
    free(xp_pgo_keys[id]);
    xp_pgo_keys[id] = strdup(key);
    if (id >= xp_pgo_nsites) xp_pgo_nsites = id + 1;
    xp_mutex_unlock(&xp_pgo_mutex);
}
void xprt_pgo_hit_id(int64_t id) {
    if (!xp_atomic_load(&xp_pgo_enabled)) return;
    if (id < 0 || id >= xp_pgo_nsites) return;
    /* Plain increment, deliberately not atomic: profile counts
       are statistical, and a locked RMW per hit dominated the
       training overhead this design exists to remove (the same
       tradeoff LLVM's inline PGO counters make). Concurrent
       hits from task threads may lose an increment; the guided
       decisions only need relative frequencies. */
    xp_pgo_counts[id]++;
}
void xprt_pgo_hit(const char* key) {
    if (!key || !xp_atomic_load(&xp_pgo_enabled)) return;
    xp_mutex_lock(&xp_pgo_mutex);
    for (XpPgoSite* s = xp_pgo_sites; s; s = s->next) {
        if (strcmp(s->key, key) == 0) { s->count++; xp_mutex_unlock(&xp_pgo_mutex); return; }
    }
    XpPgoSite* s = (XpPgoSite*)malloc(sizeof(XpPgoSite));
    if (s) {
        s->key = strdup(key);
        s->count = 1;
        s->next = xp_pgo_sites;
        xp_pgo_sites = s;
    }
    xp_mutex_unlock(&xp_pgo_mutex);
}
static void xp_pgo_capsule_alloc_bytes(int64_t n) {
    int64_t live = xp_atomic_add(&xp_pgo_capsule_live_bytes, n);
    int64_t peak = xp_atomic_load(&xp_pgo_capsule_peak_bytes);
    while (live > peak &&
           !xp_atomic_cas(&xp_pgo_capsule_peak_bytes, peak, live))
        peak = xp_atomic_load(&xp_pgo_capsule_peak_bytes);
}

static int xp_is_arena_ptr(const void* p) {
    if (!p || xp_atomic_load(&xp_capsule_live) == 0) return 0;
    uintptr_t v = (uintptr_t)p;
    xp_mutex_lock(&xp_capsule_reg_mutex);
    int found = 0;
    for (XpChunk* ch = xp_capsule_registry; ch; ch = ch->reg_next) {
        uintptr_t lo = (uintptr_t)ch->base;
        if (v >= lo && v < lo + ch->cap) { found = 1; break; }
    }
    xp_mutex_unlock(&xp_capsule_reg_mutex);
    return found;
}

/* Core aggregate allocation wrappers. Inside a capsule these
   bump-allocate; outside they are malloc/calloc exactly as
   before. xp_free of an arena pointer is a no-op (bulk exit
   reclaims it); xp_realloc of one copies into a fresh block
   (arena while a capsule is active, heap otherwise). */
/* Allocation region follows the owner, not the dynamic
   capsule: growing or cloning a heap (outside-capsule)
   object inside a capsule must allocate on the heap, or
   the new block dangles when the arena is bulk-released
   (outer Vec push / str append / aggregate store inside
   a capsule). xp_alloc_heap_push forces heap allocation
   for a copy whose target lives outside the capsule
   (element/field/store copies the codegen emits). */
static XP_TLS int xp_alloc_heap_depth = 0;
void xprt_alloc_heap_push(void) { xp_alloc_heap_depth++; }
void xprt_alloc_heap_pop(void) {
    if (xp_alloc_heap_depth > 0) xp_alloc_heap_depth--;
}
static void* xp_heap_alloc(size_t n) {
    void* p = malloc(n ? n : 1);
    if (!p) xp_capsule_oom();
    return p;
}
static void* xp_alloc(size_t n) {
    if (xp_alloc_heap_depth > 0) return xp_heap_alloc(n);
    return xprt_capsule_alloc((int64_t)n);
}
static int xp_owner_is_heap(const void* owner) {
    return owner && !xp_is_arena_ptr((void*)owner);
}
static void* xp_alloc_for(const void* owner, size_t n) {
    if (xp_owner_is_heap(owner)) return xp_heap_alloc(n);
    return xp_alloc(n);
}
static void* xp_calloc_for(const void* owner, size_t n) {
    void* p = xp_alloc_for(owner, n);
    memset(p, 0, n);
    return p;
}
static void* xp_calloc(size_t n) {
    void* p = xp_alloc(n);
    memset(p, 0, n);
    return p;
}
static void xp_free(void* p) {
    if (p && !xp_is_arena_ptr(p)) free(p);
}
static void* xp_realloc(void* p, size_t old_n, size_t new_n) {
    if (!p) return xp_alloc(new_n);
    if (!xp_is_arena_ptr(p)) {
        void* q = realloc(p, new_n);
        if (!q) xp_capsule_oom();
        return q;
    }
    void* q = xp_alloc(new_n);
    memcpy(q, p, old_n < new_n ? old_n : new_n);
    return q;
}
static void* xp_realloc_for(const void* owner, void* p,
                            size_t old_n, size_t new_n) {
    if (xp_owner_is_heap(owner) && xp_is_arena_ptr(p)) {
        void* q = xp_heap_alloc(new_n);
        memcpy(q, p, old_n < new_n ? old_n : new_n);
        return q;
    }
    if (xp_owner_is_heap(owner) && !p)
        return xp_heap_alloc(new_n);
    return xp_realloc(p, old_n, new_n);
}


// ─────────────────────────────────────────────────────────────
// XpStr
// ─────────────────────────────────────────────────────────────
#define XP_STR_INITIAL_CAP 16

static XpStr* xpstr_alloc(int64_t cap) {
    /* Header and buffer in one allocation: str copies are
       independent buffers now, so clone-heavy paths (HTTP
       header maps) pay one malloc per string, not two. The
       buffer always sits right after the header; append growth
       reallocs the whole block and returns the new pointer. */
    XpStr* s = (XpStr*)xp_alloc(sizeof(XpStr) + (size_t)(cap + 1));
    s->data = (char*)(s + 1);
    s->data[0] = '\0';
    s->len = 0;
    s->cap = cap;
    s->refcount = 0;
    return s;
}

XpStr* xprt_str_new(const char* lit) {
    if (!lit) lit = "";
    int64_t n = (int64_t)strlen(lit);
    XpStr* s = xpstr_alloc(n < XP_STR_INITIAL_CAP ? XP_STR_INITIAL_CAP : n);
    memcpy(s->data, lit, (size_t)n + 1);
    s->len = n;
    return s;
}

/* ── char and the str primitives ────────────────────────────── */
static int xp_utf8_encode(uint32_t cp, char* out) {
    if (cp < 0x80)         { out[0] = (char)cp; return 1; }
    if (cp < 0x800)        { out[0] = (char)(0xC0 | (cp >> 6));  out[1] = (char)(0x80 | (cp & 0x3F)); return 2; }
    if (cp < 0x10000)      { out[0] = (char)(0xE0 | (cp >> 12)); out[1] = (char)(0x80 | ((cp >> 6) & 0x3F));
                             out[2] = (char)(0x80 | (cp & 0x3F)); return 3; }
    out[0] = (char)(0xF0 | (cp >> 18)); out[1] = (char)(0x80 | ((cp >> 12) & 0x3F));
    out[2] = (char)(0x80 | ((cp >> 6) & 0x3F)); out[3] = (char)(0x80 | (cp & 0x3F)); return 4;
}
void xprt_beam_char(int32_t c) {
    char buf[5]; int n = xp_utf8_encode((uint32_t)c, buf); buf[n] = 0;
    fputs(buf, stdout); fputc('\n', stdout);
}
XpStr* xprt_str_from_char(int32_t c) {
    char buf[5]; int n = xp_utf8_encode((uint32_t)c, buf);
    // Built with an explicit length, not through xprt_str_new (which uses strlen):
    // U+0000 is a valid char, and going through a C string truncated it to "".
    XpStr* s = xpstr_alloc(XP_STR_INITIAL_CAP);
    memcpy(s->data, buf, (size_t)n);
    s->data[n] = '\0';
    s->len = n;
    return s;
}
static void xp_str_oob(const char* what, int64_t i, int64_t n) {
    fprintf(stderr, "panic: str.%s: index %lld out of range (len %lld)\n", what, (long long)i, (long long)n);
    exit(101);
}
static int xp_utf8_len(unsigned char b) { return b < 0x80 ? 1 : (b >> 5) == 6 ? 2 : (b >> 4) == 14 ? 3 : (b >> 3) == 30 ? 4 : 1; }
int8_t xprt_str_byte_at(XpStr* s, int64_t i) {
    int64_t n = s ? s->len : 0;
    if (i < 0 || i >= n) xp_str_oob("byte_at", i, n);
    return (int8_t)s->data[i];
}
int64_t xprt_str_char_len_at(XpStr* s, int64_t i) {
    int64_t n = s ? s->len : 0;
    if (i < 0 || i >= n) xp_str_oob("char_len_at", i, n);
    int k = xp_utf8_len((unsigned char)s->data[i]);
    return i + k <= n ? k : 1;
}
int32_t xprt_str_char_at(XpStr* s, int64_t i) {
    int64_t n = s ? s->len : 0;
    if (i < 0 || i >= n) xp_str_oob("char_at", i, n);
    unsigned char b0 = (unsigned char)s->data[i];
    int k = xp_utf8_len(b0);
    if (k == 1) return b0 < 0x80 ? (int32_t)b0 : 0xFFFD;
    if (i + k > n) return 0xFFFD;
    uint32_t cp = k == 2 ? (b0 & 0x1F) : k == 3 ? (b0 & 0x0F) : (b0 & 0x07);
    for (int j = 1; j < k; j++) {
        unsigned char c = (unsigned char)s->data[i + j];
        if ((c & 0xC0) != 0x80) return 0xFFFD;
        cp = (cp << 6) | (c & 0x3F);
    }
    static const uint32_t kMin[5] = {0, 0, 0x80, 0x800, 0x10000};
    if (cp < kMin[k] || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return 0xFFFD;
    return (int32_t)cp;
}
/* Length-explicit copy: str values may contain embedded NUL
 * bytes (binary payloads), so never route them through a
 * C-string constructor. */
static XpStr* xpstr_from_buf(const char* buf, int64_t n) {
    XpStr* s = xpstr_alloc(n < XP_STR_INITIAL_CAP ? XP_STR_INITIAL_CAP : n);
    if (n > 0) memcpy(s->data, buf, (size_t)n);
    s->data[n] = '\0';
    s->len = n;
    return s;
}
XpStr* xprt_str_slice(XpStr* s, int64_t a, int64_t b) {
    int64_t n = s ? s->len : 0;
    if (a < 0 || b < a || b > n) xp_str_oob("slice", (a < 0 || b < a) ? a : b, n);
    return xpstr_from_buf(s ? s->data + a : "", b - a);
}

XpStr* xprt_str_from_uint(uint64_t v) {
    char buf[32];
    snprintf(buf, sizeof buf, "%llu", (unsigned long long)v);
    return xprt_str_new(buf);
}
XpStr* xprt_str_from_int(int64_t v) {
    char buf[32];
    snprintf(buf, sizeof(buf), "%lld", (long long)v);
    return xprt_str_new(buf);
}

XpStr* xprt_str_from_float(double v) {
    char buf[64];
    snprintf(buf, sizeof(buf), "%g", v);
    return xprt_str_new(buf);
}

XpStr* xprt_str_from_bool(int v) {
    return xprt_str_new(v ? "true" : "false");
}

XpStr* xprt_str_concat(XpStr* a, XpStr* b) {
    if (!a) return b ? xpstr_from_buf(b->data, b->len) : xprt_str_new("");
    if (!b) return xpstr_from_buf(a->data, a->len);
    int64_t n = a->len + b->len;
    XpStr* s = xpstr_alloc(n);
    memcpy(s->data, a->data, (size_t)a->len);
    memcpy(s->data + a->len, b->data, (size_t)b->len + 1);
    s->len = n;
    return s;
}

XpStr* xprt_str_concat_cstr(XpStr* a, const char* b) {
    XpStr* tmp = xprt_str_new(b);
    XpStr* res = xprt_str_concat(a, tmp);
    xprt_str_free(tmp);
    return res;
}

XpStr* xprt_str_clone(XpStr* s) {
    if (!s) return NULL;
    if (xp_owner_is_heap(s)) {
        xprt_alloc_heap_push();
        XpStr* c = xpstr_from_buf(s->data, s->len);
        xprt_alloc_heap_pop();
        return c;
    }
    return xpstr_from_buf(s->data, s->len);
}

/* Append a raw byte range (a string literal in generated code):
   same amortized growth, no temporary XpStr allocation. */
XpStr* xprt_str_append_cstr(XpStr* a, const char* b, int64_t blen) {
    if (blen < 0) blen = 0;
    if (!a) {
        /* Default (null) str: materialise with growth headroom so
           a following append loop stays amortized. */
        int64_t cap = blen < XP_STR_INITIAL_CAP ? XP_STR_INITIAL_CAP
                                                : blen + blen / 2;
        XpStr* s = xpstr_alloc(cap);
        if (blen > 0) memcpy(s->data, b, (size_t)blen);
        s->data[blen] = '\0';
        s->len = blen;
        return s;
    }
    int64_t need = a->len + blen;
    if (need > a->cap) {
        /* b may point into a's own buffer (s = s + s through
           append_assign): remember its offset so the source
           survives a moving realloc. */
        uintptr_t bp = (uintptr_t)b, dp = (uintptr_t)a->data;
        int64_t boff = (bp >= dp && bp <= dp + (uintptr_t)a->len)
                           ? (int64_t)(bp - dp) : -1;
        int64_t cap = a->cap > 0 ? a->cap : XP_STR_INITIAL_CAP;
        while (cap < need) cap *= 2;
        a = (XpStr*)xp_realloc_for(a, a, sizeof(XpStr) + (size_t)(a->cap + 1),
                                sizeof(XpStr) + (size_t)(cap + 1));
        a->data = (char*)(a + 1);
        a->cap = cap;
        if (boff >= 0) b = a->data + boff;
    }
    /* The destination starts at a->len, at or after the end of
       a self-append source range, so memmove cannot clobber
       unread source bytes. */
    if (blen > 0) memmove(a->data + a->len, b, (size_t)blen);
    a->len = need;
    a->data[need] = '\0';
    return a;
}

XpStr* xprt_str_append_assign(XpStr* a, XpStr* b) {
    return xprt_str_append_cstr(a, b ? b->data : NULL, b ? b->len : 0);
}

XpStr* xprt_str_format(const char* fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    XpStr* s = xpstr_alloc(n);
    va_start(ap, fmt);
    vsnprintf(s->data, (size_t)n + 1, fmt, ap);
    va_end(ap);
    s->len = n;
    return s;
}

int64_t xprt_str_len(XpStr* s)  { return s ? s->len : 0; }
int xprt_str_eq(XpStr* a, XpStr* b) {
    /* A null XpStr is the empty string (xprt_str_cmp/xprt_str_len
     * already treat it so); equality must agree, or a default ""
     * field compares unequal to an explicit "" on LLVM only. */
    if (!a || !b) return xprt_str_len(a) == xprt_str_len(b);
    return a->len == b->len && memcmp(a->data, b->data, (size_t)a->len) == 0;
}
int xprt_str_cmp(XpStr* a, XpStr* b) {
    int64_t la = a ? a->len : 0, lb = b ? b->len : 0;
    int64_t n  = la < lb ? la : lb;
    int c = n ? memcmp(a->data, b->data, (size_t)n) : 0;
    if (c) return c < 0 ? -1 : 1;
    return la < lb ? -1 : (la > lb ? 1 : 0);
}
int xprt_str_eq_cstr(XpStr* s, const char* c) {
    if (!c) c = "";
    int64_t n = (int64_t)strlen(c);
    if (!s) return n == 0;
    return s->len == n && memcmp(s->data, c, (size_t)n) == 0;
}
const char* xprt_str_cstr(XpStr* s) { return s ? s->data : ""; }

XpStr* xprt_str_trim(XpStr* s) {
    if (!s) return xprt_str_new("");
    const char* p = s->data;
    const char* end = s->data + s->len;
    while (p < end && isspace((unsigned char)*p)) p++;
    const char* e = s->data + s->len - 1;
    while (e > p && isspace((unsigned char)*e)) e--;
    int64_t n = (e >= p) ? (e - p + 1) : 0;
    XpStr* r = xpstr_alloc(n);
    memcpy(r->data, p, (size_t)n);
    r->data[n] = '\0';
    r->len = n;
    return r;
}

XpStr* xprt_str_upper(XpStr* s) {
    if (!s) return xprt_str_new("");
    XpStr* r = xpstr_from_buf(s->data, s->len);
    for (int64_t i = 0; i < r->len; i++)
        r->data[i] = (char)toupper((unsigned char)r->data[i]);
    return r;
}

XpStr* xprt_str_lower(XpStr* s) {
    if (!s) return xprt_str_new("");
    XpStr* r = xpstr_from_buf(s->data, s->len);
    for (int64_t i = 0; i < r->len; i++)
        r->data[i] = (char)tolower((unsigned char)r->data[i]);
    return r;
}

/* Length-aware substring search (embedded NULs included). */
static const char* xp_mem_find(const char* hay, int64_t hay_len,
                               const char* needle, int64_t needle_len) {
    if (needle_len <= 0 || needle_len > hay_len) return NULL;
    for (int64_t i = 0; i + needle_len <= hay_len; i++)
        if (memcmp(hay + i, needle, (size_t)needle_len) == 0) return hay + i;
    return NULL;
}
XpStr* xprt_str_replace(XpStr* s, XpStr* from, XpStr* to) {
    if (!s || !from || from->len == 0) return s ? xpstr_from_buf(s->data, s->len) : xprt_str_new("");
    if (!to) to = &(XpStr){ (char*)"", 0, 0, 0 };
    // Count occurrences
    int64_t count = 0;
    const char* p = s->data;
    int64_t remaining = s->len;
    const char* hit;
    while ((hit = xp_mem_find(p, remaining, from->data, from->len)) != NULL) {
        count++;
        remaining -= (hit - p) + from->len;
        p = hit + from->len;
    }
    int64_t new_len = s->len + count * (to->len - from->len);
    XpStr* r = xpstr_alloc(new_len);
    const char* src = s->data;
    int64_t src_len = s->len;
    char* dst = r->data;
    while ((hit = xp_mem_find(src, src_len, from->data, from->len)) != NULL) {
        size_t prefix = (size_t)(hit - src);
        memcpy(dst, src, prefix); dst += prefix;
        memcpy(dst, to->data, (size_t)to->len); dst += to->len;
        src_len -= (int64_t)prefix + from->len;
        src = hit + from->len;
    }
    memcpy(dst, src, (size_t)src_len);
    dst[src_len] = '\0';
    r->len = new_len;
    return r;
}

void xprt_str_free(XpStr* s) {
    if (!s) return;
    if (s->data != (char*)(s + 1)) xp_free(s->data);
    xp_free(s);
}

void xprt_str_retain(XpStr* s) {
    if (s) xp_atomic_add(&s->refcount, 1);
}

void xprt_str_release(XpStr* s) {
    if (s && xp_atomic_add(&s->refcount, -1) <= 0) xprt_str_free(s);
}

/* Closure environment blocks with a header (see xprt.h):
   [int64 refcount][void (*dtor)(void*)][captures...]. */
typedef struct { int64_t refcount; void (*dtor)(void*); } XpEnvHeader;
void* xprt_env_alloc_dtor(int64_t bytes, void (*dtor)(void* env)) {
    /* A destructor-bearing env stays on the heap even inside a
       capsule: bulk exit must not skip the destructor (the
       transpiler stores a std::function in such an env). */
    XpEnvHeader* base = dtor
        ? (XpEnvHeader*)calloc(1, sizeof(XpEnvHeader) + (size_t)bytes)
        : (XpEnvHeader*)xp_calloc(sizeof(XpEnvHeader) + (size_t)bytes);
    base->refcount = 0;
    base->dtor = dtor;
    return base + 1;
}
void* xprt_env_alloc(int64_t bytes) { return xprt_env_alloc_dtor(bytes, NULL); }

void xprt_env_retain(void* env) {
    if (env) xp_atomic_add(&((XpEnvHeader*)env)[-1].refcount, 1);
}

void xprt_env_release(void* env) {
    if (!env) return;
    XpEnvHeader* h = &((XpEnvHeader*)env)[-1];
    if (xp_atomic_add(&h->refcount, -1) <= 0) {
        if (h->dtor) h->dtor(env);
        xp_free(h);
    }
}

void xprt_closure_retain(void* box) { xprt_env_retain(box); }
void xprt_closure_release(void* box) {
    if (!box) return;
    XpEnvHeader* h = &((XpEnvHeader*)box)[-1];
    if (xp_atomic_add(&h->refcount, -1) <= 0) {
        void* env = ((void**)box)[1];
        xprt_env_release(env);
        xp_free(h);
    }
}

// ─────────────────────────────────────────────────────────────
// Beam (output)
// ─────────────────────────────────────────────────────────────
void xprt_beam_str(XpStr* s) {
    if (s) puts(s->data); else puts("");
}
void xprt_beam_int(int64_t v)   { printf("%lld\n", (long long)v); }
void xprt_beam_uint(uint64_t v)  { printf("%llu\n", (unsigned long long)v); }
void xprt_beam_float(double v)  { printf("%g\n", v); }
void xprt_beam_bool(int v)      { puts(v ? "true" : "false"); }
void xprt_beam_newline(void)    { puts(""); }

// ─────────────────────────────────────────────────────────────
// Scan (input)
// ─────────────────────────────────────────────────────────────
XpStr* xprt_scan_str(void) {
    char buf[4096];
    if (!fgets(buf, sizeof(buf), stdin)) return xprt_str_new("");
    size_t n = strlen(buf);
    if (n > 0 && buf[n-1] == '\n') buf[--n] = '\0';
    return xprt_str_new(buf);
}

int64_t xprt_scan_int(void) {
    int64_t v = 0; scanf("%lld", (long long*)&v); return v;
}
double xprt_scan_float(void) {
    double v = 0.0; scanf("%lf", &v); return v;
}

// ─────────────────────────────────────────────────────────────
// EventBus: absorb/emit
// ─────────────────────────────────────────────────────────────
#define XP_MAX_HANDLERS 256

static struct {
    char     event[128];
    XpHandler handler;
} g_handlers[XP_MAX_HANDLERS];
static int g_handler_count = 0;

void xprt_absorb(const char* event, XpHandler h) {
    if (g_handler_count < XP_MAX_HANDLERS) {
        strncpy(g_handlers[g_handler_count].event, event, 127);
        g_handlers[g_handler_count].event[127] = '\0';
        g_handlers[g_handler_count].handler = h;
        g_handler_count++;
    }
}

void xprt_emit(const char* event, const char* data) {
    for (int i = 0; i < g_handler_count; i++) {
        if (strcmp(g_handlers[i].event, event) == 0) {
            g_handlers[i].handler(event, data ? data : "");
        }
    }
}

void xprt_emit_flush(void) { /* no-op in sync mode */ }

// ─────────────────────────────────────────────────────────────
// Flux (reactive state)
// ─────────────────────────────────────────────────────────────
typedef struct {
    int     tag;  // 0=int 1=float 2=str
    int64_t i;
    double  f;
    XpStr*  s;
    XpFluxCb subscribers[32];
    int      sub_count;
} XpFluxImpl;

static void xpflux_notify(XpFluxImpl* fl) {
    for (int i = 0; i < fl->sub_count; i++) fl->subscribers[i](fl);
}

XpFlux xprt_flux_new_int(int64_t v) {
    XpFluxImpl* f = (XpFluxImpl*)xp_calloc(sizeof(XpFluxImpl));
    f->tag = 0; f->i = v; return f;
}
XpFlux xprt_flux_new_float(double v) {
    XpFluxImpl* f = (XpFluxImpl*)xp_calloc(sizeof(XpFluxImpl));
    f->tag = 1; f->f = v; return f;
}
XpFlux xprt_flux_new_str(XpStr* v) {
    XpFluxImpl* f = (XpFluxImpl*)xp_calloc(sizeof(XpFluxImpl));
    f->tag = 2; f->s = v ? xprt_str_new(v->data) : xprt_str_new(""); return f;
}
void xprt_flux_set_int(XpFlux f, int64_t v) {
    XpFluxImpl* fl = (XpFluxImpl*)f; fl->i = v; xpflux_notify(fl);
}
void xprt_flux_set_float(XpFlux f, double v) {
    XpFluxImpl* fl = (XpFluxImpl*)f; fl->f = v; xpflux_notify(fl);
}
void xprt_flux_set_str(XpFlux f, XpStr* v) {
    XpFluxImpl* fl = (XpFluxImpl*)f;
    xprt_str_free(fl->s);
    fl->s = v ? xprt_str_new(v->data) : xprt_str_new("");
    xpflux_notify(fl);
}
int64_t xprt_flux_get_int(XpFlux f)  { return ((XpFluxImpl*)f)->i; }
double  xprt_flux_get_float(XpFlux f){ return ((XpFluxImpl*)f)->f; }
XpStr*  xprt_flux_get_str(XpFlux f)  { return ((XpFluxImpl*)f)->s; }
void xprt_flux_subscribe(XpFlux f, XpFluxCb cb) {
    XpFluxImpl* fl = (XpFluxImpl*)f;
    if (fl->sub_count < 32) fl->subscribers[fl->sub_count++] = cb;
}
void xprt_flux_free(XpFlux f) {
    XpFluxImpl* fl = (XpFluxImpl*)f;
    if (fl->tag == 2) xprt_str_free(fl->s);
    xp_free(fl);
}

// ─────────────────────────────────────────────────────────────
// XpVec
// ─────────────────────────────────────────────────────────────
/* Inline element buffer: the words right after the header in
   the same allocation (see xprt.h, Phase 5 small-vector layout).
   `data` points here until growth moves it to its own block. */
static uint64_t* xp_vec_inline(XpVec* v) {
    return (uint64_t*)((char*)v + sizeof(XpVec));
}
XpVec* xprt_vec_new(void) {
    XpVec* v = (XpVec*)xp_alloc(sizeof(XpVec) +
                                 sizeof(uint64_t) * XP_VEC_INLINE);
    v->cap = XP_VEC_INLINE; v->len = 0; v->reserved = 0;
    v->data = xp_vec_inline(v);
    if (xp_atomic_load(&xp_pgo_enabled))
        xp_atomic_add(&xp_pgo_vec_new, 1);
    return v;
}
/* One-allocation capacity growth (Vec.reserve, Lysogen Phase
   7). Exact-fit to n: the caller (a programmer, or the PGO
   presize pass with a measured average length) named the size
   it expects, so no geometric overshoot is added here; pushes
   past n keep the usual doubling. Inside a capsule the new
   block bump-allocates from the arena and the old space is
   reclaimed at capsule exit, exactly like push growth. */
void xprt_vec_reserve(XpVec* v, int64_t n) {
    if (!v || n <= v->cap) return;
    if (xp_atomic_load(&xp_pgo_enabled))
        xp_atomic_add(&xp_pgo_vec_reserve, 1);
    if (v->data == xp_vec_inline(v)) {
        uint64_t* nd = (uint64_t*)xp_alloc_for(v,
            sizeof(uint64_t) * (size_t)n);
        memcpy(nd, v->data, sizeof(uint64_t) * (size_t)v->len);
        v->data = nd;
    } else {
        v->data = (uint64_t*)xp_realloc_for(v, v->data,
            sizeof(uint64_t) * (size_t)v->cap,
            sizeof(uint64_t) * (size_t)n);
    }
    v->cap = n;
}
void xprt_vec_push_word(XpVec* v, uint64_t item) {
    if (v->len == v->cap) {
        int64_t old_cap = v->cap;
        v->cap = old_cap > 0 ? old_cap * 2 : XP_VEC_INLINE;
        if (v->data == xp_vec_inline(v)) {
            /* Growing out of the inline buffer: the old words
               live inside the header allocation, so they are
               copied, never realloc'd in place. */
            uint64_t* nd = (uint64_t*)xp_alloc_for(v,
                sizeof(uint64_t) * (size_t)v->cap);
            memcpy(nd, v->data, sizeof(uint64_t) * (size_t)v->len);
            v->data = nd;
        } else {
            v->data = (uint64_t*)xp_realloc_for(v, v->data,
                sizeof(uint64_t) * (size_t)old_cap,
                sizeof(uint64_t) * (size_t)v->cap);
        }
    }
    v->data[v->len++] = item;
}
void xprt_vec_push(XpVec* v, void* item) {
    xprt_vec_push_word(v, (uint64_t)(uintptr_t)item);
}
void*   xprt_vec_get(XpVec* v, int64_t i) {
    // Bounds contract, identical on every backend: an out-of-range index
    // (negative included — i is a signed i64, never reinterpreted as a
    // huge unsigned index) is a panic with this exact message, never a
    // silent NULL/default. The C++ backends emit the same check with the
    // same message around their std::vector access.
    if (!v || i < 0 || i >= v->len)
        xprt_panic(xprt_str_new("Vec.get: index out of range"));
    return (void*)(uintptr_t)v->data[i];
}
uint64_t xprt_vec_get_word(XpVec* v, int64_t i) {
    if (!v || i < 0 || i >= v->len)
        xprt_panic(xprt_str_new("Vec.get: index out of range"));
    return v->data[i];
}
void*   xprt_vec_pop(XpVec* v) {
    if (!v || v->len == 0)
        xprt_panic(xprt_str_new("Vec.pop: empty Vec"));
    return (void*)(uintptr_t)v->data[--v->len];
}
uint64_t xprt_vec_pop_word(XpVec* v) {
    if (!v || v->len == 0)
        xprt_panic(xprt_str_new("Vec.pop: empty Vec"));
    return v->data[--v->len];
}
int64_t xprt_vec_len(XpVec* v) { return v ? v->len : 0; }  /* null Vec = empty */
void    xprt_vec_free(XpVec* v) {
    if (!v) return;
    /* Inline data shares the header allocation: free it only
       when growth moved it to its own block. */
    if (v->data != xp_vec_inline(v)) xp_free(v->data);
    xp_free(v);
}
XpVec* xprt_vec_clone(const XpVec* v) {
    // Shallow copy of the slots. Elements are 8-byte payload slots (ints,
    // bools, doubles bit-cast, or string/other pointers), so copying the
    // slot values gives the callee its own array; pointer elements still
    // alias the same pointee, which matches copying a container of
    // pointer-typed values. One allocation: header + cap words,
    // data inline (Phase 5); growth copies out as usual.
    int64_t cap = v->cap > XP_VEC_INLINE ? v->cap : XP_VEC_INLINE;
    XpVec* c = (XpVec*)xp_alloc_for(v, sizeof(XpVec) +
                                sizeof(uint64_t) * (size_t)cap);
    c->cap = cap;
    c->len = v->len;
    c->reserved = 0;
    c->data = xp_vec_inline(c);
    memcpy(c->data, v->data, sizeof(uint64_t) * (size_t)v->len);
    return c;
}
void xprt_vec_set_word(XpVec* v, int64_t i, uint64_t item) {
    if (!v || i < 0 || i >= v->len)
        xprt_panic(xprt_str_new("Vec.set: index out of range"));
    v->data[i] = item;
}
void xprt_vec_set(XpVec* v, int64_t i, void* item) {
    xprt_vec_set_word(v, i, (uint64_t)(uintptr_t)item);
}
void xprt_vec_clear(XpVec* v) { if (v) v->len = 0; }
void* xprt_vec_remove_at(XpVec* v, int64_t i) {
    if (!v || i < 0 || i >= v->len)
        xprt_panic(xprt_str_new("Vec.remove_at: index out of range"));
    uint64_t item = v->data[i];
    for (int64_t j = i + 1; j < v->len; j++) v->data[j - 1] = v->data[j];
    v->len--;
    return (void*)(uintptr_t)item;
}
uint64_t xprt_vec_remove_at_word(XpVec* v, int64_t i) {
    if (!v || i < 0 || i >= v->len)
        xprt_panic(xprt_str_new("Vec.remove_at: index out of range"));
    uint64_t item = v->data[i];
    for (int64_t j = i + 1; j < v->len; j++) v->data[j - 1] = v->data[j];
    v->len--;
    return item;
}

// ─────────────────────────────────────────────────────────────
// XpHMap / XpHSet — insertion-ordered hash tables for the
// language's builtin Map<K, V> / Set<T> types (LLVM and native
// backends; the C++ backends generate the same semantics as
// _xp_map / _xp_set). One shared implementation: entries live
// in a dense array in insertion order (the enumeration order),
// and a separate open-addressing index (linear probing,
// tombstones, doubling growth at 70% load) maps key hash to
// entry position for O(1) lookup. Overwriting keeps the
// original position; removing leaves a tombstone in the dense
// array (compacted when tombstones dominate), so a
// removed-then-reinserted key enumerates at the end. Keys and
// values are raw 8-byte slots (see xprt.h); in str mode the key
// slot is an XpStr* hashed/compared by content.
// ─────────────────────────────────────────────────────────────
typedef struct { uint64_t key; uint64_t val; uint8_t state; } XpHEnt;
enum { XP_H_EMPTY = 0, XP_H_FULL = 1, XP_H_TOMB = 2 };
typedef struct {
    XpHEnt*  e;        // dense entries in insertion order
    int64_t  ecap;     // capacity of e
    int64_t  elen;     // entries in e, tombstones included
    int64_t* idx;      // hash index: 0 empty, -1 tombstone, else pos+1
    int64_t  icap;     // capacity of idx (power of two)
    int64_t  len;      // live entries
    int64_t  iused;    // non-empty idx slots; drives growth
    int      str_key;
    uint64_t seed;     // per-process hash seed, cached at creation
    // Blob-key mode (composite keys: enum/forge values on the LLVM
    // backend): when > 0, the key slot is a POINTER to an array of
    // key_words uint64_t — the value's flattened word representation
    // (tag word first for enums, then payload words; forge fields
    // flattened in declaration order) — and hashing/equality operate
    // on those words, never on the pointer itself. The pointed-to
    // words are immutable once inserted (generated code only ever
    // reads them back out as fresh values), so rehashing on growth
    // is stable.
    int64_t key_words;
    /* Descriptor-aware blob mode: key_desc describes the layout
       of the pointed-to key block (grammar at xp_key_hash_words:
       F<..> inline fields, E<..> tag+inline payload, B<inner> a
       word pointing to a nested block, s a str word hashed by
       content). Takes precedence over key_words. Owned copy. */
    char*   key_desc;
} XpHTable;

static uint64_t xp_key_hash_words(const uint64_t* w, const char* d);
static int xp_key_eq_words(const uint64_t* a, const uint64_t* b, const char* d);
static char* xp_strdup0(const char* s) {
    if (!s) return NULL;
    size_t n = strlen(s) + 1;
    char* c = (char*)xp_alloc(n);
    memcpy(c, s, n);
    return c;
}

/* Per-process hash seed: string/blob hashes are seeded so a
   precomputed collision set for the bare FNV hash does not
   transfer between runs (hash-flooding resistance; this is not
   a SipHash-grade guarantee). Iteration order is insertion
   order regardless of the seed, so observable behaviour stays
   deterministic. */
static uint64_t xp_hash_seed(void) {
    static int64_t seed = 0;
    int64_t cur = xp_atomic_load(&seed);
    if (cur) return (uint64_t)cur;
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    uint64_t v = (uint64_t)ts.tv_sec * 1000000007ULL
               ^ (uint64_t)ts.tv_nsec
               ^ ((uint64_t)(unsigned)getpid() << 32)
               ^ (uint64_t)(uintptr_t)&seed;
    v ^= v >> 33; v *= 0xff51afd7ed558ccdULL;
    v ^= v >> 33; v *= 0xc4ceb9fe1a85ec53ULL;
    v ^= v >> 33;
    if (!v) v = 0x9E3779B97F4A7C15ULL;
    if (xp_atomic_cas(&seed, 0, (int64_t)v)) return v;
    return (uint64_t)xp_atomic_load(&seed);
}
static uint64_t xp_h_hash_raw(const XpHTable* t, uint64_t key) {
    if (t->key_desc) {
        if (!key) return 0x9E3779B97F4A7C15ULL;
        return xp_key_hash_words((const uint64_t*)(uintptr_t)key, t->key_desc);
    }
    if (t->key_words > 0) {
        const uint64_t* w = (const uint64_t*)(uintptr_t)key;
        uint64_t h = 14695981039346656037ULL;
        for (int64_t i = 0; i < t->key_words; i++) {
            h ^= w[i] + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2);
            h *= 1099511628211ULL;
        }
        return h;
    }
    if (t->str_key) {
        const XpStr* s = (const XpStr*)(uintptr_t)key;
        uint64_t h = 14695981039346656037ULL;
        if (s) {
            for (int64_t i = 0; i < s->len; i++) {
                h ^= (uint8_t)s->data[i];
                h *= 1099511628211ULL;
            }
        }
        return h;
    }
    // Raw integer key; xp_h_hash applies the single seeded
    // splitmix finalizer (mixing here too cost a second
    // splitmix per Map/Set operation, Stage 1c).
    return key + 0x9E3779B97F4A7C15ULL;
}
static int xp_h_eq(const XpHTable* t, uint64_t a, uint64_t b) {
    if (t->key_desc) {
        if (a == b) return 1;
        if (!a || !b) return 0;
        return xp_key_eq_words((const uint64_t*)(uintptr_t)a,
                               (const uint64_t*)(uintptr_t)b, t->key_desc);
    }
    if (t->key_words > 0) {
        if (a == b) return 1;
        if (!a || !b) return 0;
        // Word-for-word comparison of the flattened representation:
        // discriminant/payload words in layout order — never raw
        // struct memory (which would include padding bytes).
        return memcmp((const void*)(uintptr_t)a, (const void*)(uintptr_t)b,
                      (size_t)t->key_words * sizeof(uint64_t)) == 0;
    }
    if (!t->str_key) return a == b;
    const XpStr* x = (const XpStr*)(uintptr_t)a;
    const XpStr* y = (const XpStr*)(uintptr_t)b;
    if (x == y) return 1;
    if (!x || !y) {
        const XpStr* o = x ? x : y;
        return o->len == 0;
    }
    return x->len == y->len && memcmp(x->data, y->data, (size_t)x->len) == 0;
}
static uint64_t xp_h_hash(const XpHTable* t, uint64_t key) {
    uint64_t h = xp_h_hash_raw(t, key) ^ t->seed;
    h ^= h >> 29; h *= 0xbf58476d1ce4e5b9ULL; h ^= h >> 32;
    return h;
}
static void xp_h_init(XpHTable* t, int str_key, int64_t key_words) {
    t->ecap = 16;
    t->elen = 0;
    t->e = (XpHEnt*)xp_alloc_for(t, (size_t)t->ecap * sizeof(XpHEnt));
    t->icap = 16;
    t->idx = (int64_t*)xp_calloc_for(t, (size_t)t->icap * sizeof(int64_t));
    t->len = 0;
    t->iused = 0;
    t->str_key = str_key;
    t->seed = xp_hash_seed();
    t->key_words = key_words;
    t->key_desc = NULL;
}
/* Dense position of key, or -1. */
static int64_t xp_h_find(const XpHTable* t, uint64_t key) {
    uint64_t mask = (uint64_t)(t->icap - 1);
    uint64_t slot = xp_h_hash(t, key) & mask;
    while (t->idx[slot] != 0) {
        if (t->idx[slot] > 0) {
            int64_t pos = t->idx[slot] - 1;
            if (xp_h_eq(t, t->e[pos].key, key)) return pos;
        }
        slot = (slot + 1) & mask;
    }
    return -1;
}
static void xp_h_rehash(XpHTable* t, int64_t new_icap) {
    int64_t* old = t->idx;
    t->idx = (int64_t*)xp_calloc_for(t, (size_t)new_icap * sizeof(int64_t));
    t->icap = new_icap;
    t->iused = t->len;
    uint64_t mask = (uint64_t)(t->icap - 1);
    for (int64_t pos = 0; pos < t->elen; pos++) {
        if (t->e[pos].state != XP_H_FULL) continue;
        uint64_t slot = xp_h_hash(t, t->e[pos].key) & mask;
        while (t->idx[slot] != 0) slot = (slot + 1) & mask;
        t->idx[slot] = pos + 1;
    }
    xp_free(old);
}
/* Drop dense tombstones, preserving insertion order. */
static void xp_h_compact(XpHTable* t) {
    int64_t w = 0;
    for (int64_t r = 0; r < t->elen; r++)
        if (t->e[r].state == XP_H_FULL) t->e[w++] = t->e[r];
    t->elen = w;
    xp_h_rehash(t, t->icap);
}
// Insert or overwrite. Returns 1 when the key is new (appended at
// the end); an overwrite keeps its insertion position.
static int xp_h_put(XpHTable* t, uint64_t key, uint64_t val) {
    if ((t->iused + 1) * 2 > t->icap) xp_h_rehash(t, t->icap * 2);
    uint64_t mask = (uint64_t)(t->icap - 1);
    uint64_t slot = xp_h_hash(t, key) & mask;
    int64_t first_tomb = -1;
    while (t->idx[slot] != 0) {
        if (t->idx[slot] > 0) {
            int64_t pos = t->idx[slot] - 1;
            if (xp_h_eq(t, t->e[pos].key, key)) {
                t->e[pos].val = val;
                return 0;
            }
        } else if (first_tomb < 0) first_tomb = (int64_t)slot;
        slot = (slot + 1) & mask;
    }
    if (t->elen == t->ecap) {
        if (t->len * 2 < t->elen) {
            xp_h_compact(t);
            /* Compaction rebuilt the index; find the insert slot
               again (the key is known absent). */
            slot = xp_h_hash(t, key) & mask;
            first_tomb = -1;
            while (t->idx[slot] > 0) slot = (slot + 1) & mask;
        } else {
            int64_t old_ecap = t->ecap;
            t->ecap *= 2;
            t->e = (XpHEnt*)xp_realloc_for(t, t->e,
                (size_t)old_ecap * sizeof(XpHEnt),
                (size_t)t->ecap * sizeof(XpHEnt));
        }
    }
    int64_t pos = t->elen++;
    t->e[pos].key = key;
    t->e[pos].val = val;
    t->e[pos].state = XP_H_FULL;
    t->len++;
    if (first_tomb >= 0) slot = (uint64_t)first_tomb;
    else t->iused++;
    t->idx[slot] = pos + 1;
    return 1;
}
static void xp_h_remove_at(XpHTable* t, int64_t pos) {
    uint64_t key = t->e[pos].key;
    t->e[pos].state = XP_H_TOMB;
    t->len--;
    uint64_t mask = (uint64_t)(t->icap - 1);
    uint64_t slot = xp_h_hash(t, key) & mask;
    while (t->idx[slot] != 0) {
        if (t->idx[slot] == pos + 1) { t->idx[slot] = -1; break; }
        slot = (slot + 1) & mask;
    }
    if (t->elen > 64 && t->len * 2 < t->elen) xp_h_compact(t);
}
static int xp_h_remove(XpHTable* t, uint64_t key) {
    int64_t pos = xp_h_find(t, key);
    if (pos < 0) return 0;
    xp_h_remove_at(t, pos);
    return 1;
}
static void xp_h_clear(XpHTable* t) {
    t->elen = 0;
    t->len = 0;
    t->iused = 0;
    memset(t->idx, 0, (size_t)t->icap * sizeof(int64_t));
}
static XpVec* xp_h_collect(XpHTable* t, int values) {
    XpVec* v = xprt_vec_new();
    if (!t) return v;   /* null Map/Set = empty */
    for (int64_t i = 0; i < t->elen; i++)
        if (t->e[i].state == XP_H_FULL)
            xprt_vec_push_word(v, values ? t->e[i].val : t->e[i].key);
    return v;
}
static void xp_h_clone_into(const XpHTable* src, XpHTable* dst) {
    for (int64_t i = 0; i < src->elen; i++)
        if (src->e[i].state == XP_H_FULL)
            xp_h_put(dst, src->e[i].key, src->e[i].val);
}

XpHMap* xprt_hmap_new(int64_t str_key) {
    XpHTable* t = (XpHTable*)xp_alloc(sizeof(XpHTable));
    xp_h_init(t, str_key ? 1 : 0, 0);
    return t;
}
XpHMap* xprt_hmap_new_blob(int64_t key_words) {
    XpHTable* t = (XpHTable*)xp_alloc(sizeof(XpHTable));
    xp_h_init(t, 0, key_words);
    return t;
}
XpHMap* xprt_hmap_new_blob_desc(const char* desc) {
    XpHTable* t = (XpHTable*)xp_alloc(sizeof(XpHTable));
    xp_h_init(t, 0, 0);
    t->key_desc = xp_strdup0(desc);
    return t;
}
void xprt_hmap_set(XpHMap* m, uint64_t key, uint64_t val) {
    if (m) xp_h_put((XpHTable*)m, key, val);
}
int xprt_hmap_has(XpHMap* m, uint64_t key) {
    return m && xp_h_find((const XpHTable*)m, key) >= 0;
}
uint64_t xprt_hmap_get(XpHMap* m, uint64_t key) {
    if (m) {
        int64_t idx = xp_h_find((const XpHTable*)m, key);
        if (idx >= 0) return ((XpHTable*)m)->e[idx].val;
    }
    // Map.get's contract on every backend: a missing key is a
    // panic, never a silent default value.
    xprt_panic(xprt_str_new("Map.get: key not present"));
}
uint64_t xprt_hmap_get_or(XpHMap* m, uint64_t key, uint64_t dflt) {
    if (m) {
        int64_t idx = xp_h_find((const XpHTable*)m, key);
        if (idx >= 0) return ((XpHTable*)m)->e[idx].val;
    }
    return dflt;
}
int xprt_hmap_remove(XpHMap* m, uint64_t key) {
    return m ? xp_h_remove((XpHTable*)m, key) : 0;
}
int64_t xprt_hmap_len(XpHMap* m) { return m ? ((XpHTable*)m)->len : 0; }
void xprt_hmap_clear(XpHMap* m) { if (m) xp_h_clear((XpHTable*)m); }
XpVec* xprt_hmap_keys(XpHMap* m) { return xp_h_collect((XpHTable*)m, 0); }
XpVec* xprt_hmap_values(XpHMap* m) { return xp_h_collect((XpHTable*)m, 1); }
XpHMap* xprt_hmap_clone(const XpHMap* m) {
    if (!m) return NULL;
    const XpHTable* src = (const XpHTable*)m;
    XpHTable* t = (XpHTable*)xp_alloc(sizeof(XpHTable));
    xp_h_init(t, src->str_key, src->key_words);
    t->key_desc = xp_strdup0(src->key_desc);
    xp_h_clone_into(src, t);
    return t;
}
void xprt_hmap_free(XpHMap* m) {
    if (!m) return;
    XpHTable* t = (XpHTable*)m;
    xp_free(t->key_desc);
    xp_free(t->idx);
    xp_free(t->e);
    xp_free(t);
}

XpHSet* xprt_hset_new(int64_t str_elem) {
    XpHTable* t = (XpHTable*)xp_alloc(sizeof(XpHTable));
    xp_h_init(t, str_elem ? 1 : 0, 0);
    return t;
}
XpHSet* xprt_hset_new_blob(int64_t key_words) {
    XpHTable* t = (XpHTable*)xp_alloc(sizeof(XpHTable));
    xp_h_init(t, 0, key_words);
    return t;
}
XpHSet* xprt_hset_new_blob_desc(const char* desc) {
    XpHTable* t = (XpHTable*)xp_alloc(sizeof(XpHTable));
    xp_h_init(t, 0, 0);
    t->key_desc = xp_strdup0(desc);
    return t;
}
int xprt_hset_add(XpHSet* s, uint64_t elem) {
    return s ? xp_h_put((XpHTable*)s, elem, 0) : 0;
}
int xprt_hset_has(XpHSet* s, uint64_t elem) {
    return s && xp_h_find((const XpHTable*)s, elem) >= 0;
}
int xprt_hset_remove(XpHSet* s, uint64_t elem) {
    return s ? xp_h_remove((XpHTable*)s, elem) : 0;
}
int64_t xprt_hset_len(XpHSet* s) { return s ? ((XpHTable*)s)->len : 0; }
void xprt_hset_clear(XpHSet* s) { if (s) xp_h_clear((XpHTable*)s); }
XpVec* xprt_hset_to_vec(XpHSet* s) { return xp_h_collect((XpHTable*)s, 0); }
XpHSet* xprt_hset_clone(const XpHSet* s) {
    if (!s) return NULL;
    const XpHTable* src = (const XpHTable*)s;
    XpHTable* t = (XpHTable*)xp_alloc(sizeof(XpHTable));
    xp_h_init(t, src->str_key, src->key_words);
    t->key_desc = xp_strdup0(src->key_desc);
    xp_h_clone_into(src, t);
    return t;
}
void xprt_hset_free(XpHSet* s) {
    if (!s) return;
    XpHTable* t = (XpHTable*)s;
    xp_free(t->key_desc);
    xp_free(t->idx);
    xp_free(t->e);
    xp_free(t);
}

// ─────────────────────────────────────────────────────────────
// Aggregate deep copy / equality by type descriptor (see xprt.h).
// The native backend represents Vec/Map/Set as the XpVec/XpHMap/
// XpHSet pointers above and forge/tuple/enum values as zeroed
// word blocks (xprt_env_alloc); value semantics copy on every
// assignment/parameter/return, which is exactly this clone.
// ─────────────────────────────────────────────────────────────
static const char* xp_desc_skip(const char* d) {
    if (!*d) return d;
    char c = *d++;
    if (c == 'V' || c == 'M' || c == 'S' || c == 'F' || c == 'E' || c == 'B') {
        if (*d == '<') {
            int depth = 0;
            do {
                if (*d == '<') depth++;
                else if (*d == '>') depth--;
                d++;
            } while (*d && depth > 0);
        }
    }
    return d;
}
/* Split the inside of X<...> into top-level comma parts (pointers
   into the descriptor, not NUL-terminated). Returns count. */
static int xp_desc_parts(const char* d, const char** starts, int max) {
    /* d points at '<' */
    int n = 0;
    const char* p = d + 1;
    if (*p == '>') return 0;
    while (*p && *p != '>' && n < max) {
        starts[n++] = p;
        p = xp_desc_skip(p);
        if (*p == ',') p++;
    }
    return n;
}
static uint64_t xp_agg_clone_word(uint64_t w, const char* d);
static int xp_agg_eq_word(uint64_t a, uint64_t b, const char* d);

/* Flat aggregate layout (Phase 5): a forge/tuple/enum whose every
   field/payload word is a plain scalar (i/f/p/u — no str, closure
   or nested aggregate to copy or release). Cloning one is a word
   memcpy and freeing one is releasing the block; the descriptor
   recursion below is only needed when a word owns something.
   Returns the block word count, or 0 when not flat. For an enum
   the inactive payload words are copied too: they are scalar
   words that are never read (probe reads the active variant) and
   never freed, so the copy is unobservable. */
static int64_t xp_desc_flat_words(const char* d) {
    if (*d == 'F') {
        const char* parts[64];
        int n = xp_desc_parts(d + 1, parts, 64);
        if (n == 0) return 1;
        if (n >= 64) return 0; /* parts truncated: not proven flat */
        for (int i = 0; i < n; i++) {
            char c = *parts[i];
            if (c != 'i' && c != 'f' && c != 'p' && c != 'u') return 0;
        }
        return n;
    }
    if (*d == 'E') {
        int64_t best = 0;
        const char* p = d + 2;
        while (*p && *p != '>') {
            int64_t cnt = 0;
            while (*p && *p != ';' && *p != '>') {
                char c = *p;
                if (c != 'i' && c != 'f' && c != 'p' && c != 'u')
                    return 0;
                cnt++;
                p = xp_desc_skip(p);
                if (*p == ',') p++;
            }
            if (cnt > best) best = cnt;
            if (*p == ';') p++;
        }
        return 1 + best;
    }
    return 0;
}

static int xp_desc_is_agg(const char* d) {
    return *d == 'V' || *d == 'M' || *d == 'S' || *d == 'F' || *d == 'E';
}
/* Words in a flattened composite key/element block for desc. */
static int64_t xp_desc_key_words(const char* d) {
    if (*d == 'F') {
        const char* parts[64];
        int n = xp_desc_parts(d + 1, parts, 64);
        return n > 0 ? n : 1;
    }
    if (*d == 'E') {
        /* 1 + max payload count */
        int best = 0;
        const char* p = d + 2; /* skip E< */
        while (*p && *p != '>') {
            int cnt = 0;
            while (*p && *p != ';' && *p != '>') {
                cnt++;
                p = xp_desc_skip(p);
                if (*p == ',') p++;
            }
            if (cnt > best) best = cnt;
            if (*p == ';') p++;
        }
        return 1 + best;
    }
    return 1;
}


/* ── Descriptor-aware composite-key hashing/equality/ordering ──
   Key descriptor grammar (describes the layout of the word block
   a composite Map key / Set element slot points to):
     i f p k   one scalar/pointer word
     s         one XpStr* word, hashed/compared by CONTENT
     B<inner>  one word pointing to a nested block laid out as
               `inner` (native backend: nested forge/enum fields
               are block pointers)
     F<a,b,..> fields laid out inline in order (LLVM backend
               flattens nested forges; the top level of both
               backends is the block contents)
     E<p0;p1>  tag word, then the active variant's payload inline
               (payload descriptors comma-separated per variant,
               variants semicolon-separated)
     V<e> M<k,v> S<e>  container handle word (identity; sema
               XP2074 rejects containers inside keys, so this is
               only a total-function fallback)
   Widths: F sums field widths, E is 1 + widest payload, every
   other form is one word. */
static int64_t xp_key_width(const char* d) {
    if (*d == 'F') {
        const char* parts[64];
        int n = xp_desc_parts(d + 1, parts, 64);
        int64_t w = 0;
        for (int i = 0; i < n; i++) w += xp_key_width(parts[i]);
        return w > 0 ? w : 1;
    }
    if (*d == 'E') {
        int64_t best = 0;
        const char* p = d + 2;
        while (*p && *p != '>') {
            int64_t w = 0;
            while (*p && *p != ';' && *p != '>') {
                w += xp_key_width(p);
                p = xp_desc_skip(p);
                if (*p == ',') p++;
            }
            if (w > best) best = w;
            if (*p == ';') p++;
        }
        return 1 + best;
    }
    return 1;
}
static uint64_t xp_hash_mix(uint64_t h, uint64_t x) {
    h ^= x + 0x9E3779B97F4A7C15ULL + (h << 6) + (h >> 2);
    return h * 1099511628211ULL;
}
static uint64_t xp_str_hash_word(uint64_t w) {
    const XpStr* s = (const XpStr*)(uintptr_t)w;
    uint64_t h = 14695981039346656037ULL;
    if (s) {
        h = xp_hash_mix(h, (uint64_t)s->len);
        for (int64_t i = 0; i < s->len; i++) {
            h ^= (uint8_t)s->data[i];
            h *= 1099511628211ULL;
        }
    }
    return h;
}
static uint64_t xp_key_hash_words(const uint64_t* w, const char* d) {
    uint64_t h = 14695981039346656037ULL;
    switch (*d) {
        case 's': return xp_str_hash_word(w ? w[0] : 0);
        case 'B': {
            const uint64_t* inner = w ? (const uint64_t*)(uintptr_t)w[0] : NULL;
            if (!inner) return xp_hash_mix(h, 0);
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            return xp_key_hash_words(inner, parts[0]);
        }
        case 'F': {
            const char* parts[64];
            int n = xp_desc_parts(d + 1, parts, 64);
            int64_t off = 0;
            for (int i = 0; i < n; i++) {
                h = xp_hash_mix(h, xp_key_hash_words(w ? w + off : NULL, parts[i]));
                off += xp_key_width(parts[i]);
            }
            return h;
        }
        case 'E': {
            int64_t tag = w ? (int64_t)w[0] : 0;
            h = xp_hash_mix(h, (uint64_t)tag);
            const char* p = d + 2;
            for (int64_t v = 0; *p && *p != '>'; v++) {
                int64_t off = 1;
                while (*p && *p != ';' && *p != '>') {
                    if (v == tag)
                        h = xp_hash_mix(h, xp_key_hash_words(w ? w + off : NULL, p));
                    off += xp_key_width(p);
                    p = xp_desc_skip(p);
                    if (*p == ',') p++;
                }
                if (*p == ';') p++;
            }
            return h;
        }
        default: return xp_hash_mix(h, w ? w[0] : 0);
    }
}
static int xp_key_eq_words(const uint64_t* a, const uint64_t* b, const char* d) {
    switch (*d) {
        case 's': return xprt_str_cmp((XpStr*)(uintptr_t)(a ? a[0] : 0),
                                       (XpStr*)(uintptr_t)(b ? b[0] : 0)) == 0;
        case 'f': {
            double da = 0, db = 0;
            uint64_t wa = a ? a[0] : 0, wb = b ? b[0] : 0;
            memcpy(&da, &wa, 8); memcpy(&db, &wb, 8);
            return da == db;
        }
        case 'B': {
            const uint64_t* ia = a ? (const uint64_t*)(uintptr_t)a[0] : NULL;
            const uint64_t* ib = b ? (const uint64_t*)(uintptr_t)b[0] : NULL;
            if (!ia || !ib) return ia == ib;
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            return xp_key_eq_words(ia, ib, parts[0]);
        }
        case 'F': {
            const char* parts[64];
            int n = xp_desc_parts(d + 1, parts, 64);
            int64_t off = 0;
            for (int i = 0; i < n; i++) {
                if (!xp_key_eq_words(a ? a + off : NULL, b ? b + off : NULL, parts[i]))
                    return 0;
                off += xp_key_width(parts[i]);
            }
            return 1;
        }
        case 'E': {
            int64_t ta = a ? (int64_t)a[0] : 0, tb = b ? (int64_t)b[0] : 0;
            if (ta != tb) return 0;
            const char* p = d + 2;
            for (int64_t v = 0; *p && *p != '>'; v++) {
                int64_t off = 1;
                while (*p && *p != ';' && *p != '>') {
                    if (v == ta && !xp_key_eq_words(a ? a + off : NULL,
                                                     b ? b + off : NULL, p))
                        return 0;
                    off += xp_key_width(p);
                    p = xp_desc_skip(p);
                    if (*p == ',') p++;
                }
                if (*p == ';') p++;
            }
            return 1;
        }
        default: return (a ? a[0] : 0) == (b ? b[0] : 0);
    }
}
static int xp_key_cmp_words(const uint64_t* a, const uint64_t* b, const char* d) {
    switch (*d) {
        case 's': return xprt_str_cmp((XpStr*)(uintptr_t)(a ? a[0] : 0),
                                       (XpStr*)(uintptr_t)(b ? b[0] : 0));
        case 'f': {
            double da = 0, db = 0;
            uint64_t wa = a ? a[0] : 0, wb = b ? b[0] : 0;
            memcpy(&da, &wa, 8); memcpy(&db, &wb, 8);
            if (da < db) return -1;
            if (db < da) return 1;
            return 0; /* equal, or NaN on a side: matches C++ < fall-through */
        }
        case 'B': {
            const uint64_t* ia = a ? (const uint64_t*)(uintptr_t)a[0] : NULL;
            const uint64_t* ib = b ? (const uint64_t*)(uintptr_t)b[0] : NULL;
            if (!ia || !ib) return ia == ib ? 0 : (ia ? 1 : -1);
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            return xp_key_cmp_words(ia, ib, parts[0]);
        }
        case 'F': {
            const char* parts[64];
            int n = xp_desc_parts(d + 1, parts, 64);
            int64_t off = 0;
            for (int i = 0; i < n; i++) {
                int c = xp_key_cmp_words(a ? a + off : NULL, b ? b + off : NULL, parts[i]);
                if (c) return c;
                off += xp_key_width(parts[i]);
            }
            return 0;
        }
        case 'E': {
            int64_t ta = a ? (int64_t)a[0] : 0, tb = b ? (int64_t)b[0] : 0;
            if (ta != tb) return ta < tb ? -1 : 1;
            const char* p = d + 2;
            for (int64_t v = 0; *p && *p != '>'; v++) {
                int64_t off = 1;
                while (*p && *p != ';' && *p != '>') {
                    if (v == ta) {
                        int c = xp_key_cmp_words(a ? a + off : NULL,
                                                  b ? b + off : NULL, p);
                        if (c) return c;
                    }
                    off += xp_key_width(p);
                    p = xp_desc_skip(p);
                    if (*p == ',') p++;
                }
                if (*p == ';') p++;
            }
            return 0;
        }
        case 'p': case 'k': case 'u': case 'V': case 'M': case 'S': {
            uint64_t wa = a ? a[0] : 0, wb = b ? b[0] : 0;
            return wa == wb ? 0 : (wa < wb ? -1 : 1);
        }
        default: {
            int64_t wa = a ? (int64_t)a[0] : 0, wb = b ? (int64_t)b[0] : 0;
            return wa == wb ? 0 : (wa < wb ? -1 : 1);
        }
    }
}
int xprt_key_cmp(void* a, void* b, const char* desc) {
    if (!desc || !*desc) return a == b ? 0 : (a < b ? -1 : 1);
    return xp_key_cmp_words((const uint64_t*)a, (const uint64_t*)b, desc);
}
/* Convert a native aggregate descriptor (nested forge/enum words
   are block pointers) into the key-layout descriptor for a table
   whose key slot points at that block. Caller frees. */
typedef struct { char* buf; size_t len; size_t cap; } XpStrBuf;
static void xp_sb_putc(XpStrBuf* b, char c) {
    if (b->len + 2 > b->cap) {
        b->cap = b->cap ? b->cap * 2 : 64;
        b->buf = (char*)realloc(b->buf, b->cap);
    }
    b->buf[b->len++] = c;
    b->buf[b->len] = 0;
}
static void xp_key_desc_from_agg_rec(XpStrBuf* out, const char* d, int top) {
    if (*d == 'F' || *d == 'E') {
        if (!top) { xp_sb_putc(out, 'B'); xp_sb_putc(out, '<'); }
        xp_sb_putc(out, *d);
        xp_sb_putc(out, '<');
        const char* p = d + 2;
        int first = 1;
        while (*p && *p != '>') {
            if (*p == ';') { xp_sb_putc(out, ';'); p++; first = 1; continue; }
            if (!first) xp_sb_putc(out, ',');
            first = 0;
            xp_key_desc_from_agg_rec(out, p, 0);
            p = xp_desc_skip(p);
            if (*p == ',') p++;
        }
        xp_sb_putc(out, '>');
        if (!top) xp_sb_putc(out, '>');
        return;
    }
    if (*d == 'V' || *d == 'M' || *d == 'S') {
        xp_sb_putc(out, *d);
        xp_sb_putc(out, '<');
        const char* parts[2];
        int n = xp_desc_parts(d + 1, parts, 2);
        for (int i = 0; i < n; i++) {
            if (i) xp_sb_putc(out, ',');
            xp_key_desc_from_agg_rec(out, parts[i], 0);
        }
        xp_sb_putc(out, '>');
        return;
    }
    xp_sb_putc(out, *d ? *d : 'i');
}
static char* xp_key_desc_from_agg(const char* agg) {
    XpStrBuf b = { NULL, 0, 0 };
    xp_key_desc_from_agg_rec(&b, agg, 1);
    return b.buf;
}

static uint64_t xp_agg_clone_word_inner(uint64_t w, const char* d);
static uint64_t xp_agg_clone_word(uint64_t w, const char* d) {
    /* The clone lives in the source's region: cloning an
       outside-capsule aggregate inside a capsule (a store
       into outer storage) allocates on the heap, never in
       the arena that is about to be bulk-released. */
    if (w && (*d == 'V' || *d == 'M' || *d == 'S' ||
              *d == 'F' || *d == 'E')) {
        if (xp_owner_is_heap((const void*)(uintptr_t)w)) {
            xprt_alloc_heap_push();
            uint64_t c = xp_agg_clone_word_inner(w, d);
            xprt_alloc_heap_pop();
            return c;
        }
        /* Arena source: arena clone, unless an outer
           heap push (target outside the capsule) is in
           force — that wins, the copy must outlive the
           arena. */
        return xp_agg_clone_word_inner(w, d);
    }
    return xp_agg_clone_word_inner(w, d);
}
static uint64_t xp_agg_clone_word_inner(uint64_t w, const char* d) {
    switch (*d) {
        case 's': return (uint64_t)(uintptr_t)xprt_str_clone((XpStr*)(uintptr_t)w);
        case 'k': xprt_closure_retain((void*)(uintptr_t)w); return w;
        case 'V': {
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            XpVec* src = (XpVec*)(uintptr_t)w;
            XpVec* c = src ? xprt_vec_clone(src) : xprt_vec_new();
            for (int64_t i = 0; i < c->len; i++)
                c->data[i] = xp_agg_clone_word(c->data[i], parts[0]);
            return (uint64_t)(uintptr_t)c;
        }
        case 'M': {
            const char* parts[2];
            xp_desc_parts(d + 1, parts, 2);
            XpHMap* src = (XpHMap*)(uintptr_t)w;
            XpHMap* c;
            if (src && xp_desc_is_agg(parts[0])) {
                char* kd = xp_key_desc_from_agg(parts[0]);
                c = xprt_hmap_new_blob_desc(kd);
                free(kd);
            }
            else if (src) c = xprt_hmap_new(*parts[0] == 's');
            else if (xp_desc_is_agg(parts[0])) {
                char* kd = xp_key_desc_from_agg(parts[0]);
                c = xprt_hmap_new_blob_desc(kd);
                free(kd);
            }
            else c = xprt_hmap_new(*parts[0] == 's');
            /* Clone straight from the source's dense entries in
               insertion order. The previous snapshot + remove +
               set dance freed/aliased borrowed key words once
               str copies stopped being refcounted shares. */
            if (src) {
                XpHTable* st = (XpHTable*)src;
                for (int64_t i = 0; i < st->elen; i++)
                    if (st->e[i].state == XP_H_FULL)
                        xp_h_put((XpHTable*)c,
                                 xp_agg_clone_word(st->e[i].key, parts[0]),
                                 xp_agg_clone_word(st->e[i].val, parts[1]));
            }
            return (uint64_t)(uintptr_t)c;
        }
        case 'S': {
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            XpHSet* src = (XpHSet*)(uintptr_t)w;
            XpHSet* c;
            if (src && xp_desc_is_agg(parts[0])) {
                char* kd = xp_key_desc_from_agg(parts[0]);
                c = xprt_hset_new_blob_desc(kd);
                free(kd);
            }
            else if (src) c = xprt_hset_new(*parts[0] == 's');
            else if (xp_desc_is_agg(parts[0])) {
                char* kd = xp_key_desc_from_agg(parts[0]);
                c = xprt_hset_new_blob_desc(kd);
                free(kd);
            }
            else c = xprt_hset_new(*parts[0] == 's');
            if (src) {
                XpHTable* st = (XpHTable*)src;
                for (int64_t i = 0; i < st->elen; i++)
                    if (st->e[i].state == XP_H_FULL)
                        xp_h_put((XpHTable*)c,
                                 xp_agg_clone_word(st->e[i].key, parts[0]), 0);
            }
            return (uint64_t)(uintptr_t)c;
        }
        case 'F': {
            int64_t flat = xp_desc_flat_words(d);
            if (flat > 0) {
                uint64_t* src = (uint64_t*)(uintptr_t)w;
                uint64_t* c = (uint64_t*)xprt_env_alloc(flat * 8);
                if (src) memcpy(c, src, (size_t)flat * 8);
                return (uint64_t)(uintptr_t)c;
            }
            const char* parts[64];
            int n = xp_desc_parts(d + 1, parts, 64);
            int words = n > 0 ? n : 1;
            uint64_t* src = (uint64_t*)(uintptr_t)w;
            uint64_t* c = (uint64_t*)xprt_env_alloc(words * 8);
            for (int i = 0; i < n; i++)
                c[i] = xp_agg_clone_word(src ? src[i] : 0, parts[i]);
            return (uint64_t)(uintptr_t)c;
        }
        case 'E': {
            int64_t flat = xp_desc_flat_words(d);
            if (flat > 0) {
                uint64_t* src = (uint64_t*)(uintptr_t)w;
                uint64_t* c = (uint64_t*)xprt_env_alloc(flat * 8);
                if (src) memcpy(c, src, (size_t)flat * 8);
                return (uint64_t)(uintptr_t)c;
            }
            int64_t words = xp_desc_key_words(d);
            uint64_t* src = (uint64_t*)(uintptr_t)w;
            uint64_t* c = (uint64_t*)xprt_env_alloc(words * 8);
            if (!src) return (uint64_t)(uintptr_t)c;
            c[0] = src[0];
            /* find this tag's payload descriptors */
            const char* p = d + 2;
            int64_t tag = (int64_t)src[0];
            for (int64_t v = 0; *p && *p != '>'; v++) {
                int idx = 0;
                while (*p && *p != ';' && *p != '>') {
                    if (v == tag)
                        c[1 + idx] = xp_agg_clone_word(src[1 + idx], p);
                    idx++;
                    p = xp_desc_skip(p);
                    if (*p == ',') p++;
                }
                if (*p == ';') p++;
            }
            return (uint64_t)(uintptr_t)c;
        }
        default: return w; /* i f p and anything scalar */
    }
}

static int xp_agg_eq_word(uint64_t a, uint64_t b, const char* d) {
    switch (*d) {
        case 's': return xprt_str_cmp((XpStr*)(uintptr_t)a,
                                       (XpStr*)(uintptr_t)b) == 0;
        case 'f': {
            double da, db;
            memcpy(&da, &a, 8); memcpy(&db, &b, 8);
            return da == db;
        }
        case 'V': {
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            XpVec* va = (XpVec*)(uintptr_t)a;
            XpVec* vb = (XpVec*)(uintptr_t)b;
            int64_t la = va ? va->len : 0, lb = vb ? vb->len : 0;
            if (la != lb) return 0;
            for (int64_t i = 0; i < la; i++)
                if (!xp_agg_eq_word(va->data[i],
                                    vb->data[i], parts[0]))
                    return 0;
            return 1;
        }
        case 'M': {
            const char* parts[2];
            xp_desc_parts(d + 1, parts, 2);
            XpHMap* ma = (XpHMap*)(uintptr_t)a;
            XpHMap* mb = (XpHMap*)(uintptr_t)b;
            if (xprt_hmap_len(ma) != xprt_hmap_len(mb)) return 0;
            XpVec* keys = xprt_hmap_keys(ma);
            int ok = 1;
            for (int64_t i = 0; i < keys->len && ok; i++) {
                uint64_t key = keys->data[i];
                if (!xprt_hmap_has(mb, key)) ok = 0;
                else ok = xp_agg_eq_word(xprt_hmap_get(ma, key),
                                         xprt_hmap_get(mb, key), parts[1]);
            }
            xprt_vec_free(keys);
            return ok;
        }
        case 'S': {
            XpHSet* sa = (XpHSet*)(uintptr_t)a;
            XpHSet* sb = (XpHSet*)(uintptr_t)b;
            if (xprt_hset_len(sa) != xprt_hset_len(sb)) return 0;
            XpVec* elems = xprt_hset_to_vec(sa);
            int ok = 1;
            for (int64_t i = 0; i < elems->len && ok; i++)
                ok = xprt_hset_has(sb, elems->data[i]);
            xprt_vec_free(elems);
            return ok;
        }
        case 'F': {
            const char* parts[64];
            int n = xp_desc_parts(d + 1, parts, 64);
            uint64_t* fa = (uint64_t*)(uintptr_t)a;
            uint64_t* fb = (uint64_t*)(uintptr_t)b;
            if (!fa || !fb) return fa == fb;
            for (int i = 0; i < n; i++)
                if (!xp_agg_eq_word(fa[i], fb[i], parts[i])) return 0;
            return 1;
        }
        case 'E': {
            uint64_t* ea = (uint64_t*)(uintptr_t)a;
            uint64_t* eb = (uint64_t*)(uintptr_t)b;
            if (!ea || !eb) return ea == eb;
            if (ea[0] != eb[0]) return 0;
            const char* p = d + 2;
            int64_t tag = (int64_t)ea[0];
            for (int64_t v = 0; *p && *p != '>'; v++) {
                int idx = 0;
                while (*p && *p != ';' && *p != '>') {
                    if (v == tag &&
                        !xp_agg_eq_word(ea[1 + idx], eb[1 + idx], p))
                        return 0;
                    idx++;
                    p = xp_desc_skip(p);
                    if (*p == ',') p++;
                }
                if (*p == ';') p++;
            }
            return 1;
        }
        default: return a == b;
    }
}

/* Inverse of xp_agg_clone_word: release/free every slot the
   clone retained/copied, then the container/block. Only safe
   on a uniquely-owned value (see xprt.h). Forge/tuple/enum
   blocks come from xprt_env_alloc (refcount 0, never retained
   as aggregate slots), so xprt_env_release frees them. */
static void xp_agg_free_word(uint64_t w, const char* d) {
    switch (*d) {
        case 's': xprt_str_release((XpStr*)(uintptr_t)w); return;
        case 'k': xprt_closure_release((void*)(uintptr_t)w); return;
        case 'V': {
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            XpVec* v = (XpVec*)(uintptr_t)w;
            if (!v) return;
            for (int64_t i = 0; i < v->len; i++)
                xp_agg_free_word(v->data[i], parts[0]);
            xprt_vec_free(v);
            return;
        }
        case 'M': {
            const char* parts[2];
            xp_desc_parts(d + 1, parts, 2);
            XpHMap* m = (XpHMap*)(uintptr_t)w;
            if (!m) return;
            /* Free from the dense entries directly: a keys()
               snapshot borrows the stored key words, so freeing
               through it freed keys the table still compared
               against (use-after-free once str copies became
               independent buffers). */
            XpHTable* t = (XpHTable*)m;
            for (int64_t i = 0; i < t->elen; i++) {
                if (t->e[i].state != XP_H_FULL) continue;
                xp_agg_free_word(t->e[i].val, parts[1]);
                xp_agg_free_word(t->e[i].key, parts[0]);
            }
            xprt_hmap_free(m);
            return;
        }
        case 'S': {
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            XpHSet* s = (XpHSet*)(uintptr_t)w;
            if (!s) return;
            XpHTable* t = (XpHTable*)s;
            for (int64_t i = 0; i < t->elen; i++)
                if (t->e[i].state == XP_H_FULL)
                    xp_agg_free_word(t->e[i].key, parts[0]);
            xprt_hset_free(s);
            return;
        }
        case 'F': {
            uint64_t* b = (uint64_t*)(uintptr_t)w;
            if (!b) return;
            if (xp_desc_flat_words(d) > 0) {
                xprt_env_release(b);
                return;
            }
            const char* parts[64];
            int n = xp_desc_parts(d + 1, parts, 64);
            for (int i = 0; i < n; i++)
                xp_agg_free_word(b[i], parts[i]);
            xprt_env_release(b);
            return;
        }
        case 'E': {
            uint64_t* b = (uint64_t*)(uintptr_t)w;
            if (!b) return;
            if (xp_desc_flat_words(d) > 0) {
                xprt_env_release(b);
                return;
            }
            const char* p = d + 2;
            int64_t tag = (int64_t)b[0];
            for (int64_t v = 0; *p && *p != '>'; v++) {
                int idx = 0;
                while (*p && *p != ';' && *p != '>') {
                    if (v == tag)
                        xp_agg_free_word(b[1 + idx], p);
                    idx++;
                    p = xp_desc_skip(p);
                    if (*p == ',') p++;
                }
                if (*p == ';') p++;
            }
            xprt_env_release(b);
            return;
        }
        default: return; /* i f p and anything scalar: not owned */
    }
}

void xprt_agg_free(void* v, const char* desc) {
    if (!desc || !*desc || !v) return;
    xp_agg_free_word((uint64_t)(uintptr_t)v, desc);
}
void* xprt_agg_clone(void* v, const char* desc) {
    if (!desc || !*desc) return v;
    return (void*)(uintptr_t)xp_agg_clone_word((uint64_t)(uintptr_t)v, desc);
}
/* Release the owned slots inside a forge/enum block without
   releasing the block itself (the in-place assign below keeps
   the block). Mirrors the F/E arms of xp_agg_free_word. */
static void xp_agg_free_contents(uint64_t* b, const char* d) {
    if (!b || xp_desc_flat_words(d) > 0) return;
    if (*d == 'F') {
        const char* parts[64];
        int n = xp_desc_parts(d + 1, parts, 64);
        for (int i = 0; i < n; i++)
            xp_agg_free_word(b[i], parts[i]);
    } else if (*d == 'E') {
        const char* p = d + 2;
        int64_t tag = (int64_t)b[0];
        for (int64_t v = 0; *p && *p != '>'; v++) {
            int idx = 0;
            while (*p && *p != ';' && *p != '>') {
                if (v == tag)
                    xp_agg_free_word(b[1 + idx], p);
                idx++;
                p = xp_desc_skip(p);
                if (*p == ',') p++;
            }
            if (*p == ';') p++;
        }
    }
}
void xprt_agg_assign(void* dst, void* src, const char* desc) {
    if (!dst || !desc || (*desc != 'F' && *desc != 'E')) return;
    /* Clone first: src may alias dst's own slots. The
       target block pre-exists (the caller's receiver), so
       the copy allocates on the heap even inside a
       capsule. */
    xprt_alloc_heap_push();
    uint64_t* copy = (uint64_t*)(uintptr_t)
        xp_agg_clone_word((uint64_t)(uintptr_t)src, desc);
    xprt_alloc_heap_pop();
    xp_agg_free_contents((uint64_t*)dst, desc);
    int64_t words = xp_desc_key_words(desc);
    if (copy) memcpy(dst, copy, (size_t)words * 8);
    xprt_env_release(copy);
}
int xprt_agg_eq(void* a, void* b, const char* desc) {
    if (!desc || !*desc) return a == b;
    return xp_agg_eq_word((uint64_t)(uintptr_t)a,
                          (uint64_t)(uintptr_t)b, desc);
}


/* Lexicographic ordering by aggregate descriptor: forge fields in
   declaration order, enum tag then active payload, str by content,
   Vec element-wise then length, Map/Set by their sorted entries
   (the C++ backends' std::map/std::set operator< semantics). */
static int xp_agg_cmp_word(uint64_t a, uint64_t b, const char* d);
static void xp_sort_words(uint64_t* w, int64_t n, const char* d) {
    for (int64_t i = 1; i < n; i++) {
        uint64_t x = w[i];
        int64_t j = i - 1;
        while (j >= 0 && xp_agg_cmp_word(w[j], x, d) > 0) { w[j + 1] = w[j]; j--; }
        w[j + 1] = x;
    }
}
static int xp_agg_cmp_word(uint64_t a, uint64_t b, const char* d) {
    switch (*d) {
        case 's': return xprt_str_cmp((XpStr*)(uintptr_t)a, (XpStr*)(uintptr_t)b);
        case 'f': {
            double da, db;
            memcpy(&da, &a, 8); memcpy(&db, &b, 8);
            if (da < db) return -1;
            if (db < da) return 1;
            return 0;
        }
        case 'V': {
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            XpVec* va = (XpVec*)(uintptr_t)a;
            XpVec* vb = (XpVec*)(uintptr_t)b;
            int64_t la = va ? va->len : 0, lb = vb ? vb->len : 0;
            int64_t n = la < lb ? la : lb;
            for (int64_t i = 0; i < n; i++) {
                int c = xp_agg_cmp_word(va->data[i],
                                         vb->data[i], parts[0]);
                if (c) return c;
            }
            return la == lb ? 0 : (la < lb ? -1 : 1);
        }
        case 'M': {
            const char* parts[2];
            xp_desc_parts(d + 1, parts, 2);
            XpHMap* ma = (XpHMap*)(uintptr_t)a;
            XpHMap* mb = (XpHMap*)(uintptr_t)b;
            XpVec* ka = xprt_hmap_keys(ma);
            XpVec* kb = xprt_hmap_keys(mb);
            int64_t la = ka->len, lb = kb->len;
            uint64_t* wa = (uint64_t*)malloc(sizeof(uint64_t) * (size_t)(la > 0 ? la : 1));
            uint64_t* wb = (uint64_t*)malloc(sizeof(uint64_t) * (size_t)(lb > 0 ? lb : 1));
            for (int64_t i = 0; i < la; i++) wa[i] = ka->data[i];
            for (int64_t i = 0; i < lb; i++) wb[i] = kb->data[i];
            xp_sort_words(wa, la, parts[0]);
            xp_sort_words(wb, lb, parts[0]);
            int64_t n = la < lb ? la : lb;
            int r = 0;
            for (int64_t i = 0; i < n && !r; i++) {
                r = xp_agg_cmp_word(wa[i], wb[i], parts[0]);
                if (!r) r = xp_agg_cmp_word(xprt_hmap_get(ma, wa[i]),
                                             xprt_hmap_get(mb, wb[i]), parts[1]);
            }
            if (!r) r = la == lb ? 0 : (la < lb ? -1 : 1);
            free(wa); free(wb);
            xprt_vec_free(ka); xprt_vec_free(kb);
            return r;
        }
        case 'S': {
            const char* parts[1];
            xp_desc_parts(d + 1, parts, 1);
            XpVec* ea = xprt_hset_to_vec((XpHSet*)(uintptr_t)a);
            XpVec* eb = xprt_hset_to_vec((XpHSet*)(uintptr_t)b);
            int64_t la = ea->len, lb = eb->len;
            uint64_t* wa = (uint64_t*)malloc(sizeof(uint64_t) * (size_t)(la > 0 ? la : 1));
            uint64_t* wb = (uint64_t*)malloc(sizeof(uint64_t) * (size_t)(lb > 0 ? lb : 1));
            for (int64_t i = 0; i < la; i++) wa[i] = ea->data[i];
            for (int64_t i = 0; i < lb; i++) wb[i] = eb->data[i];
            xp_sort_words(wa, la, parts[0]);
            xp_sort_words(wb, lb, parts[0]);
            int64_t n = la < lb ? la : lb;
            int r = 0;
            for (int64_t i = 0; i < n && !r; i++)
                r = xp_agg_cmp_word(wa[i], wb[i], parts[0]);
            if (!r) r = la == lb ? 0 : (la < lb ? -1 : 1);
            free(wa); free(wb);
            xprt_vec_free(ea); xprt_vec_free(eb);
            return r;
        }
        case 'F': {
            const char* parts[64];
            int n = xp_desc_parts(d + 1, parts, 64);
            uint64_t* fa = (uint64_t*)(uintptr_t)a;
            uint64_t* fb = (uint64_t*)(uintptr_t)b;
            if (!fa || !fb) return fa == fb ? 0 : (fa ? 1 : -1);
            for (int i = 0; i < n; i++) {
                int c = xp_agg_cmp_word(fa[i], fb[i], parts[i]);
                if (c) return c;
            }
            return 0;
        }
        case 'E': {
            uint64_t* ea = (uint64_t*)(uintptr_t)a;
            uint64_t* eb = (uint64_t*)(uintptr_t)b;
            if (!ea || !eb) return ea == eb ? 0 : (ea ? 1 : -1);
            if (ea[0] != eb[0]) return (int64_t)ea[0] < (int64_t)eb[0] ? -1 : 1;
            const char* p = d + 2;
            int64_t tag = (int64_t)ea[0];
            for (int64_t v = 0; *p && *p != '>'; v++) {
                int idx = 0;
                while (*p && *p != ';' && *p != '>') {
                    if (v == tag) {
                        int c = xp_agg_cmp_word(ea[1 + idx], eb[1 + idx], p);
                        if (c) return c;
                    }
                    idx++;
                    p = xp_desc_skip(p);
                    if (*p == ',') p++;
                }
                if (*p == ';') p++;
            }
            return 0;
        }
        case 'p': case 'k': case 'u':
            return a == b ? 0 : (a < b ? -1 : 1);
        default: {
            int64_t wa = (int64_t)a, wb = (int64_t)b;
            return wa == wb ? 0 : (wa < wb ? -1 : 1);
        }
    }
}
int xprt_agg_cmp(void* a, void* b, const char* desc) {
    if (!desc || !*desc) return a == b ? 0 : (a < b ? -1 : 1);
    return xp_agg_cmp_word((uint64_t)(uintptr_t)a,
                            (uint64_t)(uintptr_t)b, desc);
}


/* ── FFI struct-by-value marshal (native backend) ─────────────
   Descriptor grammar for a C-representable forge (sema XP2077
   guarantees the shape): F<field,...> where a field is
     a 1-byte (i8/u8/bool)   b 2-byte (i16/u16)
     c 4-byte int/char       d f32 (word holds a double)
     e 8-byte int/pointer    f f64
     F<...> nested forge (the block word points to its block)
   Layout is the C struct layout: each field at its natural
   alignment, struct size rounded up to the widest alignment.
   pack writes the native word block into a C-layout buffer;
   unpack is the inverse into a preallocated empty block
   (nested blocks allocated when null). */
static int64_t xp_ffi_align(const char* d, int64_t* size_out);
static int64_t xp_ffi_field_size(const char* d, int64_t* align_out) {
    switch (*d) {
        case 'a': *align_out = 1; return 1;
        case 'b': *align_out = 2; return 2;
        case 'c': case 'd': *align_out = 4; return 4;
        case 'e': case 'f': *align_out = 8; return 8;
        case 'F': return xp_ffi_align(d, align_out);
        default: *align_out = 8; return 8;
    }
}
static int64_t xp_ffi_align(const char* d, int64_t* size_out) {
    /* d at 'F': returns alignment, *size_out = struct size. */
    const char* parts[64];
    int n = xp_desc_parts(d + 1, parts, 64);
    int64_t off = 0, align = 1;
    for (int i = 0; i < n; i++) {
        int64_t fa; int64_t fs = xp_ffi_field_size(parts[i], &fa);
        if (fa > align) align = fa;
        off = (off + fa - 1) / fa * fa + fs;
    }
    *size_out = (off + align - 1) / align * align;
    return align;
}
int64_t xprt_ffi_size(const char* desc) {
    int64_t size = 8;
    if (desc && *desc == 'F') xp_ffi_align(desc, &size);
    return size;
}
static void xp_ffi_pack_block(const uint64_t* block, const char* d,
                              unsigned char* buf) {
    const char* parts[64];
    int n = xp_desc_parts(d + 1, parts, 64);
    int64_t off = 0;
    for (int i = 0; i < n; i++) {
        int64_t fa; int64_t fs = xp_ffi_field_size(parts[i], &fa);
        off = (off + fa - 1) / fa * fa;
        uint64_t w = block ? block[i] : 0;
        if (*parts[i] == 'F') {
            xp_ffi_pack_block((const uint64_t*)(uintptr_t)w, parts[i],
                              buf + off);
        } else if (*parts[i] == 'd') {
            double dv; memcpy(&dv, &w, 8);
            float fv = (float)dv;
            memcpy(buf + off, &fv, 4);
        } else {
            memcpy(buf + off, &w, (size_t)fs);
        }
        off += fs;
    }
}
void xprt_ffi_pack(void* block, const char* desc, void* buf) {
    memset(buf, 0, (size_t)xprt_ffi_size(desc));
    xp_ffi_pack_block((const uint64_t*)block, desc,
                      (unsigned char*)buf);
}
static void xp_ffi_unpack_block(const unsigned char* buf, const char* d,
                                uint64_t* block) {
    const char* parts[64];
    int n = xp_desc_parts(d + 1, parts, 64);
    int64_t off = 0;
    for (int i = 0; i < n; i++) {
        int64_t fa; int64_t fs = xp_ffi_field_size(parts[i], &fa);
        off = (off + fa - 1) / fa * fa;
        if (*parts[i] == 'F') {
            if (!block[i]) {
                const char* sub[64];
                int sn = xp_desc_parts(parts[i] + 1, sub, 64);
                block[i] = (uint64_t)(uintptr_t)
                    xprt_env_alloc(8 * (sn > 0 ? sn : 1));
            }
            xp_ffi_unpack_block(buf + off, parts[i],
                                (uint64_t*)(uintptr_t)block[i]);
        } else if (*parts[i] == 'd') {
            float fv; memcpy(&fv, buf + off, 4);
            double dv = (double)fv;
            memcpy(&block[i], &dv, 8);
        } else {
            uint64_t w = 0;
            memcpy(&w, buf + off, (size_t)fs);
            block[i] = w;
        }
        off += fs;
    }
}
void xprt_ffi_unpack(void* buf, const char* desc, void* block) {
    xp_ffi_unpack_block((const unsigned char*)buf, desc,
                        (uint64_t*)block);
}

void xprt_word_free(uint64_t w, const char* desc) {
    if (!desc || !*desc) return;
    xp_agg_free_word(w, desc);
}

/* ── Displaced-element freeing (see xprt.h) ─────────────────── */
void xprt_vec_set_free(XpVec* v, int64_t i, void* item, const char* desc) {
    if (!v || i < 0 || i >= v->len)
        xprt_panic(xprt_str_new("Vec.set: index out of range"));
    uint64_t old = v->data[i];
    v->data[i] = (uint64_t)(uintptr_t)item; /* store first: self-set safe */
    if (old != (uint64_t)(uintptr_t)item)
        xp_agg_free_word(old, desc);
}
void xprt_vec_clear_free(XpVec* v, const char* desc) {
    if (!v) return;
    for (int64_t i = 0; i < v->len; i++)
        xp_agg_free_word(v->data[i], desc);
    v->len = 0;
}
void xprt_hmap_set_free(XpHMap* m, uint64_t key, uint64_t val,
                        const char* kdesc, const char* vdesc) {
    if (!m) return;
    XpHTable* t = (XpHTable*)m;
    int64_t idx = xp_h_find(t, key);
    if (idx >= 0) {
        uint64_t old_val = t->e[idx].val;
        t->e[idx].val = val;        /* store first: self-set safe */
        if (old_val != val) xp_agg_free_word(old_val, vdesc);
        /* The stored key keeps its slot; the incoming duplicate
           key copy is displaced and freed. */
        if (t->e[idx].key != key) xp_agg_free_word(key, kdesc);
        return;
    }
    xp_h_put(t, key, val);
}
int xprt_hmap_remove_free(XpHMap* m, uint64_t key,
                          const char* kdesc, const char* vdesc) {
    if (!m) return 0;
    XpHTable* t = (XpHTable*)m;
    int64_t idx = xp_h_find(t, key);
    if (idx < 0) return 0;
    uint64_t old_key = t->e[idx].key;
    uint64_t old_val = t->e[idx].val;
    xp_h_remove_at(t, idx);
    xp_agg_free_word(old_val, vdesc);
    xp_agg_free_word(old_key, kdesc);
    return 1;
}
void xprt_hmap_clear_free(XpHMap* m, const char* kdesc, const char* vdesc) {
    if (!m) return;
    XpHTable* t = (XpHTable*)m;
    for (int64_t i = 0; i < t->elen; i++) {
        if (t->e[i].state != XP_H_FULL) continue;
        xp_agg_free_word(t->e[i].val, vdesc);
        xp_agg_free_word(t->e[i].key, kdesc);
    }
    xp_h_clear(t);
}
int xprt_hset_add_free(XpHSet* s, uint64_t elem, const char* desc) {
    if (!s) return 0;
    XpHTable* t = (XpHTable*)s;
    int64_t idx = xp_h_find(t, elem);
    if (idx >= 0) {
        /* Already present: the incoming copy is displaced. */
        if (t->e[idx].key != elem) xp_agg_free_word(elem, desc);
        return 0;
    }
    return xp_h_put(t, elem, 0);
}
int xprt_hset_remove_free(XpHSet* s, uint64_t elem, const char* desc) {
    if (!s) return 0;
    XpHTable* t = (XpHTable*)s;
    int64_t idx = xp_h_find(t, elem);
    if (idx < 0) return 0;
    uint64_t old = t->e[idx].key;
    xp_h_remove_at(t, idx);
    xp_agg_free_word(old, desc);
    return 1;
}
void xprt_hset_clear_free(XpHSet* s, const char* desc) {
    if (!s) return;
    XpHTable* t = (XpHTable*)s;
    for (int64_t i = 0; i < t->elen; i++)
        if (t->e[i].state == XP_H_FULL)
            xp_agg_free_word(t->e[i].key, desc);
    xp_h_clear(t);
}

// ─────────────────────────────────────────────────────────────
// XpMap (open-addressing hash map)
// ─────────────────────────────────────────────────────────────
typedef struct { char* key; void* val; } XpMapEntry;
typedef struct { XpMapEntry* entries; int64_t cap; int64_t len; } XpMapImpl;

static uint64_t fnv1a(const char* s) {
    uint64_t h = 14695981039346656037ULL;
    while (*s) { h ^= (uint8_t)*s++; h *= 1099511628211ULL; }
    return h;
}

XpMap xprt_map_new(void) {
    XpMapImpl* m = (XpMapImpl*)calloc(1, sizeof(XpMapImpl));
    m->cap = 16;
    m->entries = (XpMapEntry*)calloc((size_t)m->cap, sizeof(XpMapEntry));
    return m;
}
void xprt_map_set(XpMap mp, const char* key, void* val) {
    XpMapImpl* m = (XpMapImpl*)mp;
    int64_t idx = (int64_t)(fnv1a(key) % (uint64_t)m->cap);
    while (m->entries[idx].key && strcmp(m->entries[idx].key, key) != 0)
        idx = (idx + 1) % m->cap;
    if (!m->entries[idx].key) { m->entries[idx].key = strdup(key); m->len++; }
    m->entries[idx].val = val;
}
void* xprt_map_get(XpMap mp, const char* key) {
    XpMapImpl* m = (XpMapImpl*)mp;
    int64_t idx = (int64_t)(fnv1a(key) % (uint64_t)m->cap);
    while (m->entries[idx].key) {
        if (strcmp(m->entries[idx].key, key) == 0) return m->entries[idx].val;
        idx = (idx + 1) % m->cap;
    }
    return NULL;
}
int xprt_map_has(XpMap mp, const char* key) { return xprt_map_get(mp, key) != NULL; }
void xprt_map_free(XpMap mp) {
    XpMapImpl* m = (XpMapImpl*)mp;
    for (int64_t i = 0; i < m->cap; i++) if (m->entries[i].key) free(m->entries[i].key);
    free(m->entries); free(m);
}

// ─────────────────────────────────────────────────────────────
// proc / env / bypass / chronos / math
// ─────────────────────────────────────────────────────────────
XpStr* xprt_proc(const char* cmd) {
#ifdef __wasi__
    (void)cmd; return xprt_str_new(""); /* no subprocess in the WASI sandbox */
#else
    if (!cmd) return xprt_str_new("");
    FILE* fp = popen(cmd, "r");
    if (!fp) return xprt_str_new("");
    XpStr* result = xprt_str_new("");
    char buf[256];
    while (fgets(buf, sizeof(buf), fp)) {
        XpStr* line = xprt_str_new(buf);
        XpStr* combined = xprt_str_concat(result, line);
        xprt_str_free(result);
        xprt_str_free(line);
        result = combined;
    }
    pclose(fp);
    // strip trailing newline
    if (result->len > 0 && result->data[result->len-1] == '\n')
        result->data[--result->len] = '\0';
    return result;
#endif
}

XpStr* xprt_env_get(const char* key) {
    const char* v = getenv(key);
    return xprt_str_new(v ? v : "");
}

void xprt_bypass(const char* cmd) {
#ifdef __wasi__
    (void)cmd; /* no subprocess in the WASI sandbox */
#else
    if (cmd) system(cmd);
#endif
}

void xprt_chronos(int64_t ms) {
    xprt_sleep_ms(ms);
}

int64_t xprt_min_i64(int64_t a, int64_t b)             { return a < b ? a : b; }
int64_t xprt_max_i64(int64_t a, int64_t b)             { return a > b ? a : b; }
int64_t xprt_clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    return v < lo ? lo : (v > hi ? hi : v);
}
double xprt_pow(double b, double e) { return pow(b, e); }

void xprt_gc_collect(void) { /* arena GC — Phase 8 */ }

// ─────────────────────────────────────────────────────────────
// IO helpers (io stdlib)
// ─────────────────────────────────────────────────────────────
#include <sys/stat.h>
#ifndef _WIN32
#include <dirent.h>
#endif
#include <errno.h>
#include <limits.h>

XpStr* xprt_io_read(const char* path) {
    FILE* f = fopen(path, "rb");
    if (!f) return xprt_str_new("");
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    XpStr* s = xpstr_alloc(sz);
    if (sz > 0) { fread(s->data, 1, (size_t)sz, f); s->len = sz; s->data[sz] = '\0'; }
    fclose(f);
    return s;
}

int xprt_io_write(const char* path, const char* content) {
    FILE* f = fopen(path, "wb");
    if (!f) return 0;
    fputs(content, f);
    fclose(f);
    return 1;
}

int xprt_io_append(const char* path, const char* content) {
    FILE* f = fopen(path, "ab");
    if (!f) return 0;
    fputs(content, f);
    fclose(f);
    return 1;
}

int xprt_io_exists(const char* path) {
    struct stat st; return stat(path, &st) == 0;
}

int xprt_io_is_file(const char* path) {
    struct stat st; return stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

int xprt_io_is_dir(const char* path) {
    struct stat st; return stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

int64_t xprt_io_size(const char* path) {
    struct stat st; return (stat(path, &st) == 0) ? (int64_t)st.st_size : -1;
}

int xprt_io_mkdir(const char* path) {
#ifdef _WIN32
    return _mkdir(path) == 0 || errno == EEXIST;
#else
    return mkdir(path, 0755) == 0 || errno == EEXIST;
#endif
}

XpStr* xprt_io_list_dir(const char* path) {
#ifdef _WIN32
    char pat[4096]; snprintf(pat, sizeof(pat), "%s\\*", path);
    WIN32_FIND_DATAA fd; HANDLE h = FindFirstFileA(pat, &fd);
    if (h == INVALID_HANDLE_VALUE) return xprt_str_new("");
    XpStr* result = xprt_str_new("");
    do {
        if (strcmp(fd.cFileName,".")==0 || strcmp(fd.cFileName,"..")==0) continue;
        XpStr* name = xprt_str_new(fd.cFileName);
        XpStr* nl   = xprt_str_new("\n");
        XpStr* tmp  = xprt_str_concat(result, name);
        XpStr* tmp2 = xprt_str_concat(tmp, nl);
        xprt_str_free(result); xprt_str_free(name); xprt_str_free(nl); xprt_str_free(tmp);
        result = tmp2;
    } while (FindNextFileA(h, &fd));
    FindClose(h);
    return result;
#else
    DIR* d = opendir(path);
    if (!d) return xprt_str_new("");
    XpStr* result = xprt_str_new("");
    struct dirent* e;
    while ((e = readdir(d)) != NULL) {
        if (strcmp(e->d_name,".")==0 || strcmp(e->d_name,"..")==0) continue;
        XpStr* name = xprt_str_new(e->d_name);
        XpStr* nl   = xprt_str_new("\n");
        XpStr* tmp  = xprt_str_concat(result, name);
        XpStr* tmp2 = xprt_str_concat(tmp, nl);
        xprt_str_free(result); xprt_str_free(name); xprt_str_free(nl); xprt_str_free(tmp);
        result = tmp2;
    }
    closedir(d);
    return result;
#endif
}

XpStr* xprt_path_join(const char* a, const char* b) {
    XpStr* sa = xprt_str_new(a);
    if (sa->len > 0 && sa->data[sa->len-1] != '/' && sa->data[sa->len-1] != '\\') {
        XpStr* sep = xprt_str_new("/");
        XpStr* tmp = xprt_str_concat(sa, sep);
        xprt_str_free(sa); xprt_str_free(sep); sa = tmp;
    }
    XpStr* sb = xprt_str_new(b);
    XpStr* r  = xprt_str_concat(sa, sb);
    xprt_str_free(sa); xprt_str_free(sb);
    return r;
}

XpStr* xprt_path_basename(const char* p) {
    const char* last = p;
    for (const char* c = p; *c; c++)
        if (*c == '/' || *c == '\\') last = c + 1;
    return xprt_str_new(last);
}

XpStr* xprt_path_dirname(const char* p) {
    size_t n = strlen(p);
    while (n > 0 && p[n-1] != '/' && p[n-1] != '\\') n--;
    if (n == 0) return xprt_str_new(".");
    XpStr* s = xpstr_alloc((int64_t)n);
    memcpy(s->data, p, n); s->data[n] = '\0'; s->len = (int64_t)n;
    return s;
}

XpStr* xprt_path_extension(const char* p) {
    const char* dot = NULL;
    for (const char* c = p; *c; c++) if (*c == '.') dot = c;
    return xprt_str_new(dot ? dot : "");
}

// ─────────────────────────────────────────────────────────────
// String helpers (string stdlib)
// ─────────────────────────────────────────────────────────────
XpStr* xprt_str_repeat(XpStr* s, int64_t n) {
    if (!s || n <= 0) return xprt_str_new("");
    XpStr* result = xpstr_alloc(s->len * n);
    for (int64_t i = 0; i < n; i++) {
        memcpy(result->data + i * s->len, s->data, (size_t)s->len);
    }
    result->len = s->len * n;
    result->data[result->len] = '\0';
    return result;
}

XpStr* xprt_str_reverse_fn(XpStr* s) {
    if (!s) return xprt_str_new("");
    XpStr* r = xprt_str_new(s->data);
    for (int64_t i = 0, j = r->len-1; i < j; i++, j--) {
        char tmp = r->data[i]; r->data[i] = r->data[j]; r->data[j] = tmp;
    }
    return r;
}

XpStr* xprt_str_pad_left(XpStr* s, int64_t width, char ch) {
    if (!s || s->len >= width) return s ? xprt_str_new(s->data) : xprt_str_new("");
    int64_t pad = width - s->len;
    XpStr* r = xpstr_alloc(width);
    memset(r->data, ch, (size_t)pad);
    memcpy(r->data + pad, s->data, (size_t)s->len + 1);
    r->len = width;
    return r;
}

XpStr* xprt_str_pad_right(XpStr* s, int64_t width, char ch) {
    if (!s || s->len >= width) return s ? xprt_str_new(s->data) : xprt_str_new("");
    XpStr* r = xpstr_alloc(width);
    memcpy(r->data, s->data, (size_t)s->len);
    memset(r->data + s->len, ch, (size_t)(width - s->len));
    r->len = width;
    r->data[r->len] = '\0';
    return r;
}

XpStr* xprt_str_center(XpStr* s, int64_t width, char ch) {
    if (!s || s->len >= width) return s ? xprt_str_new(s->data) : xprt_str_new("");
    int64_t pad_total = width - s->len;
    int64_t pad_left  = pad_total / 2;
    int64_t pad_right = pad_total - pad_left;
    XpStr* r = xpstr_alloc(width);
    memset(r->data, ch, (size_t)pad_left);
    memcpy(r->data + pad_left, s->data, (size_t)s->len);
    memset(r->data + pad_left + s->len, ch, (size_t)pad_right);
    r->len = width;
    r->data[r->len] = '\0';
    return r;
}

int64_t xprt_str_find(XpStr* s, XpStr* sub) {
    if (!s || !sub) return -1;
    const char* p = strstr(s->data, sub->data);
    return p ? (int64_t)(p - s->data) : -1;
}

XpStr* xprt_str_split(XpStr* s, XpStr* delim) {
    if (!s || !delim) return xprt_str_new("");
    XpStr* result = xprt_str_new("");
    const char* src = s->data;
    const char* found;
    while ((found = strstr(src, delim->data)) != NULL) {
        int64_t n = (int64_t)(found - src);
        XpStr* part = xpstr_alloc(n);
        memcpy(part->data, src, (size_t)n);
        part->data[n] = '\0'; part->len = n;
        XpStr* nl = xprt_str_new("\n");
        XpStr* t1 = xprt_str_concat(result, part);
        XpStr* t2 = xprt_str_concat(t1, nl);
        xprt_str_free(result); xprt_str_free(part); xprt_str_free(nl); xprt_str_free(t1);
        result = t2;
        src = found + delim->len;
    }
    XpStr* tail = xprt_str_new(src);
    XpStr* r = xprt_str_concat(result, tail);
    xprt_str_free(result); xprt_str_free(tail);
    return r;
}

// ─────────────────────────────────────────────────────────────
// OS helpers (os stdlib)
// ─────────────────────────────────────────────────────────────
#include <time.h>

XpStr* xprt_os_platform(void) {
#if defined(__ANDROID__)
    return xprt_str_new("android");
#elif defined(__APPLE__) && defined(TARGET_OS_IPHONE)
    return xprt_str_new("ios");
#elif defined(__APPLE__)
    return xprt_str_new("macos");
#elif defined(_WIN32)
    return xprt_str_new("windows");
#elif defined(__CHERI__)
    return xprt_str_new("cheribsd");
#elif defined(__FreeBSD__)
    return xprt_str_new("freebsd");
#elif defined(__OpenBSD__)
    return xprt_str_new("openbsd");
#elif defined(__NetBSD__)
    return xprt_str_new("netbsd");
#elif defined(__DragonFly__)
    return xprt_str_new("dragonflybsd");
#elif defined(__EMSCRIPTEN__)
    return xprt_str_new("web");
#else
    return xprt_str_new("linux");
#endif
}

XpStr* xprt_os_arch(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return xprt_str_new("arm64");
#elif defined(__x86_64__) || defined(_M_X64)
    return xprt_str_new("x86_64");
#elif defined(__wasm__)
    return xprt_str_new("wasm32");
#elif defined(__riscv)
    return xprt_str_new("riscv64");
#else
    return xprt_str_new("unknown");
#endif
}

int64_t xprt_os_time_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    return (int64_t)ts.tv_sec * 1000 + (int64_t)ts.tv_nsec / 1000000;
}

XpStr* xprt_os_date(void) {
    time_t t = time(NULL);
    struct tm* tm = localtime(&t);
    char buf[32];
    strftime(buf, sizeof(buf), "%Y-%m-%d", tm);
    return xprt_str_new(buf);
}

XpStr* xprt_os_time_str(void) {
    time_t t = time(NULL);
    struct tm* tm = localtime(&t);
    char buf[32];
    strftime(buf, sizeof(buf), "%H:%M:%S", tm);
    return xprt_str_new(buf);
}

XpStr* xprt_os_datetime(void) {
    time_t t = time(NULL);
    struct tm* tm = localtime(&t);
    char buf[32];
    strftime(buf, sizeof(buf), "%Y-%m-%d %H:%M:%S", tm);
    return xprt_str_new(buf);
}

// ─────────────────────────────────────────────────────────────
// Math helpers
// ─────────────────────────────────────────────────────────────
double xprt_lerp(double a, double b, double t) { return a + t * (b - a); }
double xprt_smoothstep(double e0, double e1, double x) {
    double t = xprt_clamp_i64((int64_t)((x-e0)/(e1-e0)), 0, 1);
    double tf = (double)t;
    return tf * tf * (3.0 - 2.0 * tf);
}
double xprt_map_range(double v, double in_lo, double in_hi, double out_lo, double out_hi) {
    return out_lo + (v - in_lo) * (out_hi - out_lo) / (in_hi - in_lo);
}
double xprt_to_rad(double deg) { return deg * 3.14159265358979323846 / 180.0; }
double xprt_to_deg(double rad) { return rad * 180.0 / 3.14159265358979323846; }
double xprt_sign(double x)     { return (x > 0) - (x < 0); }
double xprt_fract(double x)    { return x - floor(x); }

// ─────────────────────────────────────────────────────────────
// Console helpers
// ─────────────────────────────────────────────────────────────
void xprt_print(const char* msg)   { fputs(msg, stdout); fflush(stdout); }
void xprt_println(const char* msg) { puts(msg); }
void xprt_eprint(const char* msg)  { fputs(msg, stderr); fflush(stderr); }
void xprt_eprintln(const char* msg){ fputs(msg, stderr); fputc('\n', stderr); fflush(stderr); }
XpStr* xprt_input(const char* prompt) {
    if (prompt && *prompt) { fputs(prompt, stdout); fflush(stdout); }
    return xprt_scan_str();
}

_Noreturn void xprt_panic(XpStr* msg) {
    fprintf(stderr, "panic: %s\n", msg && msg->data ? msg->data : "");
    fflush(stderr);
    exit(101);
}

// ─────────────────────────────────────────────────────────────
// FS / SYS primitives for the io and os stdlib modules.
// These are the ONLY native code behind library/io/io.xh and
// library/os/os.xh; everything composable is written in XPhage
// on top of them.
//
// Contract (identical for every backend, via extern "C"):
//   * Fallible operations return an int64 status: 0 on success,
//     otherwise an IoError kind code (see io.xh):
//       1 NotFound  2 PermissionDenied  3 AlreadyExists
//       4 IsDirectory  5 NotDirectory  6 NotEmpty
//       7 InvalidInput  8 Other
//   * String results are written to a single scratch slot and
//     read back with xprt_fs_result(). The slot is consumed
//     immediately by the XPhage wrapper (it copies into an
//     XPhage str at the call site), so no state is observable
//     across calls. Thread-local scratch: each task (OS thread) has
//     its own slot, so concurrent io/net/crypt calls are safe.
//   * xprt_fs_errmsg() returns the libc message (strerror) for
//     the most recent failed fs/sys call, "" if none.
// ─────────────────────────────────────────────────────────────
#include <sys/stat.h>
#include <sys/types.h>
#if !defined(_WIN32) && !defined(__wasi__)
#include <sys/wait.h>
#include <pwd.h>
#endif
#ifndef _WIN32
#include <dirent.h>
#endif
#include <fcntl.h>
#include <errno.h>
#if !defined(_WIN32) && !defined(__wasi__)
#include <sys/file.h>  /* flock(2), filelock module */
#endif
#ifdef _WIN32
#include <sys/utime.h>  /* _utime, for xprt_fs_set_mtime_ms */
#endif

static XP_TLS char*   xp_result_buf = NULL;
static XP_TLS size_t  xp_result_cap = 0;
static XP_TLS size_t  xp_result_len = 0;
static XP_TLS char    xp_errmsg_buf[256] = "";
static XP_TLS int64_t xp_last_kind = 0;

static void xp_result_setn(const char* s, size_t n) {
    if (xp_result_cap < n + 1) {
        size_t cap = n + 64;
        char* nb = (char*)realloc(xp_result_buf, cap);
        if (!nb) { xp_result_buf = NULL; xp_result_cap = 0; return; }
        xp_result_buf = nb; xp_result_cap = cap;
    }
    memcpy(xp_result_buf, s, n);
    xp_result_buf[n] = '\0';
    xp_result_len = n;
}
static void xp_result_set(const char* s) { xp_result_setn(s ? s : "", s ? strlen(s) : 0); }

static int64_t xp_kind_from_errno(int e) {
    switch (e) {
        case ENOENT:  return 1;
        case EACCES: case EPERM: return 2;
        case EEXIST:  return 3;
        case EISDIR:  return 4;
        case ENOTDIR: return 5;
        case ENOTEMPTY: return 6;
        case EINVAL: case ENAMETOOLONG: return 7;
        /* Network kinds (9-12), used by the xprt_net_* primitives
         * below; the errnos do not arise on the fs paths. EAGAIN /
         * EWOULDBLOCK is what a socket recv/send reports when its
         * SO_RCVTIMEO / SO_SNDTIMEO expires. */
        case ECONNREFUSED: return 9;
        case ETIMEDOUT: case EAGAIN:
#if defined(EWOULDBLOCK) && EWOULDBLOCK != EAGAIN
        case EWOULDBLOCK:
#endif
            return 10;
        case ECONNRESET: case EPIPE: case ECONNABORTED: return 12;
        default:      return 8;
    }
}
static int64_t xp_fail(void) {
    int e = errno;
    const char* m = strerror(e);
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "%s", m ? m : "unknown error");
    xp_last_kind = xp_kind_from_errno(e);
    return xp_last_kind;
}
int64_t xprt_fs_last_kind(void) { return xp_last_kind; }

const char* xprt_fs_result(void) { return xp_result_buf ? xp_result_buf : ""; }
/* Binary-safe readback of the result slot: its true byte length
 * (the slot may hold embedded NUL bytes, which the C-string
 * readback above cannot carry) and individual bytes. The net
 * module reconstructs the exact bytes from these. */
int64_t xprt_fs_result_len(void) { return (int64_t)xp_result_len; }
int64_t xprt_fs_result_byte(int64_t i) {
    if (!xp_result_buf || i < 0 || (size_t)i >= xp_result_len) return -1;
    return (int64_t)(unsigned char)xp_result_buf[i];
}
/* One non-zero byte as a 1-char C string (thread-local buffer,
 * copied by the caller immediately). Byte 0 cannot cross as a
 * C string; callers construct it from a NUL char instead. */
const char* xprt_byte_str(int64_t v) {
    static XP_TLS char buf[2];
    buf[0] = (char)(v & 0xff);
    buf[1] = '\0';
    return buf;
}
const char* xprt_fs_errmsg(void) { return xp_errmsg_buf; }

int64_t xprt_fs_read(const char* path) {
    /* NetBSD happily fread()s a directory (raw dir entries);
     * reading a directory is an error on every platform. */
    struct stat st;
    if (stat(path, &st) == 0 && S_ISDIR(st.st_mode)) {
        errno = EISDIR;
        return xp_fail();
    }
    FILE* f = fopen(path, "rb");
    if (!f) return xp_fail();
    size_t cap = 65536, len = 0;
    char* buf = (char*)malloc(cap);
    if (!buf) { fclose(f); errno = ENOMEM; return xp_fail(); }
    for (;;) {
        if (len == cap) { cap *= 2; char* nb = (char*)realloc(buf, cap); if (!nb) { free(buf); fclose(f); errno = ENOMEM; return xp_fail(); } buf = nb; }
        size_t r = fread(buf + len, 1, cap - len, f);
        len += r;
        if (r == 0) break;
    }
    int bad = ferror(f);
    int saved_errno = errno;
    fclose(f);
    if (bad) { free(buf); errno = saved_errno ? saved_errno : EIO; return xp_fail(); }
    xp_result_setn(buf, len);
    free(buf);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* Returns bytes written (>= 0) on success, or -kind on failure. */
static int64_t xp_fs_write_mode_len(const char* path, const char* content, size_t n, const char* mode) {
    FILE* f = fopen(path, mode);
    if (!f) return -xp_fail();
    size_t w = n ? fwrite(content, 1, n, f) : 0;
    int bad = (w != n);
    if (fclose(f) != 0) bad = 1;
    if (bad) { if (errno == 0) errno = EIO; return -xp_fail(); }
    xp_errmsg_buf[0] = '\0';
    return (int64_t)n;
}
int64_t xprt_fs_write(const char* path, const char* content) {
    return xp_fs_write_mode_len(path, content, content ? strlen(content) : 0, "wb");
}
int64_t xprt_fs_write_len(const char* path, const char* content, int64_t len) {
    return xp_fs_write_mode_len(path, content, len > 0 ? (size_t)len : 0, "wb");
}
int64_t xprt_fs_append(const char* path, const char* content) {
    return xp_fs_write_mode_len(path, content, content ? strlen(content) : 0, "ab");
}
int64_t xprt_fs_append_len(const char* path, const char* content, int64_t len) {
    return xp_fs_write_mode_len(path, content, len > 0 ? (size_t)len : 0, "ab");
}

int64_t xprt_fs_remove(const char* path) {
    if (remove(path) != 0) return xp_fail();
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_fs_mkdir(const char* path) {
#ifdef _WIN32
    int r = _mkdir(path);
#else
    int r = mkdir(path, 0755);
#endif
    if (r != 0) return xp_fail();
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_fs_mkdir_all(const char* path) {
    if (!path || !*path) { errno = EINVAL; return xp_fail(); }
    char tmp[4096];
    size_t n = strlen(path);
    if (n >= sizeof(tmp)) { errno = ENAMETOOLONG; return xp_fail(); }
    memcpy(tmp, path, n + 1);
    for (size_t i = 1; i <= n; i++) {
        if (tmp[i] == '/' || tmp[i] == '\0') {
            char save = tmp[i]; tmp[i] = '\0';
#ifdef _WIN32
            int r = _mkdir(tmp);
#else
            int r = mkdir(tmp, 0755);
#endif
            if (r != 0 && errno != EEXIST) { tmp[i] = save; return xp_fail(); }
            tmp[i] = save;
        }
    }
    struct stat st;
    if (stat(path, &st) != 0) return xp_fail();
    if (!S_ISDIR(st.st_mode)) { errno = ENOTDIR; return xp_fail(); }
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_fs_copy(const char* src, const char* dst) {
    FILE* in = fopen(src, "rb");
    if (!in) return -xp_fail();
    struct stat st;
    if (stat(src, &st) == 0 && S_ISDIR(st.st_mode)) { fclose(in); errno = EISDIR; return -xp_fail(); }
    FILE* out = fopen(dst, "wb");
    if (!out) { int64_t k = -xp_fail(); fclose(in); return k; }
    char buf[65536]; size_t r; int64_t total = 0; int bad = 0;
    while ((r = fread(buf, 1, sizeof(buf), in)) > 0) {
        if (fwrite(buf, 1, r, out) != r) { bad = 1; break; }
        total += (int64_t)r;
    }
    if (ferror(in)) bad = 1;
    fclose(in);
    if (fclose(out) != 0) bad = 1;
    if (bad) { if (errno == 0) errno = EIO; return -xp_fail(); }
    xp_errmsg_buf[0] = '\0';
    return total;
}

int64_t xprt_fs_rename(const char* src, const char* dst) {
    if (rename(src, dst) != 0) return xp_fail();
    xp_errmsg_buf[0] = '\0';
    return 0;
}

static int xp_cmp_str(const void* a, const void* b) {
    return strcmp(*(const char* const*)a, *(const char* const*)b);
}
int64_t xprt_fs_list(const char* path) {
    char** names = NULL; size_t cnt = 0, cap = 0;
#ifdef _WIN32
    char pat[4096]; snprintf(pat, sizeof(pat), "%s\\*", path);
    WIN32_FIND_DATAA fd; HANDLE h = FindFirstFileA(pat, &fd);
    if (h == INVALID_HANDLE_VALUE) { errno = ENOENT; return xp_fail(); }
    do {
        if (strcmp(fd.cFileName, ".") == 0 || strcmp(fd.cFileName, "..") == 0) continue;
        if (cnt == cap) { cap = cap ? cap * 2 : 32; names = (char**)realloc(names, cap * sizeof(char*)); }
        names[cnt++] = strdup(fd.cFileName);
    } while (FindNextFileA(h, &fd));
    FindClose(h);
#else
    DIR* d = opendir(path);
    if (!d) return xp_fail();
    struct dirent* e;
    while ((e = readdir(d)) != NULL) {
        if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
        if (cnt == cap) { cap = cap ? cap * 2 : 32; names = (char**)realloc(names, cap * sizeof(char*)); }
        names[cnt++] = strdup(e->d_name);
    }
    closedir(d);
#endif
    if (cnt > 1) qsort(names, cnt, sizeof(char*), xp_cmp_str);
    size_t total = 0;
    for (size_t i = 0; i < cnt; i++) total += strlen(names[i]) + 1;
    char* joined = (char*)malloc(total + 1);
    size_t off = 0;
    for (size_t i = 0; i < cnt; i++) {
        size_t ln = strlen(names[i]);
        memcpy(joined + off, names[i], ln); off += ln;
        if (i + 1 < cnt) joined[off++] = '\n';
        free(names[i]);
    }
    joined[off] = '\0';
    free(names);
    xp_result_set(joined);
    free(joined);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_fs_size(const char* path) {
    struct stat st;
    if (stat(path, &st) != 0) { xp_fail(); return -1; }
    xp_errmsg_buf[0] = '\0';
    return (int64_t)st.st_size;
}
int64_t xprt_fs_exists(const char* path)  { struct stat st; return stat(path, &st) == 0 ? 1 : 0; }
int64_t xprt_fs_is_dir(const char* path)  { struct stat st; return (stat(path, &st) == 0 && S_ISDIR(st.st_mode)) ? 1 : 0; }
int64_t xprt_fs_is_file(const char* path) { struct stat st; return (stat(path, &st) == 0 && S_ISREG(st.st_mode)) ? 1 : 0; }

/* Modification time, ms since the Unix epoch (follows symlinks,
 * like stat). -1 on failure with the kind in xprt_fs_last_kind(),
 * the xprt_fs_size convention. The self-hosted driver's
 * incremental-rebuild / cache-invalidation primitive. */
int64_t xprt_fs_mtime_ms(const char* path) {
    struct stat st;
    if (stat(path, &st) != 0) { xp_fail(); return -1; }
    xp_errmsg_buf[0] = '\0';
#if defined(_WIN32)
    return (int64_t)st.st_mtime * 1000;
#elif defined(__APPLE__) || defined(__FreeBSD__) || defined(__NetBSD__) || \
      defined(__OpenBSD__) || defined(__DragonFly__)
    return (int64_t)st.st_mtimespec.tv_sec * 1000
         + (int64_t)(st.st_mtimespec.tv_nsec / 1000000);
#else
    return (int64_t)st.st_mtim.tv_sec * 1000
         + (int64_t)(st.st_mtim.tv_nsec / 1000000);
#endif
}
/* The path itself (not its target) is a symbolic link. */
int64_t xprt_fs_is_symlink(const char* path) {
#ifdef _WIN32
    DWORD a = GetFileAttributesA(path);
    return (a != INVALID_FILE_ATTRIBUTES
            && (a & FILE_ATTRIBUTE_REPARSE_POINT)) ? 1 : 0;
#else
    struct stat st;
    return (lstat(path, &st) == 0 && S_ISLNK(st.st_mode)) ? 1 : 0;
#endif
}
/* Executable by this process: access(X_OK) on POSIX. Windows has
 * no execute bit; there a regular file whose name ends in a
 * runnable extension (.exe/.bat/.cmd/.com, any case) counts. */
int64_t xprt_fs_is_executable(const char* path) {
#ifdef _WIN32
    struct stat st;
    if (stat(path, &st) != 0 || !S_ISREG(st.st_mode)) return 0;
    size_t n = strlen(path);
    if (n < 4) return 0;
    const char* ext = path + n - 4;
    return (_stricmp(ext, ".exe") == 0 || _stricmp(ext, ".bat") == 0
            || _stricmp(ext, ".cmd") == 0 || _stricmp(ext, ".com") == 0) ? 1 : 0;
#else
    /* access(X_OK) alone reports true for a plain file when the
     * process runs as root (DragonFly CI VM); require a regular
     * file with at least one execute bit as well. */
    struct stat st;
    if (stat(path, &st) != 0 || !S_ISREG(st.st_mode)) return 0;
    if ((st.st_mode & 0111) == 0) return 0;
    return access(path, X_OK) == 0 ? 1 : 0;
#endif
}
/* Canonical absolute path: every symlink resolved, "." and ".."
 * folded. Status + result slot; a path that does not exist is an
 * error (not_found), never a lexical guess. */
int64_t xprt_fs_canonical(const char* path) {
#ifdef _WIN32
    struct stat st;
    if (stat(path, &st) != 0) return xp_fail();
    char buf[4096];
    if (!_fullpath(buf, path, sizeof(buf))) { errno = EINVAL; return xp_fail(); }
    xp_result_set(buf);
    xp_errmsg_buf[0] = '\0';
    return 0;
#else
    /* Fixed buffer: realpath(path, NULL) is a GNU/BSD extension
     * not supported by every libc (DragonFly). */
    char buf[4096];
    if (!realpath(path, buf)) return xp_fail();
    xp_result_set(buf);
    xp_errmsg_buf[0] = '\0';
    return 0;
#endif
}

/* Stamp the modification time (ms since the Unix epoch, >= 0),
 * following symlinks like xprt_fs_mtime_ms reads. POSIX preserves
 * the access time exactly (stat + utimensat); Windows _utime
 * sets both times at one-second resolution. Negative ms is
 * invalid_input: the getter's failure sentinel is -1, so a
 * pre-epoch stamp could not be read back. */
int64_t xprt_fs_set_mtime_ms(const char* path, int64_t ms) {
    if (ms < 0) { errno = EINVAL; return xp_fail(); }
#ifdef _WIN32
    struct _utimbuf tb;
    tb.actime = tb.modtime = (time_t)(ms / 1000);
    if (_utime(path, &tb) != 0) return xp_fail();
#else
    struct stat st;
    if (stat(path, &st) != 0) return xp_fail();
    struct timespec ts[2];
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__NetBSD__) || \
    defined(__OpenBSD__) || defined(__DragonFly__)
    ts[0] = st.st_atimespec;
#else
    ts[0] = st.st_atim;
#endif
    ts[1].tv_sec = (time_t)(ms / 1000);
    ts[1].tv_nsec = (long)((ms % 1000) * 1000000);
    if (utimensat(AT_FDCWD, path, ts, 0) != 0) return xp_fail();
#endif
    xp_errmsg_buf[0] = '\0';
    return 0;
}
/* Permission bits: the POSIX mode's low twelve bits (07777),
 * following symlinks. -1 on failure with the kind in
 * xprt_fs_last_kind(), the xprt_fs_size convention. Windows has
 * no POSIX mode: 0444 for a read-only file, 0666 otherwise. */
int64_t xprt_fs_permissions(const char* path) {
    struct stat st;
    if (stat(path, &st) != 0) { xp_fail(); return -1; }
    xp_errmsg_buf[0] = '\0';
#ifdef _WIN32
    return (st.st_mode & _S_IWRITE) ? 0666 : 0444;
#else
    return (int64_t)(st.st_mode & 07777);
#endif
}
/* Replace the permission bits. A mode outside 0..07777 is
 * invalid_input, never masked. Windows honours only the
 * owner-write bit (clear = read-only) via _chmod. */
int64_t xprt_fs_set_permissions(const char* path, int64_t mode) {
    if (mode < 0 || mode > 07777) { errno = EINVAL; return xp_fail(); }
#ifdef _WIN32
    int m = (mode & 0200) ? (_S_IREAD | _S_IWRITE) : _S_IREAD;
    if (_chmod(path, m) != 0) return xp_fail();
#else
    if (chmod(path, (mode_t)mode) != 0) return xp_fail();
#endif
    xp_errmsg_buf[0] = '\0';
    return 0;
}
/* The target a symlink points at, exactly as stored (relative
 * stays relative, broken links read back fine). Status + result
 * slot. A non-link is invalid_input (readlink's EINVAL), a
 * missing path not_found. Windows: not implemented -- reading a
 * reparse point's stored target needs FSCTL_GET_REPARSE_POINT
 * parsing; report Err(other) honestly instead of returning the
 * resolved path, which would be a different value. */
int64_t xprt_fs_read_link(const char* path) {
#ifdef _WIN32
    (void)path;
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
             "io_read_link: not supported on Windows");
    xp_last_kind = 8;
    return 8;
#else
    size_t cap = 256;
    for (;;) {
        char* buf = (char*)malloc(cap);
        if (!buf) { errno = ENOMEM; return xp_fail(); }
        ssize_t n = readlink(path, buf, cap);
        if (n < 0) { int64_t k = xp_fail(); free(buf); return k; }
        if ((size_t)n < cap) {
            xp_result_setn(buf, (size_t)n);
            free(buf);
            xp_errmsg_buf[0] = '\0';
            return 0;
        }
        free(buf);
        cap *= 2;
    }
#endif
}
/* Create a symlink at link_path pointing at target, stored as
 * given; the target need not exist. Windows uses
 * CreateSymbolicLink (Developer Mode or elevation required);
 * the directory flag is detected from the target as spelled. */
int64_t xprt_fs_create_symlink(const char* target, const char* link_path) {
    if (!target || !*target || !link_path || !*link_path) {
        errno = EINVAL;
        return xp_fail();
    }
#ifdef _WIN32
#ifndef SYMBOLIC_LINK_FLAG_ALLOW_UNPRIVILEGED_CREATE
#define SYMBOLIC_LINK_FLAG_ALLOW_UNPRIVILEGED_CREATE 0x2
#endif
    DWORD flags = SYMBOLIC_LINK_FLAG_ALLOW_UNPRIVILEGED_CREATE;
    struct stat st;
    if (stat(target, &st) == 0 && S_ISDIR(st.st_mode))
        flags |= SYMBOLIC_LINK_FLAG_DIRECTORY;
    if (!CreateSymbolicLinkA(link_path, target, flags)) {
        DWORD e = GetLastError();
        if (e == ERROR_FILE_EXISTS || e == ERROR_ALREADY_EXISTS) errno = EEXIST;
        else if (e == ERROR_FILE_NOT_FOUND || e == ERROR_PATH_NOT_FOUND) errno = ENOENT;
        else if (e == ERROR_PRIVILEGE_NOT_HELD || e == ERROR_ACCESS_DENIED) errno = EPERM;
        else errno = EIO;
        return xp_fail();
    }
#else
    if (symlink(target, link_path) != 0) return xp_fail();
#endif
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_fs_temp_file(void) {
    const char* dir = getenv("TMPDIR");
#ifdef _WIN32
    if (!dir || !*dir) dir = getenv("TEMP");
    if (!dir || !*dir) dir = ".";
#else
    if (!dir || !*dir) dir = "/tmp";
#endif
    for (int i = 0; i < 1000; i++) {
        char path[4096];
        snprintf(path, sizeof(path), "%s/xphage_%ld_%d.tmp", dir, (long)getpid(), i);
        int fd = open(path, O_WRONLY | O_CREAT | O_EXCL, 0600);
        if (fd >= 0) { close(fd); xp_result_set(path); xp_errmsg_buf[0] = '\0'; return 0; }
        if (errno != EEXIST) return xp_fail();
    }
    errno = EEXIST;
    return xp_fail();
}

/* ── sys ─────────────────────────────────────────────────── */
int64_t xprt_sys_cwd(void) {
    char buf[4096];
    if (!getcwd(buf, sizeof(buf))) return xp_fail();
    xp_result_set(buf);
    xp_errmsg_buf[0] = '\0';
    return 0;
}
int64_t xprt_sys_chdir(const char* path) {
    if (chdir(path) != 0) return xp_fail();
    xp_errmsg_buf[0] = '\0';
    return 0;
}
int64_t xprt_sys_env_get(const char* key) {
    const char* v = getenv(key);
    if (!v) { xp_result_set(""); return 1; }
    xp_result_set(v);
    return 0;
}
int64_t xprt_sys_env_set(const char* key, const char* val) {
    if (!key || !*key || strchr(key, '=')) { errno = EINVAL; return xp_fail(); }
#ifdef _WIN32
    if (_putenv_s(key, val ? val : "") != 0) return xp_fail();
#else
    if (setenv(key, val ? val : "", 1) != 0) return xp_fail();
#endif
    xp_errmsg_buf[0] = '\0';
    return 0;
}
/* Remove a variable from this process's environment (children
 * spawned afterwards do not inherit it). Removing a variable
 * that is not set is Ok -- idempotent, the Rust remove_var model,
 * not Python's KeyError. A malformed key is invalid_input. */
int64_t xprt_sys_env_remove(const char* key) {
    if (!key || !*key || strchr(key, '=')) { errno = EINVAL; return xp_fail(); }
#ifdef _WIN32
    if (_putenv_s(key, "") != 0) return xp_fail();
#else
    if (unsetenv(key) != 0) return xp_fail();
#endif
    xp_errmsg_buf[0] = '\0';
    return 0;
}
/* Snapshot of the whole environment for os_env_all: copies every
 * KEY=value pair into thread-local storage (sorted by key, first
 * occurrence winning a duplicated key, matching getenv), then
 * the XPhage wrapper reads pairs back by index. A snapshot --
 * not live environ indexing -- so a set/remove during readback
 * cannot shift entries under the caller. Returns the pair count.
 * Windows: GetEnvironmentStrings block, hidden per-drive entries
 * (key starting with '=') skipped. */
static XP_TLS char** xp_env_keys = NULL;
static XP_TLS char** xp_env_vals = NULL;
static XP_TLS int64_t xp_env_count = 0;
typedef struct { char* k; char* v; } XpEnvPair;
static int xp_cmp_env_pair(const void* a, const void* b) {
    return strcmp(((const XpEnvPair*)a)->k, ((const XpEnvPair*)b)->k);
}
static char* xp_strndup(const char* s, size_t n) {
    char* r = (char*)malloc(n + 1);
    if (!r) return NULL;
    memcpy(r, s, n);
    r[n] = '\0';
    return r;
}
int64_t xprt_sys_env_snapshot(void) {
    for (int64_t i = 0; i < xp_env_count; i++) {
        free(xp_env_keys[i]);
        free(xp_env_vals[i]);
    }
    free(xp_env_keys);
    free(xp_env_vals);
    xp_env_keys = NULL;
    xp_env_vals = NULL;
    xp_env_count = 0;
    XpEnvPair* pairs = NULL;
    size_t cnt = 0, cap = 0;
#ifdef _WIN32
    char* block = GetEnvironmentStringsA();
    if (!block) return 0;
    for (const char* e = block; *e; e += strlen(e) + 1) {
#else
    extern char** environ;
    for (size_t idx = 0; environ && environ[idx]; idx++) {
        const char* e = environ[idx];
#endif
        const char* eq = strchr(e, '=');
        if (!eq || eq == e) continue;  /* no key (incl. Windows =C: entries) */
        char* key = xp_strndup(e, (size_t)(eq - e));
        if (!key) continue;
        int dup = 0;
        for (size_t i = 0; i < cnt; i++)
            if (strcmp(pairs[i].k, key) == 0) { dup = 1; break; }
        if (dup) { free(key); continue; }
        if (cnt == cap) {
            cap = cap ? cap * 2 : 32;
            pairs = (XpEnvPair*)realloc(pairs, cap * sizeof(XpEnvPair));
            if (!pairs) { free(key); break; }
        }
        pairs[cnt].k = key;
        pairs[cnt].v = xp_strndup(eq + 1, strlen(eq + 1));
        cnt++;
    }
#ifdef _WIN32
    FreeEnvironmentStringsA(block);
#endif
    if (cnt > 1) qsort(pairs, cnt, sizeof(XpEnvPair), xp_cmp_env_pair);
    xp_env_keys = (char**)malloc((cnt ? cnt : 1) * sizeof(char*));
    xp_env_vals = (char**)malloc((cnt ? cnt : 1) * sizeof(char*));
    if (!xp_env_keys || !xp_env_vals) {
        for (size_t i = 0; i < cnt; i++) { free(pairs[i].k); free(pairs[i].v); }
        free(pairs);
        return 0;
    }
    for (size_t i = 0; i < cnt; i++) {
        xp_env_keys[i] = pairs[i].k;
        xp_env_vals[i] = pairs[i].v ? pairs[i].v : xp_strndup("", 0);
    }
    free(pairs);
    xp_env_count = (int64_t)cnt;
    xp_errmsg_buf[0] = '\0';
    return xp_env_count;
}
const char* xprt_sys_env_key_at(int64_t i) {
    if (i < 0 || i >= xp_env_count) return "";
    return xp_env_keys[i];
}
const char* xprt_sys_env_value_at(int64_t i) {
    if (i < 0 || i >= xp_env_count) return "";
    return xp_env_vals[i] ? xp_env_vals[i] : "";
}
/* 1 when fd (0 stdin, 1 stdout, 2 stderr) is a terminal -- the
 * driver's colour-diagnostics decision. */
int64_t xprt_sys_isatty(int64_t fd) {
#ifdef _WIN32
    return _isatty((int)fd) ? 1 : 0;
#else
    return isatty((int)fd) ? 1 : 0;
#endif
}
const char* xprt_sys_temp_dir(void) {
    const char* d = getenv("TMPDIR");
#ifdef _WIN32
    if (!d || !*d) d = getenv("TEMP");
    xp_result_set((d && *d) ? d : ".");
#else
    xp_result_set((d && *d) ? d : "/tmp");
#endif
    return xprt_fs_result();
}
const char* xprt_sys_home_dir(void) {
    const char* h = getenv("HOME");
#ifdef _WIN32
    if (!h || !*h) h = getenv("USERPROFILE");
#endif
    xp_result_set(h ? h : "");
    return xprt_fs_result();
}
const char* xprt_sys_platform(void) {
#if defined(__ANDROID__)
    return "android";
#elif defined(__APPLE__)
    return "macos";
#elif defined(_WIN32)
    return "windows";
#elif defined(__CHERI__)
    return "cheribsd";
#elif defined(__FreeBSD__)
    return "freebsd";
#elif defined(__OpenBSD__)
    return "openbsd";
#elif defined(__NetBSD__)
    return "netbsd";
#elif defined(__DragonFly__)
    return "dragonflybsd";
#elif defined(__EMSCRIPTEN__)
    return "web";
#else
    return "linux";
#endif
}
const char* xprt_sys_arch(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return "arm64";
#elif defined(__x86_64__) || defined(_M_X64)
    return "x86_64";
#elif defined(__wasm__)
    return "wasm32";
#elif defined(__riscv)
    return "riscv64";
#else
    return "unknown";
#endif
}
int64_t xprt_sys_is_64bit(void) { return sizeof(void*) == 8 ? 1 : 0; }
/* sysctlbyname exists on FreeBSD/NetBSD/DragonFly/macOS but not
 * OpenBSD, which only has sysctl() with numeric MIBs. Map the
 * names this file uses. */
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
static int xp_sysctlbyname(const char* name, void* oldp, size_t* oldlenp) {
#ifdef __OpenBSD__
    int mib[2];
    if (strcmp(name, "kern.hostname") == 0) { mib[0] = CTL_KERN; mib[1] = KERN_HOSTNAME; }
    else if (strcmp(name, "kern.boottime") == 0) { mib[0] = CTL_KERN; mib[1] = KERN_BOOTTIME; }
    else if (strcmp(name, "hw.model") == 0) { mib[0] = CTL_HW; mib[1] = HW_MODEL; }
    else if (strcmp(name, "hw.physmem") == 0) { mib[0] = CTL_HW; mib[1] = HW_PHYSMEM64; }
    else if (strcmp(name, "hw.ncpu") == 0) { mib[0] = CTL_HW; mib[1] = HW_NCPU; }
    else return -1;
    return sysctl(mib, 2, oldp, oldlenp, NULL, 0);
#else
    return sysctlbyname(name, oldp, oldlenp, NULL, 0);
#endif
}
#endif

int64_t xprt_sys_hostname(void) {
    char buf[256];
    buf[0] = '\0';
#ifdef _WIN32
    DWORD n = sizeof(buf);
    if (!GetComputerNameA(buf, &n)) return xp_fail();
#else
    if (gethostname(buf, sizeof(buf)) != 0) buf[0] = '\0';
    buf[sizeof(buf) - 1] = '\0';
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
    /* DragonFly VMs can report an empty gethostname() while
     * kern.hostname is set; an empty success is a failure. */
    if (!buf[0]) {
        size_t len = sizeof(buf);
        if (xp_sysctlbyname("kern.hostname", buf, &len) != 0)
            buf[0] = '\0';
        buf[sizeof(buf) - 1] = '\0';
    }
#endif
    if (!buf[0]) { errno = ENOENT; return xp_fail(); }
#endif
    buf[sizeof(buf) - 1] = '\0';
    xp_result_set(buf);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* System information for platforms without Linux /proc (the BSDs
 * and macOS read sysctl; Linux keeps the /proc parsing in os.xh
 * and these return failure there so the caller falls through). */
int64_t xprt_sys_cpu_model(void) {
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
    static const char* names[] = {
        "machdep.cpu_brand",        /* FreeBSD / DragonFly */
        "machdep.cpu.brand_string", /* macOS */
        "hw.model",                 /* OpenBSD / NetBSD / macOS */
        NULL
    };
    for (int i = 0; names[i]; i++) {
        char buf[256];
        size_t len = sizeof(buf);
        if (xp_sysctlbyname(names[i], buf, &len) == 0 && buf[0]) {
            buf[sizeof(buf) - 1] = '\0';
            xp_result_set(buf);
            xp_errmsg_buf[0] = '\0';
            return 0;
        }
    }
#endif
    errno = ENOENT;
    return xp_fail();
}

int64_t xprt_sys_ram_mb(int64_t want_free) {
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
    if (!want_free) {
        static const char* names[] = { "hw.physmem", "hw.memsize", NULL };
        for (int i = 0; names[i]; i++) {
            uint64_t v = 0;
            size_t len = sizeof(v);
            if (xp_sysctlbyname(names[i], &v, &len) == 0 && v > 0)
                return (int64_t)(v / (1024 * 1024));
            /* Some BSDs expose physmem as a 32-bit int. */
            unsigned int v32 = 0;
            len = sizeof(v32);
            if (xp_sysctlbyname(names[i], &v32, &len) == 0 && v32 > 0)
                return (int64_t)(v32 / (1024 * 1024));
        }
    } else {
        long page = sysconf(_SC_PAGESIZE);
        if (page <= 0) page = 4096;
#if defined(__FreeBSD__) || defined(__DragonFly__)
        unsigned int free_pages = 0;
        size_t len = sizeof(free_pages);
        if (xp_sysctlbyname("vm.stats.vm.v_free_count", &free_pages, &len) == 0)
            return (int64_t)(((uint64_t)free_pages * (uint64_t)page) / (1024 * 1024));
#endif
#ifdef _SC_AVPHYS_PAGES
        long avail = sysconf(_SC_AVPHYS_PAGES);
        if (avail >= 0)
            return (int64_t)(((uint64_t)avail * (uint64_t)page) / (1024 * 1024));
#endif
        /* Honest lower bound: free RAM is at least 0; report 0
         * rather than failing where no counter is exposed
         * (OpenBSD/NetBSD/macOS without _SC_AVPHYS_PAGES). */
        return 0;
    }
#else
    (void)want_free;
#endif
    return -1;
}

int64_t xprt_sys_uptime_ms(void) {
#if defined(__APPLE__) || defined(__FreeBSD__) || defined(__OpenBSD__) || defined(__NetBSD__) || defined(__DragonFly__)
    struct timeval boot;
    size_t len = sizeof(boot);
    if (xp_sysctlbyname("kern.boottime", &boot, &len) == 0) {
        struct timespec now;
        clock_gettime(CLOCK_REALTIME, &now);
        int64_t ms = (int64_t)(now.tv_sec - boot.tv_sec) * 1000
                   + (int64_t)(now.tv_nsec / 1000 - boot.tv_usec) / 1000;
        if (ms >= 0) return ms;
    }
#endif
    return -1;
}
int64_t xprt_sys_username(void) {
    const char* u = getenv("USER");
    if (!u || !*u) u = getenv("LOGNAME");
#ifdef _WIN32
    if (!u || !*u) u = getenv("USERNAME");
#elif !defined(__wasi__)
    if (!u || !*u) {
        struct passwd* pw = getpwuid(getuid());
        if (pw) u = pw->pw_name;
    }
#endif
    if (!u || !*u) { errno = ENOENT; return xp_fail(); }
    xp_result_set(u);
    xp_errmsg_buf[0] = '\0';
    return 0;
}
int64_t xprt_sys_cpu_count(void) {
#ifdef _WIN32
    return 1;
#elif defined(__APPLE__)
    /* _SC_NPROCESSORS_ONLN is not reliably exposed by macOS
     * headers under _POSIX_C_SOURCE; hw.ncpu is the native way. */
    int ncpu = 0;
    size_t len = sizeof(ncpu);
    if (xp_sysctlbyname("hw.ncpu", &ncpu, &len) == 0 && ncpu > 0)
        return (int64_t)ncpu;
    return 1;
#elif defined(_SC_NPROCESSORS_ONLN)
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return n > 0 ? (int64_t)n : 1;
#else
    return 1;
#endif
}
int64_t xprt_sys_time_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    return (int64_t)ts.tv_sec * 1000 + (int64_t)ts.tv_nsec / 1000000;
}
int64_t xprt_sys_time_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_REALTIME, &ts);
    return (int64_t)ts.tv_sec * 1000000000 + (int64_t)ts.tv_nsec;
}
/* CLOCK primitives (clock module): monotonic time and precise
 * sleep. The wall clock above (CLOCK_REALTIME) can be stepped by
 * NTP or a manual change, so intervals/timeouts measured with it
 * can go negative; these never step. POSIX: CLOCK_MONOTONIC +
 * nanosleep resumed on the EINTR remainder. Windows: QPC (the
 * clock_gettime shim at the top of this file ignores its clock
 * argument and always reads the wall clock, so it must NOT be
 * used here) -- frequency is fixed at boot, cached on first use;
 * sleep is Sleep for the bulk plus a spin on the counter for the
 * final ~2 ms, so a precise sleep is not
 * rounded up to a whole ~15.6 ms timer tick. The epoch is
 * unspecified on both; only differences are meaningful. */
#ifdef _WIN32
static int64_t xp_qpc_freq(void) {
    static int64_t freq = 0;
    if (freq == 0) {
        LARGE_INTEGER f;
        freq = (QueryPerformanceFrequency(&f) && f.QuadPart > 0)
             ? (int64_t)f.QuadPart : 10000000;
    }
    return freq;
}
int64_t xprt_clock_monotonic_ns(void) {
    LARGE_INTEGER c;
    QueryPerformanceCounter(&c);
    int64_t freq = xp_qpc_freq();
    int64_t ticks = (int64_t)c.QuadPart;
    /* Split seconds/remainder so ticks * 1e9 cannot overflow. */
    return (ticks / freq) * 1000000000
         + ((ticks % freq) * 1000000000) / freq;
}
int64_t xprt_clock_resolution_ns(void) {
    int64_t r = 1000000000 / xp_qpc_freq();
    return r > 0 ? r : 1;
}
void xprt_clock_sleep_ns(int64_t ns) {
    if (ns <= 0) return;
    int64_t deadline = xprt_clock_monotonic_ns() + ns;
    for (;;) {
        int64_t remaining = deadline - xprt_clock_monotonic_ns();
        if (remaining <= 0) return;
        if (remaining > 2000000)
            Sleep((DWORD)((remaining - 1000000) / 1000000));
        /* Final <= ~2 ms: spin on the counter (see header note). */
    }
}
#else
int64_t xprt_clock_monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000000000 + (int64_t)ts.tv_nsec;
}
int64_t xprt_clock_resolution_ns(void) {
    struct timespec ts;
    if (clock_getres(CLOCK_MONOTONIC, &ts) != 0) return 1;
    int64_t r = (int64_t)ts.tv_sec * 1000000000 + (int64_t)ts.tv_nsec;
    return r > 0 ? r : 1;
}
void xprt_clock_sleep_ns(int64_t ns) {
    if (ns <= 0) return;
    struct timespec ts, rem;
    ts.tv_sec = (time_t)(ns / 1000000000);
    ts.tv_nsec = (long)(ns % 1000000000);
    while (nanosleep(&ts, &rem) != 0) {
        if (errno != EINTR) break;
        ts = rem;
    }
}
#endif
/* FILELOCK primitives (filelock module): advisory whole-file
 * locks so cooperating processes can take turns on a file (a
 * package-manager index, a build cache, a single-instance
 * guard) without a daemon. POSIX: flock(2) -- LOCK_SH /
 * LOCK_EX, LOCK_NB for the try forms; the lock belongs to the
 * open file description, so a second open of the same path in
 * this same process contends with the first (that is what the
 * golden suite asserts), and closing the descriptor releases
 * it. Windows: LockFileEx over the maximal byte range (so
 * appends stay inside the lock), LOCKFILE_EXCLUSIVE_LOCK for
 * exclusive, LOCKFILE_FAIL_IMMEDIATELY for try; those locks
 * are mandatory for other handles' I/O, stronger than POSIX
 * advisory -- the module documents the difference. Contention
 * on a try request is a normal answer (0), never an error.
 * Handles are generation-checked like the proc/task tables:
 * release consumes the handle, a stale or forged one panics
 * by name and can never unlock somebody else's lock. The
 * table is mutex-guarded; the blocking flock/LockFileEx wait
 * itself runs WITHOUT the table mutex, so one task waiting
 * for a lock never blocks another task's release.
 * Sources: flock(2) (Linux man-pages; OpenBSD/FreeBSD
 * flock(2)); Microsoft Learn, LockFileEx / UnlockFileEx. */
#define XP_LOCK_SLOTS 64
typedef struct {
    int64_t gen;
    int in_use;
    int64_t mode;
#ifdef _WIN32
    HANDLE handle;
#else
    int fd;
#endif
} XpLockSlot;
static XpLockSlot xp_lock_slots[XP_LOCK_SLOTS];
static xp_mutex_t xp_lock_mutex = XP_MUTEX_INIT;

static void xp_lock_panic(const char* op) {
    char buf[160];
    snprintf(buf, sizeof(buf),
             "%s: file lock handle already released or invalid", op);
    xprt_panic(xprt_str_new(buf));
}

int64_t xprt_lock_acquire(const char* path, int64_t mode, int64_t blocking) {
    if (!path || !path[0] || (mode != 1 && mode != 2)) {
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
                 "filelock: empty path or bad mode");
        xp_last_kind = 7;
        return -7;
    }
#if defined(__wasi__)
    (void)blocking;
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
             "filelock: no file locks in the WASI sandbox");
    xp_last_kind = 8;
    return -8;
#elif defined(_WIN32)
    HANDLE h = CreateFileA(path, GENERIC_READ | GENERIC_WRITE,
                           FILE_SHARE_READ | FILE_SHARE_WRITE |
                           FILE_SHARE_DELETE,
                           NULL, OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL);
    if (h == INVALID_HANDLE_VALUE) {
        DWORD e = GetLastError();
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
                 "filelock: CreateFile failed (Windows error %lu)",
                 (unsigned long)e);
        xp_last_kind = (e == ERROR_FILE_NOT_FOUND ||
                        e == ERROR_PATH_NOT_FOUND) ? 1
                     : (e == ERROR_ACCESS_DENIED) ? 2 : 8;
        return -xp_last_kind;
    }
    DWORD flags = 0;
    if (mode == 2) flags |= LOCKFILE_EXCLUSIVE_LOCK;
    if (!blocking) flags |= LOCKFILE_FAIL_IMMEDIATELY;
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    if (!LockFileEx(h, flags, 0, 0xFFFFFFFFu, 0xFFFFFFFFu, &ov)) {
        DWORD e = GetLastError();
        CloseHandle(h);
        if (!blocking && e == ERROR_LOCK_VIOLATION) return 0;
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
                 "filelock: LockFileEx failed (Windows error %lu)",
                 (unsigned long)e);
        xp_last_kind = (e == ERROR_ACCESS_DENIED) ? 2 : 8;
        return -xp_last_kind;
    }
    xp_mutex_lock(&xp_lock_mutex);
    for (int i = 0; i < XP_LOCK_SLOTS; i++) {
        XpLockSlot* s = &xp_lock_slots[i];
        if (!s->in_use) {
            s->in_use = 1;
            s->mode = mode;
            s->handle = h;
            int64_t handle = (s->gen << 32) | (int64_t)(i + 1);
            xp_mutex_unlock(&xp_lock_mutex);
            return handle;
        }
    }
    xp_mutex_unlock(&xp_lock_mutex);
    UnlockFileEx(h, 0, 0xFFFFFFFFu, 0xFFFFFFFFu, &ov);
    CloseHandle(h);
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
             "filelock: too many locks held at once (64)");
    xp_last_kind = 8;
    return -8;
#else
    int fd = open(path, O_RDWR | O_CREAT | O_CLOEXEC, 0644);
    if (fd < 0) {
        int64_t k = xp_fail();
        return -k;
    }
    int op = (mode == 2) ? LOCK_EX : LOCK_SH;
    if (!blocking) op |= LOCK_NB;
    while (flock(fd, op) != 0) {
        if (errno == EINTR && blocking) continue;
        int e = errno;
        close(fd);
        if (!blocking && (e == EWOULDBLOCK || e == EAGAIN)) return 0;
        errno = e;
        int64_t k = xp_fail();
        return -k;
    }
    xp_mutex_lock(&xp_lock_mutex);
    for (int i = 0; i < XP_LOCK_SLOTS; i++) {
        XpLockSlot* s = &xp_lock_slots[i];
        if (!s->in_use) {
            s->in_use = 1;
            s->mode = mode;
            s->fd = fd;
            int64_t handle = (s->gen << 32) | (int64_t)(i + 1);
            xp_mutex_unlock(&xp_lock_mutex);
            return handle;
        }
    }
    xp_mutex_unlock(&xp_lock_mutex);
    flock(fd, LOCK_UN);
    close(fd);
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
             "filelock: too many locks held at once (64)");
    xp_last_kind = 8;
    return -8;
#endif
}

int64_t xprt_lock_release(int64_t handle) {
    int64_t slot = (handle & 0xffffffffLL) - 1;
    int64_t gen = handle >> 32;
    xp_mutex_lock(&xp_lock_mutex);
    XpLockSlot* s = NULL;
    if (slot >= 0 && slot < XP_LOCK_SLOTS) {
        XpLockSlot* c = &xp_lock_slots[slot];
        if (c->in_use && c->gen == gen) s = c;
    }
    if (!s) {
        xp_mutex_unlock(&xp_lock_mutex);
        xp_lock_panic("filelock_release");
    }
    /* Consume first, then unlock/close outside the mutex: a
     * second release of the same handle panics even while the
     * unlock is in flight, and no waiter is held up by it. */
    s->in_use = 0;
    s->gen++;
#ifdef _WIN32
    HANDLE h = s->handle;
    s->handle = INVALID_HANDLE_VALUE;
    xp_mutex_unlock(&xp_lock_mutex);
    OVERLAPPED ov;
    memset(&ov, 0, sizeof(ov));
    UnlockFileEx(h, 0, 0xFFFFFFFFu, 0xFFFFFFFFu, &ov);
    CloseHandle(h);
#elif defined(__wasi__)
    xp_mutex_unlock(&xp_lock_mutex);
#else
    int fd = s->fd;
    s->fd = -1;
    xp_mutex_unlock(&xp_lock_mutex);
    flock(fd, LOCK_UN);
    close(fd);
#endif
    return 0;
}
/* SIGNAL primitives (signal module): catch OS signals as
 * counters a program polls, never as callbacks. Running
 * arbitrary code in a signal handler is unsafe -- the handler
 * can interrupt malloc, stdio or a lock mid-update, and only
 * async-signal-safe operations may run there (signal-safety(7)).
 * So the handler below does exactly one such thing: bump a
 * volatile sig_atomic_t counter (saturating, never wrapping)
 * and return. XPhage code polls/takes the count at points it
 * chooses. Canonical ids 1..12 (SIGNAL_* in the module) map
 * to OS numbers here, because OS numbers differ by platform
 * (SIGUSR1 is 10 on Linux, 30 on macOS/BSD); SIGKILL/SIGSTOP
 * are absent on purpose, they cannot be caught.
 * POSIX: sigaction with SA_RESTART, so a watched signal does
 * not fail an in-flight blocking call with EINTR; the runtime
 * sleeps resume on EINTR regardless. take() blocks the signal
 * while reading+clearing so a delivery cannot be lost between
 * the read and the clear. Standard signals do not queue in
 * the kernel, so counts are deliveries observed, a lower
 * bound on arrivals -- documented in the module.
 * Windows: no POSIX signals; the CRT emulates SIGINT/SIGTERM
 * through signal()/raise(), and only those two ids are
 * supported -- the rest return -8 (other) naming the platform.
 * WASI: no signals; everything unsupported the same way.
 * Sources: sigaction(2), signal-safety(7) (Linux man-pages);
 * POSIX.1-2017 (no queueing for standard signals, SIGKILL/
 * SIGSTOP uncatchable); Microsoft Learn, signal / raise. */
#include <signal.h>
#define XP_SIG_IDS 12
static volatile sig_atomic_t xp_sig_counts[XP_SIG_IDS + 1];

static int xp_sig_os_number(int64_t id) {
#if defined(__wasi__)
    (void)id;
    return -1;
#elif defined(_WIN32)
    switch (id) {
        case 1: return SIGINT;
        case 2: return SIGTERM;
        default: return -1;
    }
#else
    switch (id) {
        case 1: return SIGINT;
        case 2: return SIGTERM;
        case 3: return SIGHUP;
        case 4: return SIGQUIT;
        case 5: return SIGUSR1;
        case 6: return SIGUSR2;
        case 7: return SIGPIPE;
        case 8: return SIGALRM;
        case 9: return SIGCHLD;
        case 10: return SIGWINCH;
        case 11: return SIGTSTP;
        case 12: return SIGCONT;
        default: return -1;
    }
#endif
}

static int xp_sig_id_from_os(int signo) {
    for (int64_t id = 1; id <= XP_SIG_IDS; id++)
        if (xp_sig_os_number(id) == signo) return (int)id;
    return 0;
}

/* The whole handler: one async-signal-safe counter bump. */
static void xp_sig_handler(int signo) {
#ifdef _WIN32
    /* The CRT may reset the disposition to SIG_DFL when the
     * signal fires; re-arm so watching survives delivery. */
    signal(signo, xp_sig_handler);
#endif
    int id = xp_sig_id_from_os(signo);
    if (id >= 1 && xp_sig_counts[id] < 1000000)
        xp_sig_counts[id]++;
}

static int64_t xp_sig_unsupported(int64_t id) {
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
#if defined(__wasi__)
             "signal: no signals in the WASI sandbox (id %lld)",
#elif defined(_WIN32)
             "signal: only SIGINT/SIGTERM exist on Windows (id %lld)",
#else
             "signal: unknown signal id %lld",
#endif
             (long long)id);
    xp_last_kind = (id >= 1 && id <= XP_SIG_IDS) ? 8 : 7;
    return -xp_last_kind;
}

int64_t xprt_signal_supported(int64_t id) {
    return xp_sig_os_number(id) >= 0 ? 1 : 0;
}

/* mode: 0 default (also clears the count), 1 ignore, 2 watch. */
int64_t xprt_signal_disposition(int64_t id, int64_t mode) {
    int signo = xp_sig_os_number(id);
    if (signo < 0 || mode < 0 || mode > 2)
        return xp_sig_unsupported(id);
#if defined(_WIN32)
    void (*want)(int) = (mode == 2) ? xp_sig_handler
                      : (mode == 1) ? SIG_IGN : SIG_DFL;
    if (signal(signo, want) == SIG_ERR) return -xp_fail();
#elif defined(__wasi__)
    return xp_sig_unsupported(id); /* unreachable: signo < 0 above */
#else
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sigemptyset(&sa.sa_mask);
    sa.sa_handler = (mode == 2) ? xp_sig_handler
                  : (mode == 1) ? SIG_IGN : SIG_DFL;
    sa.sa_flags = SA_RESTART;
    if (sigaction(signo, &sa, NULL) != 0) return -xp_fail();
#endif
    if (mode == 0) xp_sig_counts[id] = 0;
    return 0;
}

int64_t xprt_signal_peek(int64_t id) {
    if (id < 1 || id > XP_SIG_IDS) return 0;
    return (int64_t)xp_sig_counts[id];
}

int64_t xprt_signal_take(int64_t id) {
    if (id < 1 || id > XP_SIG_IDS) return 0;
#if !defined(_WIN32) && !defined(__wasi__)
    /* Block delivery while reading+clearing so an arrival
     * cannot land between the two and be silently dropped. */
    int signo = xp_sig_os_number(id);
    sigset_t block, prev;
    sigemptyset(&block);
    sigaddset(&block, signo);
    pthread_sigmask(SIG_BLOCK, &block, &prev);
    int64_t n = (int64_t)xp_sig_counts[id];
    xp_sig_counts[id] = 0;
    pthread_sigmask(SIG_SETMASK, &prev, NULL);
    return n;
#else
    int64_t n = (int64_t)xp_sig_counts[id];
    xp_sig_counts[id] = 0;
    return n;
#endif
}

int64_t xprt_signal_raise(int64_t id) {
    int signo = xp_sig_os_number(id);
    if (signo < 0) return xp_sig_unsupported(id);
#if defined(_WIN32)
    if (raise(signo) != 0) return -xp_fail();
#elif defined(__wasi__)
    return xp_sig_unsupported(id); /* unreachable: signo < 0 above */
#else
    if (kill(getpid(), signo) != 0) return -xp_fail();
#endif
    return 0;
}
#if !defined(_WIN32) && !defined(__wasi__)
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#endif
/* MMAP primitives (mmap module): memory-mapped regular files
 * with bounds-checked byte access -- no raw pointer ever
 * escapes to XPhage code. POSIX mmap(2) with MAP_SHARED:
 * read-only maps PROT_READ over O_RDONLY, read-write maps
 * PROT_READ|PROT_WRITE over O_RDWR (PROT_WRITE with
 * MAP_SHARED requires the descriptor be open read/write,
 * mmap(2) EACCES), so stores are equivalent to writing the
 * file and are visible to other mappings; the file itself
 * may not be updated until msync(2)/munmap(2), which is
 * what flush (MS_SYNC) and close are for. The mapped length
 * is fixed at open time to the file size then (or to the
 * create length, after ftruncate): the module never maps
 * beyond the end of the file, because touching a page past
 * EOF raises SIGBUS (mmap(2)). That cannot stop ANOTHER
 * process truncating the file under a live mapping -- the
 * module documents it; pair with filelock when writers must
 * be excluded. Empty files are refused (a zero length is
 * EINVAL to mmap), as are non-regular files. Handles are
 * generation-checked like the lock table: close consumes
 * the handle, a stale or forged one panics by name and can
 * never unmap somebody else's mapping. The table mutex is
 * held across each byte access/flush, so a close from
 * another task can never munmap under an in-flight access;
 * flush therefore serialises other mmap operations while
 * the sync runs. Windows (CreateFileMapping is a different
 * model, untested here) and WASI (no mmap in the sandbox)
 * return -8 (other) naming the platform, never a fake
 * mapping. Sources: mmap(2), msync(2), munmap(2) (Linux
 * man-pages; POSIX.1-2017 mmap/msync: MAP_SHARED updates
 * carried through to the object, MS_SYNC waits for the
 * write to complete). */
#define XP_MMAP_SLOTS 64
typedef struct {
    int64_t gen;
    int in_use;
    int64_t mode;   /* 1 read-only, 2 read-write */
    int64_t len;
#if !defined(_WIN32) && !defined(__wasi__)
    int fd;
    unsigned char* base;
#endif
} XpMmapSlot;
static XpMmapSlot xp_mmap_slots[XP_MMAP_SLOTS];
static xp_mutex_t xp_mmap_mutex = XP_MUTEX_INIT;

static void xp_mmap_panic(const char* op) {
    char buf[160];
    snprintf(buf, sizeof(buf),
             "%s: mmap handle already closed or invalid", op);
    xprt_panic(xprt_str_new(buf));
}

/* Caller holds xp_mmap_mutex. Panics (after unlocking) on a
 * stale/forged handle. */
static XpMmapSlot* xp_mmap_slot(int64_t handle, const char* op) {
    int64_t slot = (handle & 0xffffffffLL) - 1;
    int64_t gen = handle >> 32;
    if (slot >= 0 && slot < XP_MMAP_SLOTS) {
        XpMmapSlot* c = &xp_mmap_slots[slot];
        if (c->in_use && c->gen == gen) return c;
    }
    xp_mutex_unlock(&xp_mmap_mutex);
    xp_mmap_panic(op);
    return NULL; /* unreachable */
}

static int64_t xp_mmap_err(const char* msg, int64_t kind) {
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "%s", msg);
    xp_last_kind = kind;
    return -kind;
}

/* mode: 1 read-only, 2 read-write. create_len > 0 (mode 2
 * only): create or truncate the file to exactly create_len
 * bytes first. create_len == 0: map the existing file at
 * its current size. Returns a handle (> 0) or -kind. */
int64_t xprt_mmap_open(const char* path, int64_t mode,
                       int64_t create_len) {
    if (!path || !path[0] || (mode != 1 && mode != 2) ||
        create_len < 0 || (create_len > 0 && mode != 2))
        return xp_mmap_err("mmap: empty path or bad mode/length", 7);
#if defined(__wasi__)
    (void)create_len;
    return xp_mmap_err("mmap: no memory-mapped files in the WASI sandbox", 8);
#elif defined(_WIN32)
    (void)create_len;
    return xp_mmap_err("mmap: not supported on Windows yet (no CreateFileMapping path)", 8);
#else
    int flags = (mode == 2) ? (O_RDWR | O_CLOEXEC)
                            : (O_RDONLY | O_CLOEXEC);
    if (create_len > 0) flags |= O_CREAT | O_TRUNC;
    int fd = open(path, flags, 0644);
    if (fd < 0) return -xp_fail();
    struct stat st;
    if (fstat(fd, &st) != 0) {
        int64_t k = xp_fail();
        close(fd);
        return -k;
    }
    if (!S_ISREG(st.st_mode)) {
        close(fd);
        return xp_mmap_err(S_ISDIR(st.st_mode)
            ? "mmap: path is a directory"
            : "mmap: not a regular file",
            S_ISDIR(st.st_mode) ? 4 : 7);
    }
    int64_t len = create_len > 0 ? create_len : (int64_t)st.st_size;
    if (len <= 0) {
        close(fd);
        return xp_mmap_err(
            "mmap: empty file cannot be mapped (use mmap_create with a length)", 7);
    }
    if (create_len > 0 && ftruncate(fd, (off_t)len) != 0) {
        int64_t k = xp_fail();
        close(fd);
        return -k;
    }
    int prot = (mode == 2) ? (PROT_READ | PROT_WRITE) : PROT_READ;
    void* base = mmap(NULL, (size_t)len, prot, MAP_SHARED, fd, 0);
    if (base == MAP_FAILED) {
        int64_t k = xp_fail();
        close(fd);
        return -k;
    }
    xp_mutex_lock(&xp_mmap_mutex);
    for (int i = 0; i < XP_MMAP_SLOTS; i++) {
        XpMmapSlot* s = &xp_mmap_slots[i];
        if (!s->in_use) {
            s->in_use = 1;
            s->mode = mode;
            s->len = len;
            s->fd = fd;
            s->base = (unsigned char*)base;
            int64_t handle = (s->gen << 32) | (int64_t)(i + 1);
            xp_mutex_unlock(&xp_mmap_mutex);
            return handle;
        }
    }
    xp_mutex_unlock(&xp_mmap_mutex);
    munmap(base, (size_t)len);
    close(fd);
    return xp_mmap_err("mmap: too many mappings held at once (64)", 8);
#endif
}

int64_t xprt_mmap_len(int64_t handle) {
    xp_mutex_lock(&xp_mmap_mutex);
    XpMmapSlot* s = xp_mmap_slot(handle, "mmap_len");
    int64_t len = s->len;
    xp_mutex_unlock(&xp_mmap_mutex);
    return len;
}

/* Byte at i (0..255), or -kind when out of bounds. The
 * bounds check is against the length fixed at open time,
 * in the runtime, so a forged Mmap forge cannot widen it. */
int64_t xprt_mmap_get(int64_t handle, int64_t i) {
    xp_mutex_lock(&xp_mmap_mutex);
    XpMmapSlot* s = xp_mmap_slot(handle, "mmap_get");
    if (i < 0 || i >= s->len) {
        xp_mutex_unlock(&xp_mmap_mutex);
        return xp_mmap_err("mmap_get: index out of bounds", 7);
    }
#if !defined(_WIN32) && !defined(__wasi__)
    int64_t v = (int64_t)s->base[i];
#else
    int64_t v = 0; /* unreachable: open always fails here */
#endif
    xp_mutex_unlock(&xp_mmap_mutex);
    return v;
}

int64_t xprt_mmap_set(int64_t handle, int64_t i, int64_t v) {
    xp_mutex_lock(&xp_mmap_mutex);
    XpMmapSlot* s = xp_mmap_slot(handle, "mmap_set");
    if (s->mode != 2) {
        xp_mutex_unlock(&xp_mmap_mutex);
        return xp_mmap_err("mmap_set: mapping is read-only", 2);
    }
    if (i < 0 || i >= s->len || v < 0 || v > 255) {
        xp_mutex_unlock(&xp_mmap_mutex);
        return xp_mmap_err("mmap_set: index or byte value out of range", 7);
    }
#if !defined(_WIN32) && !defined(__wasi__)
    s->base[i] = (unsigned char)v;
#endif
    xp_mutex_unlock(&xp_mmap_mutex);
    return 0;
}

/* msync(MS_SYNC): wait until modified pages are written to
 * the file. Read-only mappings have nothing to write back
 * and succeed at once. */
int64_t xprt_mmap_flush(int64_t handle) {
    xp_mutex_lock(&xp_mmap_mutex);
    XpMmapSlot* s = xp_mmap_slot(handle, "mmap_flush");
    int64_t rc = 0;
#if !defined(_WIN32) && !defined(__wasi__)
    if (s->mode == 2 && msync(s->base, (size_t)s->len, MS_SYNC) != 0)
        rc = -xp_fail();
#endif
    xp_mutex_unlock(&xp_mmap_mutex);
    return rc;
}

/* Exactly once. Read-write mappings are msync'd (best
 * effort) before munmap, so a plain close does not lose
 * stores to a later reader of the file; call mmap_flush
 * first when the sync error itself matters. */
int64_t xprt_mmap_close(int64_t handle) {
    xp_mutex_lock(&xp_mmap_mutex);
    XpMmapSlot* s = xp_mmap_slot(handle, "mmap_close");
    s->in_use = 0;
    s->gen++;
#if !defined(_WIN32) && !defined(__wasi__)
    if (s->mode == 2) (void)msync(s->base, (size_t)s->len, MS_SYNC);
    munmap(s->base, (size_t)s->len);
    close(s->fd);
    s->base = NULL;
    s->fd = -1;
#endif
    xp_mutex_unlock(&xp_mmap_mutex);
    return 0;
}
/* Program arguments, captured by the generated entry point
 * (xprt_args_init is called from main's prologue on every
 * backend before user code runs). The strings are copied so
 * the runtime owns them outright. Index 0 is the program name
 * as invoked, matching C argv. */
static char** xp_args = NULL;
static int64_t xp_argc = 0;
void xprt_args_init(int argc, char** argv) {
    if (xp_args) { /* re-init (defensive): free the previous capture */
        for (int64_t i = 0; i < xp_argc; i++) free(xp_args[i]);
        free(xp_args);
        xp_args = NULL; xp_argc = 0;
    }
    if (argc <= 0 || !argv) return;
    xp_args = (char**)malloc(sizeof(char*) * (size_t)argc);
    if (!xp_args) return;
    for (int i = 0; i < argc; i++)
        xp_args[i] = strdup(argv[i] ? argv[i] : "");
    xp_argc = argc;
}
int64_t xprt_arg_count(void) { return xp_argc; }
const char* xprt_arg_get(int64_t i) {
    if (!xp_args || i < 0 || i >= xp_argc) return "";
    return xp_args[i];
}
int64_t xprt_sys_pid(void)  { return (int64_t)getpid(); }
int64_t xprt_sys_ppid(void) {
#ifdef _WIN32
    DWORD me = GetCurrentProcessId(); int64_t ppid = -1;
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (snap != INVALID_HANDLE_VALUE) {
        PROCESSENTRY32 pe; pe.dwSize = sizeof(pe);
        if (Process32First(snap, &pe)) do {
            if (pe.th32ProcessID == me) { ppid = (int64_t)pe.th32ParentProcessID; break; }
        } while (Process32Next(snap, &pe));
        CloseHandle(snap);
    }
    return ppid;
#elif defined(__wasi__)
    return -1; /* WASI has no process tree */
#else
    return (int64_t)getppid();
#endif
}
int64_t xprt_sys_exec(const char* cmd) {
#ifdef __wasi__
    (void)cmd; return -1; /* no subprocess in the WASI sandbox */
#else
    if (!cmd) return -1;
    int rc = system(cmd);
    if (rc == -1) return -1;
#ifdef _WIN32
    return rc;
#else
    if (WIFEXITED(rc)) return (int64_t)WEXITSTATUS(rc);
    return -1;
#endif
#endif
}
int64_t xprt_sys_exec_detach(const char* cmd) {
#if defined(_WIN32) || defined(__wasi__)
    (void)cmd;
    return -1;
#else
    if (!cmd) return -1;
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) {
        setsid();
        execl("/bin/sh", "sh", "-c", cmd, (char*)NULL);
        _exit(127);
    }
    return (int64_t)pid;
#endif
}
void xprt_sys_exit(int64_t code) { exit((int)code); }
static XP_TLS int64_t xp_capture_code = 0;
int64_t xprt_sys_capture_code(void) { return xp_capture_code; }
/* Drain a stream into the result slot exactly as read. */
static void xp_drain_to_result(FILE* fp) {
    size_t cap = 8192, len = 0;
    char* buf = (char*)malloc(cap);
    if (!buf) { xp_result_set(""); return; }
    for (;;) {
        if (len == cap) {
            char* nb = (char*)realloc(buf, cap * 2);
            if (!nb) break;
            buf = nb; cap *= 2;
        }
        size_t n = fread(buf + len, 1, cap - len, fp);
        len += n;
        if (n == 0) break;
    }
    xp_result_setn(buf, len);
    free(buf);
}
int64_t xprt_sys_capture(const char* cmd) {
#ifdef __wasi__
    (void)cmd;
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "no subprocess in the WASI sandbox");
    xp_last_kind = 8;
    return 8;
#else
    if (!cmd) {
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "empty command");
        xp_last_kind = 7;
        return 7;
    }
    FILE* fp = popen(cmd, "r");
    if (!fp) return xp_fail();
    xp_drain_to_result(fp);
#ifdef _WIN32
    xp_capture_code = (int64_t)pclose(fp);
#else
    int rc = pclose(fp);
    if (rc == -1) return xp_fail();
    if (WIFEXITED(rc)) xp_capture_code = (int64_t)WEXITSTATUS(rc);
    else if (WIFSIGNALED(rc)) xp_capture_code = -(int64_t)WTERMSIG(rc);
    else xp_capture_code = -1;
#endif
    return 0;
#endif
}
int64_t xprt_sys_read_stdin(void) {
    xp_drain_to_result(stdin);
    return 0;
}
const char* xprt_sys_read_line(const char* prompt) {
    if (prompt && *prompt) { fputs(prompt, stdout); fflush(stdout); }
    char buf[8192];
    if (!fgets(buf, sizeof(buf), stdin)) { xp_result_set(""); return xprt_fs_result(); }
    size_t n = strlen(buf);
    if (n > 0 && buf[n - 1] == '\n') buf[--n] = '\0';
    if (n > 0 && buf[n - 1] == '\r') buf[--n] = '\0';
    xp_result_set(buf);
    return xprt_fs_result();
}


// ─────────────────────────────────────────────────────────────
// PROC primitives (process stdlib module): argv subprocesses.
//
// The argv counterpart of the shell-string xprt_sys_exec /
// xprt_sys_capture above: fork/execvp with stdin/stdout/stderr
// pipes, no shell anywhere. Contract (see library/process):
//   * argv is staged in a thread-local builder (clear/push),
//     then xprt_proc_spawn(cwd) returns a generation-checked
//     handle (> 0) or -kind. A child that cannot exec (missing
//     program, missing cwd, permission) reports its errno back
//     through a CLOEXEC error pipe, so spawn failure is a real
//     Err(not_found / permission_denied) at spawn time -- never
//     a fake exit code 127 discovered at wait time.
//   * xprt_proc_communicate(handle, data, len, timeout_ms)
//     feeds stdin and drains stdout+stderr concurrently (poll,
//     nonblocking fds), so neither direction can deadlock on a
//     full pipe. stdout lands in the shared result slot, stderr
//     in the proc stderr slot below (both binary-safe, read back
//     immediately like every other slot), the exit code in
//     xprt_proc_code() (>= 0 status, -N signal death) and the
//     deadline flag in xprt_proc_timed_out(). A positive
//     timeout SIGKILLs the child at the deadline; partial
//     output is still returned. Consumes the handle.
//   * xprt_proc_wait(handle) closes stdin, drains and discards
//     output, reaps, and returns the code directly; failure is
//     -1000-kind so a signal code (-N) stays unambiguous.
//     xprt_proc_try_wait(handle) is the nonblocking poll: the
//     sentinel INT32_MAX while running, otherwise the code,
//     cached so a later wait/communicate still works (and
//     communicate after try_wait still captures the output --
//     the pipes stay open until a consuming call).
//   * xprt_proc_kill(handle, sig): 1 sent, 0 already exited,
//     -kind on failure. The child must still be waited on.
//   * A consumed/forged handle panics by name (task-handle
//     discipline), never aliases a later child: handles encode
//     (generation << 32) | (slot + 1) and consuming bumps the
//     generation. The table is mutex-guarded; one Child used
//     from two tasks at once is the program's race, like one
//     socket handle.
//   * POSIX only (Linux/macOS/BSD/Android). Windows and WASI
//     spawn returns -8 (other) naming the platform; the shell
//     forms above remain available there.
// ─────────────────────────────────────────────────────────────
#if !defined(_WIN32) && !defined(__wasi__)
#include <poll.h>
#include <signal.h>

#define XP_PROC_SLOTS 64
#define XP_PROC_RUNNING 2147483647LL
typedef struct {
    int64_t gen;
    int in_use;
    pid_t pid;
    int fd_in, fd_out, fd_err;
    int exited;
    int64_t code;
} XpProcSlot;
static XpProcSlot xp_proc_slots[XP_PROC_SLOTS];
static xp_mutex_t xp_proc_mutex = XP_MUTEX_INIT;

static XP_TLS char** xp_proc_argv = NULL;
static XP_TLS size_t xp_proc_argc = 0;
static XP_TLS size_t xp_proc_argv_cap = 0;
static XP_TLS char*  xp_proc_stderr_buf = NULL;
static XP_TLS size_t xp_proc_stderr_cap = 0;
static XP_TLS size_t xp_proc_stderr_len = 0;
static XP_TLS int64_t xp_proc_code_tls = 0;
static XP_TLS int64_t xp_proc_timed_out_tls = 0;

void xprt_proc_argv_clear(void) {
    for (size_t i = 0; i < xp_proc_argc; i++) free(xp_proc_argv[i]);
    xp_proc_argc = 0;
}
void xprt_proc_argv_push(const char* arg) {
    if (xp_proc_argc + 2 > xp_proc_argv_cap) {
        size_t cap = xp_proc_argv_cap ? xp_proc_argv_cap * 2 : 16;
        char** nb = (char**)realloc(xp_proc_argv, cap * sizeof(char*));
        if (!nb) return;
        xp_proc_argv = nb; xp_proc_argv_cap = cap;
    }
    xp_proc_argv[xp_proc_argc] = strdup(arg ? arg : "");
    xp_proc_argc++;
    xp_proc_argv[xp_proc_argc] = NULL;
}

static int64_t xp_proc_decode(int status) {
    if (WIFEXITED(status)) return (int64_t)WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return -(int64_t)WTERMSIG(status);
    return -1;
}
static void xp_proc_panic(const char* op) {
    char buf[160];
    snprintf(buf, sizeof(buf),
             "%s: child handle already consumed or invalid", op);
    xprt_panic(xprt_str_new(buf));
}
/* Resolve a handle to its slot under the table mutex. The
 * caller keeps the mutex only for the lookup; the slot's fds
 * and pid are then used unlocked (one Child, one task at a
 * time -- see the contract above). Consuming calls release the
 * slot with xp_proc_release() when done. */
static XpProcSlot* xp_proc_lookup(int64_t handle, const char* op) {
    int64_t slot = (handle & 0xffffffffLL) - 1;
    int64_t gen = handle >> 32;
    XpProcSlot* s = NULL;
    xp_mutex_lock(&xp_proc_mutex);
    if (slot >= 0 && slot < XP_PROC_SLOTS) {
        XpProcSlot* c = &xp_proc_slots[slot];
        if (c->in_use && c->gen == gen) s = c;
    }
    xp_mutex_unlock(&xp_proc_mutex);
    if (!s) xp_proc_panic(op);
    return s;
}
static void xp_proc_release(XpProcSlot* s) {
    xp_mutex_lock(&xp_proc_mutex);
    if (s->fd_in >= 0) close(s->fd_in);
    if (s->fd_out >= 0) close(s->fd_out);
    if (s->fd_err >= 0) close(s->fd_err);
    s->fd_in = s->fd_out = s->fd_err = -1;
    s->in_use = 0;
    s->gen++;
    xp_mutex_unlock(&xp_proc_mutex);
}
static int xp_proc_pipe(int fds[2]) {
    if (pipe(fds) != 0) return -1;
    fcntl(fds[0], F_SETFD, FD_CLOEXEC);
    fcntl(fds[1], F_SETFD, FD_CLOEXEC);
    return 0;
}

int64_t xprt_proc_spawn(const char* cwd) {
    if (xp_proc_argc == 0 || !xp_proc_argv[0] || !xp_proc_argv[0][0]) {
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "empty argv");
        xp_last_kind = 7;
        return -7;
    }
    int in_p[2], out_p[2], err_p[2], x_p[2];
    if (xp_proc_pipe(in_p) || xp_proc_pipe(out_p) ||
        xp_proc_pipe(err_p) || xp_proc_pipe(x_p)) {
        int64_t k = xp_fail();
        return -k;
    }
    pid_t pid = fork();
    if (pid < 0) {
        int64_t k = xp_fail();
        close(in_p[0]); close(in_p[1]); close(out_p[0]); close(out_p[1]);
        close(err_p[0]); close(err_p[1]); close(x_p[0]); close(x_p[1]);
        return -k;
    }
    if (pid == 0) {
        /* Child: async-signal-safe calls only until exec. The
         * error pipe reports chdir/exec errno to the parent;
         * on a successful exec its CLOEXEC write end closes and
         * the parent reads EOF. */
        signal(SIGPIPE, SIG_DFL);
        dup2(in_p[0], 0);
        dup2(out_p[1], 1);
        dup2(err_p[1], 2);
        close(in_p[0]); close(in_p[1]); close(out_p[0]); close(out_p[1]);
        close(err_p[0]); close(err_p[1]); close(x_p[0]);
        if (cwd && cwd[0] && chdir(cwd) != 0) {
            int e = errno; (void)!write(x_p[1], &e, sizeof(e));
            _exit(127);
        }
        execvp(xp_proc_argv[0], xp_proc_argv);
        int e = errno; (void)!write(x_p[1], &e, sizeof(e));
        _exit(127);
    }
    close(in_p[0]); close(out_p[1]); close(err_p[1]); close(x_p[1]);
    int child_errno = 0;
    size_t got = 0;
    char* dst = (char*)&child_errno;
    while (got < sizeof(child_errno)) {
        ssize_t n = read(x_p[0], dst + got, sizeof(child_errno) - got);
        if (n == 0) break;
        if (n < 0) { if (errno == EINTR) continue; break; }
        got += (size_t)n;
    }
    close(x_p[0]);
    if (got == sizeof(child_errno)) {
        int status;
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
        close(in_p[1]); close(out_p[0]); close(err_p[0]);
        errno = child_errno;
        return -xp_fail();
    }
    xp_mutex_lock(&xp_proc_mutex);
    XpProcSlot* s = NULL;
    int64_t slot_idx = -1;
    for (int i = 0; i < XP_PROC_SLOTS; i++) {
        if (!xp_proc_slots[i].in_use) {
            s = &xp_proc_slots[i]; slot_idx = i; break;
        }
    }
    if (s) {
        if (s->gen == 0) s->gen = 1;
        s->in_use = 1; s->pid = pid;
        s->fd_in = in_p[1]; s->fd_out = out_p[0]; s->fd_err = err_p[0];
        s->exited = 0; s->code = 0;
    }
    xp_mutex_unlock(&xp_proc_mutex);
    if (!s) {
        kill(pid, SIGKILL);
        int status;
        while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
        close(in_p[1]); close(out_p[0]); close(err_p[0]);
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
                 "too many live children (64): wait on some first");
        xp_last_kind = 8;
        return -8;
    }
    return (s->gen << 32) | (slot_idx + 1);
}

int64_t xprt_proc_pid(int64_t handle) {
    return (int64_t)xp_proc_lookup(handle, "proc_pid")->pid;
}
int64_t xprt_proc_code(void) { return xp_proc_code_tls; }
int64_t xprt_proc_timed_out(void) { return xp_proc_timed_out_tls; }
const char* xprt_proc_stderr(void) {
    return xp_proc_stderr_buf ? xp_proc_stderr_buf : "";
}
int64_t xprt_proc_stderr_len(void) { return (int64_t)xp_proc_stderr_len; }
int64_t xprt_proc_stderr_byte(int64_t i) {
    if (!xp_proc_stderr_buf || i < 0 || (size_t)i >= xp_proc_stderr_len)
        return -1;
    return (int64_t)(unsigned char)xp_proc_stderr_buf[i];
}
static void xp_proc_stderr_setn(const char* s, size_t n) {
    if (xp_proc_stderr_cap < n + 1) {
        size_t cap = n + 64;
        char* nb = (char*)realloc(xp_proc_stderr_buf, cap);
        if (!nb) { xp_proc_stderr_buf = NULL; xp_proc_stderr_cap = 0; return; }
        xp_proc_stderr_buf = nb; xp_proc_stderr_cap = cap;
    }
    memcpy(xp_proc_stderr_buf, s, n);
    xp_proc_stderr_buf[n] = '\0';
    xp_proc_stderr_len = n;
}

static int64_t xp_proc_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}
typedef struct { char* buf; size_t len; size_t cap; } XpProcBuf;
static void xp_proc_buf_add(XpProcBuf* b, const char* p, size_t n) {
    if (b->len + n > b->cap) {
        size_t cap = b->cap ? b->cap : 8192;
        while (cap < b->len + n) cap *= 2;
        char* nb = (char*)realloc(b->buf, cap);
        if (!nb) return;
        b->buf = nb; b->cap = cap;
    }
    memcpy(b->buf + b->len, p, n);
    b->len += n;
}
static void xp_proc_set_nonblock(int fd) {
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0) fcntl(fd, F_SETFL, fl | O_NONBLOCK);
}

/* The communicate engine, shared by communicate (keep output)
 * and wait (discard). Always consumes the slot and reaps the
 * child, even on error, so no zombie or fd leaks on any path.
 * Returns 0 with code/timed_out in the TLS slots, or a kind. */
static int64_t xp_proc_communicate_impl(XpProcSlot* s, const char* data,
                                        int64_t len, int64_t timeout_ms,
                                        int keep) {
    XpProcBuf out = { NULL, 0, 0 }, err = { NULL, 0, 0 };
    size_t written = 0;
    size_t total = (data && len > 0) ? (size_t)len : 0;
    int in_open = s->fd_in >= 0, out_open = s->fd_out >= 0,
        err_open = s->fd_err >= 0;
    int timed_out = 0;
    int64_t deadline = timeout_ms > 0 ? xp_proc_now_ms() + timeout_ms : -1;
    int64_t fail_kind = 0;

    if (in_open) xp_proc_set_nonblock(s->fd_in);
    if (out_open) xp_proc_set_nonblock(s->fd_out);
    if (err_open) xp_proc_set_nonblock(s->fd_err);
    if (total == 0 && in_open) {
        close(s->fd_in); s->fd_in = -1; in_open = 0;
    }
    /* A child that exits before reading stdin must give EPIPE,
     * not kill the parent with SIGPIPE. Restored afterwards. */
    void (*old_pipe)(int) = signal(SIGPIPE, SIG_IGN);

    while (!s->exited || out_open || err_open) {
        if (!s->exited) {
            int status;
            pid_t r = waitpid(s->pid, &status, WNOHANG);
            if (r == s->pid) {
                s->exited = 1; s->code = xp_proc_decode(status);
                if (in_open) { close(s->fd_in); s->fd_in = -1; in_open = 0; }
            } else if (r < 0 && errno != EINTR && errno != ECHILD) {
                fail_kind = xp_fail();
                break;
            } else if (r < 0 && errno == ECHILD) {
                s->exited = 1; s->code = -1;
            }
        }
        if (s->exited && !out_open && !err_open) break;
        /* After a timeout kill, a grandchild may still hold the
         * pipes open; the deadline already fired, so keep the
         * partial output and stop draining rather than hang. */
        if (timed_out && s->exited) break;
        int64_t wait_ms = 100;
        if (deadline >= 0 && !timed_out && !s->exited) {
            int64_t remain = deadline - xp_proc_now_ms();
            if (remain <= 0) {
                kill(s->pid, SIGKILL);
                timed_out = 1;
                if (in_open) { close(s->fd_in); s->fd_in = -1; in_open = 0; }
                continue;
            }
            if (remain < wait_ms) wait_ms = remain;
        }
        struct pollfd pf[3];
        int np = 0, i_in = -1, i_out = -1, i_err = -1;
        if (in_open) {
            i_in = np; pf[np].fd = s->fd_in; pf[np].events = POLLOUT;
            pf[np].revents = 0; np++;
        }
        if (out_open) {
            i_out = np; pf[np].fd = s->fd_out; pf[np].events = POLLIN;
            pf[np].revents = 0; np++;
        }
        if (err_open) {
            i_err = np; pf[np].fd = s->fd_err; pf[np].events = POLLIN;
            pf[np].revents = 0; np++;
        }
        int pr = poll(pf, (nfds_t)np, (int)wait_ms);
        if (pr < 0) {
            if (errno == EINTR) continue;
            fail_kind = xp_fail();
            break;
        }
        char chunk[16384];
        if (i_in >= 0 && pf[i_in].revents) {
            if (pf[i_in].revents & POLLOUT) {
                size_t want = total - written;
                if (want > sizeof(chunk)) want = sizeof(chunk);
                ssize_t n = write(s->fd_in, data + written, want);
                if (n > 0) {
                    written += (size_t)n;
                    if (written >= total) {
                        close(s->fd_in); s->fd_in = -1; in_open = 0;
                    }
                } else if (n < 0 && errno != EAGAIN && errno != EINTR) {
                    close(s->fd_in); s->fd_in = -1; in_open = 0;
                }
            } else {
                close(s->fd_in); s->fd_in = -1; in_open = 0;
            }
        }
        if (i_out >= 0 && pf[i_out].revents) {
            ssize_t n = read(s->fd_out, chunk, sizeof(chunk));
            if (n > 0) { if (keep) xp_proc_buf_add(&out, chunk, (size_t)n); }
            else if (n == 0 || (errno != EAGAIN && errno != EINTR)) {
                close(s->fd_out); s->fd_out = -1; out_open = 0;
            }
        }
        if (i_err >= 0 && pf[i_err].revents) {
            ssize_t n = read(s->fd_err, chunk, sizeof(chunk));
            if (n > 0) { if (keep) xp_proc_buf_add(&err, chunk, (size_t)n); }
            else if (n == 0 || (errno != EAGAIN && errno != EINTR)) {
                close(s->fd_err); s->fd_err = -1; err_open = 0;
            }
        }
    }
    if (!s->exited) {
        if (fail_kind) kill(s->pid, SIGKILL);
        int status;
        while (waitpid(s->pid, &status, 0) < 0 && errno == EINTR) {}
        s->exited = 1; s->code = xp_proc_decode(status);
    }
    signal(SIGPIPE, old_pipe);
    xp_proc_code_tls = s->code;
    xp_proc_timed_out_tls = timed_out;
    if (keep) {
        xp_result_setn(out.buf ? out.buf : "", out.len);
        xp_proc_stderr_setn(err.buf ? err.buf : "", err.len);
    }
    free(out.buf); free(err.buf);
    xp_proc_release(s);
    return fail_kind;
}

int64_t xprt_proc_communicate(int64_t handle, const char* data,
                              int64_t len, int64_t timeout_ms) {
    XpProcSlot* s = xp_proc_lookup(handle, "proc_communicate");
    return xp_proc_communicate_impl(s, data, len, timeout_ms, 1);
}
int64_t xprt_proc_wait(int64_t handle) {
    XpProcSlot* s = xp_proc_lookup(handle, "proc_wait");
    int64_t k = xp_proc_communicate_impl(s, NULL, 0, 0, 0);
    if (k) return -1000 - k;
    return xp_proc_code_tls;
}
int64_t xprt_proc_try_wait(int64_t handle) {
    XpProcSlot* s = xp_proc_lookup(handle, "proc_try_wait");
    if (s->exited) return s->code;
    int status;
    pid_t r;
    do { r = waitpid(s->pid, &status, WNOHANG); }
    while (r < 0 && errno == EINTR);
    if (r == 0) return XP_PROC_RUNNING;
    if (r == s->pid) {
        s->exited = 1; s->code = xp_proc_decode(status);
        return s->code;
    }
    if (errno == ECHILD) { s->exited = 1; s->code = -1; return -1; }
    return XP_PROC_RUNNING;
}
int64_t xprt_proc_kill(int64_t handle, int64_t sig) {
    XpProcSlot* s = xp_proc_lookup(handle, "proc_kill");
    if (s->exited) return 0;
    if (kill(s->pid, (int)sig) == 0) return 1;
    if (errno == ESRCH) return 0;
    return -xp_fail();
}
#else /* _WIN32 / __wasi__: no argv subprocess implementation yet */
void xprt_proc_argv_clear(void) {}
void xprt_proc_argv_push(const char* arg) { (void)arg; }
int64_t xprt_proc_spawn(const char* cwd) {
    (void)cwd;
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
             "process module is POSIX-only on this platform "
             "(use os_exec/os_capture shell forms)");
    xp_last_kind = 8;
    return -8;
}
static void xp_proc_unavail(void) {
    xprt_panic(xprt_str_new(
        "process module is POSIX-only on this platform"));
}
int64_t xprt_proc_pid(int64_t h) { (void)h; xp_proc_unavail(); return -1; }
int64_t xprt_proc_communicate(int64_t h, const char* d, int64_t l,
                              int64_t t) {
    (void)h; (void)d; (void)l; (void)t; xp_proc_unavail(); return 8;
}
int64_t xprt_proc_wait(int64_t h) { (void)h; xp_proc_unavail(); return -1008; }
int64_t xprt_proc_try_wait(int64_t h) { (void)h; xp_proc_unavail(); return 0; }
int64_t xprt_proc_kill(int64_t h, int64_t s) {
    (void)h; (void)s; xp_proc_unavail(); return -8;
}
int64_t xprt_proc_code(void) { return 0; }
int64_t xprt_proc_timed_out(void) { return 0; }
const char* xprt_proc_stderr(void) { return ""; }
int64_t xprt_proc_stderr_len(void) { return 0; }
int64_t xprt_proc_stderr_byte(int64_t i) { (void)i; return -1; }
#endif

// ─────────────────────────────────────────────────────────────
// NET primitives (net stdlib module)
//
// Blocking sockets behind the same status/result contract as
// the fs/sys primitives above: POSIX sockets on Linux/macOS,
// Winsock2 on Windows (_WIN32). One shared implementation; the
// platform layer below absorbs the differences (SOCKET vs int
// fd, closesocket vs close, WSAGetLastError vs errno, DWORD
// millisecond timeouts vs struct timeval, WSAStartup).
//
// Every failure reports through xp_net_sys_fail() /
// xp_net_fail_code() (errno or WSA error -> IoError kind,
// message -> xprt_fs_errmsg()), except name-resolution
// failures, which have no errno: getaddrinfo reports an EAI_*
// code on POSIX (a WSA* code on Windows), so those set kind 11
// (host_not_found) and the gai_strerror text directly. Plain
// argument validation (bad port / byte count) still goes
// through errno + xp_fail() on every platform.
//
// Conventions:
//   * fds and byte counts are returned directly (>= 0), or as
//     -kind on failure; pure status calls return 0 / kind.
//     On Windows the int64 carries the SOCKET value itself.
//   * Received bytes go to the shared result slot (xp_result_setn)
//     and are read back with xprt_fs_result(), immediately — the
//     same discipline as xprt_fs_read. Because a str result is a
//     C string at the language boundary, received data containing
//     NUL bytes is visible to XPhage code only up to the first
//     NUL (the identical, documented io_read limitation).
//   * The peer address ("ip:port") of the most recent accept /
//     udp_recv_from is kept in a net-private slot, read with
//     xprt_net_last_peer().
//   * Sends use MSG_NOSIGNAL where it exists: a closed peer is
//     an Err (connection_closed), never a SIGPIPE process kill.
//     Windows has no SIGPIPE, so there is nothing to suppress.
// ─────────────────────────────────────────────────────────────
#if defined(_WIN32) || defined(__wasi__)
/* winsock2.h / ws2tcpip.h are included at the top of this file,
 * before windows.h (which would otherwise pull in Winsock 1).
 * WASI has no sockets: the xprt_net_* stubs below report kind 8
 * with a named message instead of pretending to connect. */
#else
#include <sys/socket.h>
#include <poll.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>
#include <netdb.h>
#include <unistd.h>
#endif

/* macOS may not expose these under _POSIX_C_SOURCE even with
 * _DARWIN_C_SOURCE on some SDKs; values are the POSIX ones.
 * (Winsock's ws2tcpip.h defines both as well.) */
#ifndef NI_MAXHOST
  #define NI_MAXHOST 1025
#endif
#ifndef NI_MAXSERV
  #define NI_MAXSERV 32
#endif

/* macOS has no MSG_NOSIGNAL send flag; the equivalent is the
 * SO_NOSIGPIPE socket option, set per-socket at creation/accept
 * time by xp_net_no_sigpipe() below. On Linux this is a no-op
 * and sends keep using MSG_NOSIGNAL exactly as before. Windows
 * has neither SIGPIPE nor the flag. */
#ifndef MSG_NOSIGNAL
  #define MSG_NOSIGNAL 0
#endif
#ifndef MSG_DONTWAIT
  #define MSG_DONTWAIT 0
#endif

static XP_TLS char xp_net_peer_buf[128] = "";

const char* xprt_net_last_peer(void) { return xp_net_peer_buf; }

/* Failure with an explicit kind and message (no errno involved). */
static int64_t xp_net_fail(int64_t kind, const char* msg) {
    snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "%s", msg ? msg : "network error");
    xp_last_kind = kind;
    return kind;
}

#ifdef __wasi__
typedef int xp_sock_t;
static int xp_net_close_sock(xp_sock_t s) { (void)s; return 0; }
static int64_t xp_net_unavailable(void) {
    return -xp_net_fail(8, "networking is not available in the WASI sandbox");
}
int64_t xprt_net_resolve(const char* host) { (void)host; return xp_net_unavailable(); }
int64_t xprt_net_tcp_connect(const char* host, int64_t port) { (void)host; (void)port; return xp_net_unavailable(); }
int64_t xprt_net_tcp_listen(const char* host, int64_t port) { (void)host; (void)port; return xp_net_unavailable(); }
int64_t xprt_net_accept(int64_t fd) { (void)fd; return xp_net_unavailable(); }
int64_t xprt_net_local_port(int64_t fd) { (void)fd; return xp_net_unavailable(); }
int64_t xprt_net_local_addr(int64_t fd) { (void)fd; return xp_net_unavailable(); }
int64_t xprt_net_peer_addr(int64_t fd) { (void)fd; return xp_net_unavailable(); }
int64_t xprt_net_send(int64_t fd, const char* data) { (void)fd; (void)data; return xp_net_unavailable(); }
int64_t xprt_net_send_len(int64_t fd, const char* data, int64_t len) { (void)fd; (void)data; (void)len; return xp_net_unavailable(); }
int64_t xprt_net_recv(int64_t fd, int64_t max) { (void)fd; (void)max; return xp_net_unavailable(); }
int64_t xprt_net_close(int64_t fd) { (void)fd; return 0; }
int64_t xprt_net_set_timeouts(int64_t fd, int64_t r, int64_t w) { (void)fd; (void)r; (void)w; return xp_net_unavailable(); }
int64_t xprt_net_set_nonblocking(int64_t fd, int64_t on) { (void)fd; (void)on; return xp_net_unavailable(); }
int64_t xprt_net_wait(int64_t fd, int64_t events, int64_t timeout_ms) { (void)fd; (void)events; (void)timeout_ms; return xp_net_unavailable(); }
int64_t xprt_net_udp_socket(void) { return xp_net_unavailable(); }
int64_t xprt_net_udp_bind(const char* host, int64_t port) { (void)host; (void)port; return xp_net_unavailable(); }
int64_t xprt_net_udp_send_to(int64_t fd, const char* host, int64_t port, const char* data) { (void)fd; (void)host; (void)port; (void)data; return xp_net_unavailable(); }
int64_t xprt_net_udp_send_to_len(int64_t fd, const char* host, int64_t port, const char* data, int64_t len) { (void)fd; (void)host; (void)port; (void)data; (void)len; return xp_net_unavailable(); }
int64_t xprt_net_udp_recv_from(int64_t fd, int64_t max) { (void)fd; (void)max; return xp_net_unavailable(); }
int64_t xprt_net_set_option(int64_t fd, int64_t opt, int64_t val) { (void)fd; (void)opt; (void)val; return xp_net_unavailable(); }
#else
/* ── Platform layer ──────────────────────────────────────────
 * xp_sock_t is the native socket handle; the public int64 fd
 * carries it unchanged. xp_net_last_error() / xp_net_fail_code()
 * are the errno / WSAGetLastError pair: capture the code
 * immediately after the failing call, report it later.
 * xp_net_init() is WSAStartup on Windows (lazy, once, via
 * INIT_ONCE so it is safe from any thread; a failed startup is
 * retried on the next call) and a no-op on POSIX. It returns
 * 0 or an IoError kind. Every public primitive calls it. */
#ifdef _WIN32
typedef SOCKET xp_sock_t;
typedef int xp_sock_len_t;   /* Winsock send/recv lengths are int */
#define XP_SOCK_OK(s) ((s) != INVALID_SOCKET)
#define XP_NET_ECONNREFUSED WSAECONNREFUSED
#define XP_NET_EGENERIC WSASYSCALLFAILURE

static int xp_net_close_sock(xp_sock_t s) { return closesocket(s); }
static int xp_net_last_error(void) { return WSAGetLastError(); }

static int64_t xp_net_kind_from_wsa(int e) {
    switch (e) {
        case WSAECONNREFUSED: return 9;
        /* SO_RCVTIMEO/SO_SNDTIMEO expiry reports WSAETIMEDOUT;
         * WSAEWOULDBLOCK is the would-block twin of EAGAIN. */
        case WSAETIMEDOUT: case WSAEWOULDBLOCK: return 10;
        case WSAHOST_NOT_FOUND: case WSANO_DATA:
        case WSATRY_AGAIN: case WSANO_RECOVERY: return 11;
        case WSAECONNRESET: case WSAECONNABORTED:
        case WSAESHUTDOWN: case WSAENOTCONN: return 12;
        case WSAEACCES: return 2;  /* no WSAEPERM in Winsock */
        case WSAEINVAL: case WSAENAMETOOLONG: return 7;
        default: return 8;
    }
}
static int64_t xp_net_fail_code(int e) {
    char* msg = NULL;
    DWORD n = FormatMessageA(
        FORMAT_MESSAGE_ALLOCATE_BUFFER | FORMAT_MESSAGE_FROM_SYSTEM |
        FORMAT_MESSAGE_IGNORE_INSERTS,
        NULL, (DWORD)e, 0, (LPSTR)&msg, 0, NULL);
    if (n > 0 && msg) {
        /* FormatMessage text ends with "\r\n" (and often a '.'). */
        while (n > 0 && (msg[n - 1] == '\r' || msg[n - 1] == '\n' ||
                         msg[n - 1] == '.'))
            msg[--n] = '\0';
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "%s", msg);
        LocalFree(msg);
    } else {
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf),
                 "Winsock error %d", e);
    }
    xp_last_kind = xp_net_kind_from_wsa(e);
    return xp_last_kind;
}
static int64_t xp_net_sys_fail(void) {
    return xp_net_fail_code(WSAGetLastError());
}

static int xp_wsa_startup_err = 0;
static BOOL CALLBACK xp_net_wsa_init_once(PINIT_ONCE once, PVOID param,
                                          PVOID* ctx) {
    (void)once; (void)param; (void)ctx;
    WSADATA wsa;
    xp_wsa_startup_err = WSAStartup(MAKEWORD(2, 2), &wsa);
    return xp_wsa_startup_err == 0;
}
static int64_t xp_net_init(void) {
    static INIT_ONCE once = INIT_ONCE_STATIC_INIT;
    if (InitOnceExecuteOnce(&once, xp_net_wsa_init_once, NULL, NULL))
        return 0;
    return xp_net_fail_code(xp_wsa_startup_err
                                ? xp_wsa_startup_err
                                : WSASYSNOTREADY);
}
static void xp_net_no_sigpipe(xp_sock_t s) { (void)s; }
#else
typedef int xp_sock_t;
typedef size_t xp_sock_len_t;
#define XP_SOCK_OK(s) ((s) >= 0)
#define XP_NET_ECONNREFUSED ECONNREFUSED
#define XP_NET_EGENERIC EIO

static int xp_net_close_sock(xp_sock_t s) { return close(s); }
static int xp_net_last_error(void) { return errno; }
static int64_t xp_net_fail_code(int e) { errno = e; return xp_fail(); }
static int64_t xp_net_sys_fail(void) { return xp_fail(); }
static int64_t xp_net_init(void) { return 0; }
static void xp_net_no_sigpipe(xp_sock_t fd) {
#ifdef SO_NOSIGPIPE
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#else
    (void)fd;
#endif
}
#endif

/* gai_strerror maps to the wide-char gai_strerrorW under UNICODE
 * on Windows; the errmsg slot is narrow, so pin the A variant. */
static const char* xp_net_gai_strerror(int gai) {
#ifdef _WIN32
    return gai_strerrorA(gai);
#else
    return gai_strerror(gai);
#endif
}

static int xp_net_check_port(int64_t port) {
    return port >= 0 && port <= 65535;
}

/* Resolve host:port into a sockaddr. service is the decimal port
 * string. ai_flags are added to the hints. Returns 0 on success
 * (first result copied to out/outlen, family to *family) or an
 * IoError kind: 7 for a bad port/empty host, 11 when the name
 * does not resolve. Callers must have run xp_net_init(). */
static int64_t xp_net_resolve(const char* host, int64_t port, int socktype,
                              int ai_flags, struct sockaddr_storage* out,
                              socklen_t* outlen, int* family) {
    if (!xp_net_check_port(port)) { errno = EINVAL; return xp_fail(); }
    if (!host || !*host) { errno = EINVAL; return xp_fail(); }
    char svc[16];
    snprintf(svc, sizeof(svc), "%lld", (long long)port);
    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = socktype;
    hints.ai_flags = ai_flags;
    struct addrinfo* res = NULL;
    int gai = getaddrinfo(host, svc, &hints, &res);
    if (gai != 0 || !res) {
        if (res) freeaddrinfo(res);
        return xp_net_fail(11, xp_net_gai_strerror(gai));
    }
    memcpy(out, res->ai_addr, res->ai_addrlen);
    *outlen = (socklen_t)res->ai_addrlen;
    *family = res->ai_family;
    freeaddrinfo(res);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* "ip:port" for a sockaddr, into buf. */
static void xp_net_addr_str(const struct sockaddr* sa, char* buf, size_t cap) {
    char ip[NI_MAXHOST];
    char svc[NI_MAXSERV];
    if (getnameinfo(sa, (socklen_t)((sa->sa_family == AF_INET6) ? sizeof(struct sockaddr_in6) : sizeof(struct sockaddr_in)),
                    ip, sizeof(ip), svc, sizeof(svc),
                    NI_NUMERICHOST | NI_NUMERICSERV) != 0) {
        snprintf(buf, cap, "");
        return;
    }
    if (sa->sa_family == AF_INET6) snprintf(buf, cap, "[%s]:%s", ip, svc);
    else snprintf(buf, cap, "%s:%s", ip, svc);
}

int64_t xprt_net_resolve(const char* host) {
    int64_t ist = xp_net_init();
    if (ist != 0) return ist;
    struct sockaddr_storage ss; socklen_t sl; int fam;
    int64_t st = xp_net_resolve(host, 0, SOCK_STREAM, 0, &ss, &sl, &fam);
    if (st != 0) return st;
    char buf[128];
    xp_net_addr_str((const struct sockaddr*)&ss, buf, sizeof(buf));
    /* The result slot carries just the address (strip :port / brackets). */
    if (buf[0] == '[') {
        char* close_b = strchr(buf, ']');
        if (close_b) {
            xp_result_setn(buf + 1, (size_t)(close_b - (buf + 1)));
            return 0;
        }
    }
    char* colon = strrchr(buf, ':');
    if (colon) *colon = '\0';
    xp_result_set(buf);
    return 0;
}

int64_t xprt_net_tcp_connect(const char* host, int64_t port) {
    if (!xp_net_check_port(port) || port == 0) { errno = EINVAL; return -xp_fail(); }
    if (!host || !*host) { errno = EINVAL; return -xp_fail(); }
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    char svc[16];
    snprintf(svc, sizeof(svc), "%lld", (long long)port);
    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    struct addrinfo* res = NULL;
    int gai = getaddrinfo(host, svc, &hints, &res);
    if (gai != 0 || !res) {
        if (res) freeaddrinfo(res);
        return -xp_net_fail(11, xp_net_gai_strerror(gai));
    }
    int64_t out = -1;
    int saved = 0;
    for (struct addrinfo* ai = res; ai; ai = ai->ai_next) {
        xp_sock_t fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (!XP_SOCK_OK(fd)) { saved = xp_net_last_error(); continue; }
        xp_net_no_sigpipe(fd);
        if (connect(fd, ai->ai_addr, (socklen_t)ai->ai_addrlen) == 0) {
#ifndef _WIN32
            /* DragonFly can report connect() success to a closed
             * loopback port and reset immediately after; SO_ERROR
             * carries the refusal. */
            int so_err = 0;
            socklen_t so_len = sizeof(so_err);
            if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &so_len) == 0
                && so_err != 0) {
                saved = so_err;
                xp_net_close_sock(fd);
                continue;
            }
            struct pollfd pfd;
            pfd.fd = fd;
            pfd.events = POLLIN;
            pfd.revents = 0;
#ifdef __DragonFly__
            /* The reset can lag connect() by a scheduling quantum
             * there; give it a brief window to surface. */
            int poll_ms = 250;
#else
            int poll_ms = 0;
#endif
            if (poll(&pfd, 1, poll_ms) > 0
                && (pfd.revents & (POLLERR | POLLHUP))) {
                /* POLLIN can ride along with the reset on
                 * DragonFly; peek to tell a dead socket (EOF /
                 * ECONNRESET, no data) from a live peer that
                 * already sent bytes. */
                char peek;
                ssize_t pr = recv(fd, &peek, 1, MSG_PEEK | MSG_DONTWAIT);
                if (pr <= 0) {
                    saved = ECONNRESET;
                    xp_net_close_sock(fd);
                    continue;
                }
            }
#endif
            out = (int64_t)fd;
            break;
        }
        saved = xp_net_last_error();
        xp_net_close_sock(fd);
    }
    freeaddrinfo(res);
    if (out < 0) {
#ifndef _WIN32
        /* DragonFly reports a refused loopback connect as
         * ECONNRESET; at connect time that is a refusal, not a
         * mid-stream close. */
        if (saved == ECONNRESET || saved == ECONNABORTED || saved == EPIPE)
            return -xp_net_fail(9, "connection refused");
#endif
        return -xp_net_fail_code(saved ? saved : XP_NET_ECONNREFUSED);
    }
    xp_errmsg_buf[0] = '\0';
    return out;
}

int64_t xprt_net_tcp_listen(const char* host, int64_t port) {
    if (!xp_net_check_port(port)) { errno = EINVAL; return -xp_fail(); }
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    char svc[16];
    snprintf(svc, sizeof(svc), "%lld", (long long)port);
    struct addrinfo hints;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = AI_PASSIVE;
    struct addrinfo* res = NULL;
    int gai = getaddrinfo((host && *host) ? host : NULL, svc, &hints, &res);
    if (gai != 0 || !res) {
        if (res) freeaddrinfo(res);
        return -xp_net_fail(11, xp_net_gai_strerror(gai));
    }
    int64_t out = -1;
    int saved = 0;
    for (struct addrinfo* ai = res; ai; ai = ai->ai_next) {
        xp_sock_t fd = socket(ai->ai_family, ai->ai_socktype, ai->ai_protocol);
        if (!XP_SOCK_OK(fd)) { saved = xp_net_last_error(); continue; }
        xp_net_no_sigpipe(fd);
#ifndef _WIN32
        /* SO_REUSEADDR only on POSIX: on Windows it does not mean
         * "rebind a TIME_WAIT port", it lets another socket bind
         * the same address/port outright (hijack), so Windows
         * listeners keep the exclusive default (as Rust std does). */
        {
            int one = 1;
            setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        }
#endif
        if (bind(fd, ai->ai_addr, (socklen_t)ai->ai_addrlen) == 0 &&
            listen(fd, 32) == 0) {
            out = (int64_t)fd;
            break;
        }
        saved = xp_net_last_error();
        xp_net_close_sock(fd);
    }
    freeaddrinfo(res);
    if (out < 0)
        return -xp_net_fail_code(saved ? saved : XP_NET_EGENERIC);
    xp_errmsg_buf[0] = '\0';
    return out;
}

int64_t xprt_net_accept(int64_t fd) {
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    struct sockaddr_storage ss;
    socklen_t sl = sizeof(ss);
    xp_sock_t c = accept((xp_sock_t)fd, (struct sockaddr*)&ss, &sl);
    if (!XP_SOCK_OK(c)) return -xp_net_sys_fail();
    xp_net_no_sigpipe(c);
    xp_net_addr_str((const struct sockaddr*)&ss, xp_net_peer_buf, sizeof(xp_net_peer_buf));
    xp_errmsg_buf[0] = '\0';
    return (int64_t)c;
}

/* Shared by local_addr / peer_addr: status + "ip:port" result. */
static int64_t xp_net_addr_of(int64_t fd, int peer) {
    int64_t ist = xp_net_init();
    if (ist != 0) return ist;
    struct sockaddr_storage ss;
    socklen_t sl = sizeof(ss);
    int r = peer ? getpeername((xp_sock_t)fd, (struct sockaddr*)&ss, &sl)
                 : getsockname((xp_sock_t)fd, (struct sockaddr*)&ss, &sl);
    if (r != 0) return xp_net_sys_fail();
    char buf[128];
    xp_net_addr_str((const struct sockaddr*)&ss, buf, sizeof(buf));
    xp_result_set(buf);
    xp_errmsg_buf[0] = '\0';
    return 0;
}
int64_t xprt_net_local_addr(int64_t fd) { return xp_net_addr_of(fd, 0); }
int64_t xprt_net_peer_addr(int64_t fd)  { return xp_net_addr_of(fd, 1); }

int64_t xprt_net_local_port(int64_t fd) {
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    struct sockaddr_storage ss;
    socklen_t sl = sizeof(ss);
    if (getsockname((xp_sock_t)fd, (struct sockaddr*)&ss, &sl) != 0)
        return -xp_net_sys_fail();
    int64_t p;
    if (ss.ss_family == AF_INET6) p = ntohs(((const struct sockaddr_in6*)&ss)->sin6_port);
    else p = ntohs(((const struct sockaddr_in*)&ss)->sin_port);
    xp_errmsg_buf[0] = '\0';
    return p;
}

int64_t xprt_net_send_len(int64_t fd, const char* data, int64_t len) {
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    if (!data) data = "";
    if (len < 0) { errno = EINVAL; return -xp_fail(); }
    size_t n = (size_t)len;
    if (n == 0) return 0;
#ifdef _WIN32
    /* Winsock send() takes an int length. */
    if (n > 0x7fffffffu) { errno = EINVAL; return -xp_fail(); }
#endif
    int64_t w = send((xp_sock_t)fd, data, (xp_sock_len_t)n, MSG_NOSIGNAL);
    if (w < 0) return -xp_net_sys_fail();
    xp_errmsg_buf[0] = '\0';
    return w;
}
int64_t xprt_net_send(int64_t fd, const char* data) {
    return xprt_net_send_len(fd, data, data ? (int64_t)strlen(data) : 0);
}

/* > 0: bytes received (also in the result slot). 0: orderly EOF
 * (TCP peer closed its side). < 0: -kind. */
int64_t xprt_net_recv(int64_t fd, int64_t max) {
    if (max <= 0 || max > (64 << 20)) { errno = EINVAL; return -xp_fail(); }
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    char* buf = (char*)malloc((size_t)max);
    if (!buf) { errno = ENOMEM; return -xp_fail(); }
    int64_t r = recv((xp_sock_t)fd, buf, (xp_sock_len_t)max, 0);
    if (r < 0) { int e = xp_net_last_error(); free(buf); return -xp_net_fail_code(e); }
    if (r == 0) { free(buf); xp_errmsg_buf[0] = '\0'; return 0; }
    xp_result_setn(buf, (size_t)r);
    free(buf);
    xp_errmsg_buf[0] = '\0';
    return r;
}

int64_t xprt_net_close(int64_t fd) {
    int64_t ist = xp_net_init();
    if (ist != 0) return ist;
    if (xp_net_close_sock((xp_sock_t)fd) != 0) return xp_net_sys_fail();
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_net_set_timeouts(int64_t fd, int64_t recv_ms, int64_t send_ms) {
    if (recv_ms < 0 || send_ms < 0) { errno = EINVAL; return xp_fail(); }
    int64_t ist = xp_net_init();
    if (ist != 0) return ist;
#ifdef _WIN32
    /* Winsock timeouts are a DWORD of milliseconds (0 = block
     * forever, exactly like a zero timeval on POSIX). Clamp
     * rather than wrap for absurd inputs. */
    DWORD rv = recv_ms > 0xfffffffeLL ? 0xfffffffeu : (DWORD)recv_ms;
    DWORD sv = send_ms > 0xfffffffeLL ? 0xfffffffeu : (DWORD)send_ms;
    if (setsockopt((xp_sock_t)fd, SOL_SOCKET, SO_RCVTIMEO,
                   (const char*)&rv, sizeof(rv)) != 0)
        return xp_net_sys_fail();
    if (setsockopt((xp_sock_t)fd, SOL_SOCKET, SO_SNDTIMEO,
                   (const char*)&sv, sizeof(sv)) != 0)
        return xp_net_sys_fail();
#else
    struct timeval rv, sv;
    rv.tv_sec = (time_t)(recv_ms / 1000); rv.tv_usec = (suseconds_t)((recv_ms % 1000) * 1000);
    sv.tv_sec = (time_t)(send_ms / 1000); sv.tv_usec = (suseconds_t)((send_ms % 1000) * 1000);
    if (setsockopt((xp_sock_t)fd, SOL_SOCKET, SO_RCVTIMEO, &rv, sizeof(rv)) != 0) return xp_net_sys_fail();
    if (setsockopt((xp_sock_t)fd, SOL_SOCKET, SO_SNDTIMEO, &sv, sizeof(sv)) != 0) return xp_net_sys_fail();
#endif
    xp_errmsg_buf[0] = '\0';
    return 0;
}


int64_t xprt_net_set_nonblocking(int64_t fd, int64_t on) {
    int64_t ist = xp_net_init();
    if (ist != 0) return ist;
#ifdef _WIN32
    u_long mode = on ? 1 : 0;
    if (ioctlsocket((xp_sock_t)fd, FIONBIO, &mode) != 0)
        return xp_net_sys_fail();
#else
    int flags = fcntl((int)fd, F_GETFL, 0);
    if (flags < 0) return xp_net_sys_fail();
    int want = on ? (flags | O_NONBLOCK) : (flags & ~O_NONBLOCK);
    if (want != flags && fcntl((int)fd, F_SETFL, want) != 0)
        return xp_net_sys_fail();
#endif
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_net_wait(int64_t fd, int64_t events, int64_t timeout_ms) {
    if (events <= 0 || (events & ~3) != 0 || timeout_ms < -1) {
        errno = EINVAL; return -xp_fail();
    }
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    int tmo = timeout_ms > 0x7fffffffLL ? 0x7fffffff : (int)timeout_ms;
#ifdef _WIN32
    WSAPOLLFD pfd;
    pfd.fd = (SOCKET)fd;
    pfd.events = (SHORT)((events & 1 ? POLLRDNORM : 0) |
                         (events & 2 ? POLLWRNORM : 0));
    pfd.revents = 0;
    int r = WSAPoll(&pfd, 1, tmo);
    if (r < 0) return -xp_net_sys_fail();
    if (r == 0) return 0;
    int64_t ready = 0;
    if (pfd.revents & (POLLRDNORM | POLLHUP | POLLERR)) ready |= 1;
    if (pfd.revents & (POLLWRNORM | POLLERR)) ready |= 2;
    return ready & events ? ready : (pfd.revents ? events : 0);
#else
    struct pollfd pfd;
    pfd.fd = (int)fd;
    pfd.events = (short)((events & 1 ? POLLIN : 0) |
                         (events & 2 ? POLLOUT : 0));
    pfd.revents = 0;
    int r;
    do { r = poll(&pfd, 1, tmo); } while (r < 0 && errno == EINTR);
    if (r < 0) return -xp_net_sys_fail();
    if (r == 0) return 0;
    int64_t ready = 0;
    if (pfd.revents & (POLLIN | POLLHUP | POLLERR)) ready |= 1;
    if (pfd.revents & (POLLOUT | POLLERR)) ready |= 2;
    /* HUP/ERR wake the waiter even for the other direction so the
       following recv/send reports the real error instead of the
       caller waiting forever. */
    return ready & events ? ready : (pfd.revents ? events : 0);
#endif
}

/* Socket options: 1 = TCP_NODELAY (Nagle off, latency), 2 =
 * SO_KEEPALIVE (dead-peer detection). val is 0/1. */
int64_t xprt_net_set_option(int64_t fd, int64_t opt, int64_t val) {
    int64_t ist = xp_net_init();
    if (ist != 0) return ist;
    int v = val ? 1 : 0;
    int level, name;
    if (opt == 1) { level = IPPROTO_TCP; name = TCP_NODELAY; }
    else if (opt == 2) { level = SOL_SOCKET; name = SO_KEEPALIVE; }
    else { errno = EINVAL; return xp_fail(); }
#ifdef _WIN32
    if (setsockopt((xp_sock_t)fd, level, name, (const char*)&v, sizeof(v)) != 0)
        return xp_net_sys_fail();
#else
    if (setsockopt((xp_sock_t)fd, level, name, &v, sizeof(v)) != 0)
        return xp_net_sys_fail();
#endif
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_net_udp_socket(void) {
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    xp_sock_t fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (!XP_SOCK_OK(fd)) return -xp_net_sys_fail();
    xp_net_no_sigpipe(fd);
    xp_errmsg_buf[0] = '\0';
    return (int64_t)fd;
}

int64_t xprt_net_udp_bind(const char* host, int64_t port) {
    if (!xp_net_check_port(port)) { errno = EINVAL; return -xp_fail(); }
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    struct sockaddr_storage ss; socklen_t sl; int fam;
    const char* h = (host && *host) ? host : "0.0.0.0";
    int64_t st = xp_net_resolve(h, port, SOCK_DGRAM, 0, &ss, &sl, &fam);
    if (st != 0) return -(int64_t)st;
    xp_sock_t fd = socket(fam, SOCK_DGRAM, 0);
    if (!XP_SOCK_OK(fd)) return -xp_net_sys_fail();
    xp_net_no_sigpipe(fd);
    if (bind(fd, (const struct sockaddr*)&ss, sl) != 0) {
        int e = xp_net_last_error();
        xp_net_close_sock(fd);
        return -xp_net_fail_code(e);
    }
    xp_errmsg_buf[0] = '\0';
    return (int64_t)fd;
}

int64_t xprt_net_udp_send_to_len(int64_t fd, const char* host, int64_t port, const char* data, int64_t len) {
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    struct sockaddr_storage ss; socklen_t sl; int fam;
    int64_t st = xp_net_resolve(host, port, SOCK_DGRAM, 0, &ss, &sl, &fam);
    if (st != 0) return -(int64_t)st;
    if (!data) data = "";
    if (len < 0) { errno = EINVAL; return -xp_fail(); }
#ifdef _WIN32
    /* Plain sendto: Winsock has no unconnected-sendto rejection
     * to work around (that is the POSIX sandbox quirk below),
     * and disconnecting a UDP socket is not portable there. */
    size_t n = (size_t)len;
    if (n > 0x7fffffffu) { errno = EINVAL; return -xp_fail(); }
    int64_t w = sendto((xp_sock_t)fd, data, (int)n, 0,
                       (const struct sockaddr*)&ss, sl);
    if (w < 0) return -xp_net_sys_fail();
    xp_errmsg_buf[0] = '\0';
    return w;
#elif !defined(__linux__)
    /* Plain sendto on the BSDs/macOS: the connect+disconnect
     * workaround below loses replies on FreeBSD. */
    int64_t w = sendto((xp_sock_t)fd, data, (xp_sock_len_t)len, 0,
                       (const struct sockaddr*)&ss, sl);
    if (w < 0) return -xp_net_sys_fail();
    xp_errmsg_buf[0] = '\0';
    return w;
#else
    /* Implemented as connect + send + disconnect, NOT sendto:
     * some sandboxed network stacks (including the one this
     * runtime's own test environment runs in) reject an
     * unconnected sendto() with EPERM while accepting the
     * identical datagram via a connected socket. The observable
     * semantics are sendto's: the datagram goes to the named
     * destination, the local binding is unchanged (an unbound
     * socket gets the same ephemeral port either way), and the
     * socket is disconnected again before returning, so a later
     * recv_from still accepts any sender. */
    if (connect((xp_sock_t)fd, (const struct sockaddr*)&ss, sl) != 0)
        return -xp_net_sys_fail();
    /* The local binding as connected (an unbound socket has its
     * ephemeral port by now). Some netstacks DROP the local
     * binding when a UDP socket is disconnected (observed in this
     * runtime's sandbox: getsockname reports port 0 afterwards,
     * and replies to the ephemeral port are lost); others keep
     * it. After disconnecting, restore the binding if it went
     * away, so the socket is exactly as usable as before. */
    struct sockaddr_storage local;
    socklen_t llen = sizeof(local);
    int have_local = getsockname((xp_sock_t)fd, (struct sockaddr*)&local, &llen) == 0;
    int64_t w = send((xp_sock_t)fd, data, (xp_sock_len_t)len, MSG_NOSIGNAL);
    int saved = xp_net_last_error();
    struct sockaddr unspec;
    memset(&unspec, 0, sizeof(unspec));
    unspec.sa_family = AF_UNSPEC;
    (void)connect((xp_sock_t)fd, &unspec, (socklen_t)sizeof(unspec));
    if (w < 0) return -xp_net_fail_code(saved);
    if (have_local) {
        struct sockaddr_storage now;
        socklen_t nlen = sizeof(now);
        uint16_t want = (local.ss_family == AF_INET6)
            ? ((const struct sockaddr_in6*)&local)->sin6_port
            : ((const struct sockaddr_in*)&local)->sin_port;
        uint16_t have = 0;
        if (getsockname((xp_sock_t)fd, (struct sockaddr*)&now, &nlen) == 0)
            have = (now.ss_family == AF_INET6)
                ? ((const struct sockaddr_in6*)&now)->sin6_port
                : ((const struct sockaddr_in*)&now)->sin_port;
        if (want != 0 && have != want) {
            if (bind((xp_sock_t)fd, (const struct sockaddr*)&local, llen) != 0)
                return -xp_net_sys_fail();
        }
    }
    xp_errmsg_buf[0] = '\0';
    return w;
#endif
}

int64_t xprt_net_udp_send_to(int64_t fd, const char* host, int64_t port, const char* data) {
    return xprt_net_udp_send_to_len(fd, host, port, data, data ? (int64_t)strlen(data) : 0);
}

/* >= 0: datagram bytes received (data in the result slot, sender
 * "ip:port" in the peer slot). < 0: -kind. A zero-length datagram
 * is a legal 0 here — UDP has no EOF. Note a Windows difference:
 * a datagram larger than max fails with WSAEMSGSIZE (kind 8)
 * instead of being truncated as on POSIX. */
int64_t xprt_net_udp_recv_from(int64_t fd, int64_t max) {
    if (max <= 0 || max > (64 << 20)) { errno = EINVAL; return -xp_fail(); }
    int64_t ist = xp_net_init();
    if (ist != 0) return -ist;
    /* An unbound UDP socket: POSIX recvfrom implicitly binds an
     * ephemeral port and then blocks (so SO_RCVTIMEO expiry is
     * EAGAIN -> kind 10), but Winsock recvfrom on an unbound
     * socket fails immediately with WSAEINVAL (kind 7) — the
     * timeout never gets a chance to expire. There is no API to
     * bind an existing socket later (udp_bind creates its own),
     * so bind the ephemeral wildcard here, exactly what POSIX
     * would have done implicitly, on every platform. */
    {
        struct sockaddr_storage local;
        socklen_t llen = sizeof(local);
        int fam = AF_INET; /* udp_socket() sockets are AF_INET */
        int unbound;
        if (getsockname((xp_sock_t)fd, (struct sockaddr*)&local, &llen) == 0) {
            uint16_t bound_port = (local.ss_family == AF_INET6)
                ? ((const struct sockaddr_in6*)&local)->sin6_port
                : ((const struct sockaddr_in*)&local)->sin_port;
            fam = local.ss_family;
            unbound = (bound_port == 0);
        } else {
            /* Winsock getsockname on an unbound socket FAILS with
             * WSAEINVAL ("The socket has not been bound to an
             * address with bind" -- Microsoft docs), where POSIX
             * succeeds and reports port 0. So a getsockname
             * failure here means unbound, not an error to report:
             * the only sockets that can reach recv unbound are
             * udp_socket() ones (AF_INET); a udp_bind() socket is
             * bound and its getsockname succeeds. If fd is not a
             * socket at all, the bind below fails and its kind is
             * returned instead. */
            unbound = 1;
        }
        if (unbound) {
            struct sockaddr_storage wild;
            socklen_t wlen;
            memset(&wild, 0, sizeof(wild));
            if (fam == AF_INET6) {
                struct sockaddr_in6* a6 = (struct sockaddr_in6*)&wild;
                a6->sin6_family = AF_INET6;
                a6->sin6_addr = in6addr_any;
                a6->sin6_port = 0;
                wlen = sizeof(*a6);
            } else {
                struct sockaddr_in* a4 = (struct sockaddr_in*)&wild;
                a4->sin_family = AF_INET;
                a4->sin_addr.s_addr = INADDR_ANY;
                a4->sin_port = 0;
                wlen = sizeof(*a4);
            }
            if (bind((xp_sock_t)fd, (const struct sockaddr*)&wild, wlen) != 0)
                return -xp_net_sys_fail();
        }
    }
    char* buf = (char*)malloc((size_t)max);
    if (!buf) { errno = ENOMEM; return -xp_fail(); }
    struct sockaddr_storage ss;
    socklen_t sl = sizeof(ss);
    int64_t r = recvfrom((xp_sock_t)fd, buf, (xp_sock_len_t)max, 0,
                         (struct sockaddr*)&ss, &sl);
    if (r < 0) { int e = xp_net_last_error(); free(buf); return -xp_net_fail_code(e); }
    xp_result_setn(buf, (size_t)r);
    free(buf);
    xp_net_addr_str((const struct sockaddr*)&ss, xp_net_peer_buf, sizeof(xp_net_peer_buf));
    xp_errmsg_buf[0] = '\0';
    return r;
}
#endif /* !__wasi__ net implementation */

/* ─────────────────────────────────────────────────────────────
 * TLS via OpenSSL — NEVER hand-rolled crypto.
 *
 * OpenSSL is loaded at RUNTIME (dlopen / LoadLibrary) rather
 * than linked: generated programs must not fail to link or
 * start on a machine without OpenSSL development packages, and
 * each platform ships the library under a different name
 * (libssl.so.4/.so.3, libssl-4-x64.dll/libssl-3-x64.dll,
 * Homebrew's libssl.4.dylib/libssl.3.dylib). OpenSSL 3 and 4
 * are both supported: every symbol resolved below is a
 * non-deprecated high-level API present in both (OpenSSL 4
 * removed only fixed-version methods, engines, ERR_get_state
 * etc., none of which are used here).
 * If no OpenSSL is found, TLS calls fail loudly with kind 13
 * (tls_error) naming what was tried — never a silent stub.
 *
 * Client verification is ON unless the caller explicitly asks
 * for the insecure variant: SNI is set, the peer certificate
 * is verified against the system CA store (or a caller CA
 * file), and the hostname is checked (SSL_set1_host).
 * ───────────────────────────────────────────────────────────── */
#if !defined(_WIN32) && !defined(__wasi__)
#include <dlfcn.h>
#endif

typedef void xp_ssl_ctx;
typedef void xp_ssl;
typedef void xp_ssl_method;

static struct {
    int tried;
    int loaded;
    const xp_ssl_method* (*TLS_client_method)(void);
    const xp_ssl_method* (*TLS_server_method)(void);
    xp_ssl_ctx* (*SSL_CTX_new)(const xp_ssl_method*);
    void (*SSL_CTX_free)(xp_ssl_ctx*);
    void (*SSL_CTX_set_verify)(xp_ssl_ctx*, int, void*);
    int (*SSL_CTX_set_default_verify_paths)(xp_ssl_ctx*);
    int (*SSL_CTX_load_verify_locations)(xp_ssl_ctx*, const char*, const char*);
    int (*SSL_CTX_use_certificate_chain_file)(xp_ssl_ctx*, const char*);
    int (*SSL_CTX_use_PrivateKey_file)(xp_ssl_ctx*, const char*, int);
    int (*SSL_CTX_check_private_key)(const xp_ssl_ctx*);
    xp_ssl* (*SSL_new)(xp_ssl_ctx*);
    void (*SSL_free)(xp_ssl*);
    int (*SSL_set_fd)(xp_ssl*, int);
    int (*SSL_connect)(xp_ssl*);
    int (*SSL_accept)(xp_ssl*);
    int (*SSL_read)(xp_ssl*, void*, int);
    int (*SSL_write)(xp_ssl*, const void*, int);
    int (*SSL_shutdown)(xp_ssl*);
    int (*SSL_get_error)(const xp_ssl*, int);
    long (*SSL_ctrl)(xp_ssl*, int, long, void*);
    int (*SSL_set1_host)(xp_ssl*, const char*);
    long (*SSL_get_verify_result)(const xp_ssl*);
    unsigned long (*ERR_get_error)(void);
    void (*ERR_error_string_n)(unsigned long, char*, size_t);
} xp_ossl;

#ifdef _WIN32
typedef HMODULE xp_dl_t;
static xp_dl_t xp_dl_open(const char* n) { return LoadLibraryA(n); }
static void* xp_dl_sym(xp_dl_t h, const char* n) {
    return (void*)GetProcAddress(h, n);
}
#elif defined(__wasi__)
/* No dynamic loading in the WASI sandbox: TLS/crypt/gfx/Vulkan
 * runtime loading fails through their existing loud paths. */
typedef void* xp_dl_t;
static xp_dl_t xp_dl_open(const char* n) { (void)n; return NULL; }
static void* xp_dl_sym(xp_dl_t h, const char* n) { (void)h; (void)n; return NULL; }
#else
typedef void* xp_dl_t;
static xp_dl_t xp_dl_open(const char* n) { return dlopen(n, RTLD_NOW | RTLD_GLOBAL); }
static void* xp_dl_sym(xp_dl_t h, const char* n) { return dlsym(h, n); }
#endif

#define XP_OSSL_SYM(name) \
    do { xp_ossl.name = (void*)xp_dl_sym(lib, #name); \
         if (!xp_ossl.name) ok = 0; } while (0)

static int64_t xp_tls_load_locked(void) {
    if (xp_ossl.loaded) return 0;
    if (xp_ossl.tried)
        return xp_net_fail(13, "OpenSSL library not found (install OpenSSL 3 or 4: libssl3/libssl4 / brew openssl@3 or openssl@4 / MSYS2 openssl)");
    xp_ossl.tried = 1;
    static const char* names[] = {
#ifdef _WIN32
        "libssl-4-x64.dll", "libssl-4-arm64.dll", "libssl-4.dll",
        "libssl-3-x64.dll", "libssl-3-arm64.dll", "libssl-3.dll", "libssl-1_1-x64.dll",
#elif defined(__APPLE__)
        "/opt/homebrew/opt/openssl@4/lib/libssl.4.dylib",
        "/usr/local/opt/openssl@4/lib/libssl.4.dylib",
        "/opt/homebrew/opt/openssl@3/lib/libssl.3.dylib",
        "/usr/local/opt/openssl@3/lib/libssl.3.dylib",
        "libssl.4.dylib", "libssl.3.dylib", "libssl.dylib",
#else
        "libssl.so.4", "libssl.so.3",
        /* OpenBSD ports OpenSSL lives in eopensslNN dirs; base
         * libssl.so there is LibreSSL. */
        "/usr/local/lib/eopenssl36/libssl.so",
        "/usr/local/lib/eopenssl35/libssl.so",
        "/usr/local/lib/eopenssl34/libssl.so",
        "/usr/local/lib/eopenssl33/libssl.so",
        "/usr/local/lib/eopenssl32/libssl.so",
        "libssl.so", "libssl.so.1.1",
#endif
        NULL
    };
    xp_dl_t lib = NULL;
    for (int i = 0; names[i] && !lib; i++) lib = xp_dl_open(names[i]);
    if (!lib)
        return xp_net_fail(13, "OpenSSL library not found (install OpenSSL 3 or 4: libssl3/libssl4 / brew openssl@3 or openssl@4 / MSYS2 openssl)");
    int ok = 1;
    XP_OSSL_SYM(TLS_client_method);
    XP_OSSL_SYM(TLS_server_method);
    XP_OSSL_SYM(SSL_CTX_new);
    XP_OSSL_SYM(SSL_CTX_free);
    XP_OSSL_SYM(SSL_CTX_set_verify);
    XP_OSSL_SYM(SSL_CTX_set_default_verify_paths);
    XP_OSSL_SYM(SSL_CTX_load_verify_locations);
    XP_OSSL_SYM(SSL_CTX_use_certificate_chain_file);
    XP_OSSL_SYM(SSL_CTX_use_PrivateKey_file);
    XP_OSSL_SYM(SSL_CTX_check_private_key);
    XP_OSSL_SYM(SSL_new);
    XP_OSSL_SYM(SSL_free);
    XP_OSSL_SYM(SSL_set_fd);
    XP_OSSL_SYM(SSL_connect);
    XP_OSSL_SYM(SSL_accept);
    XP_OSSL_SYM(SSL_read);
    XP_OSSL_SYM(SSL_write);
    XP_OSSL_SYM(SSL_shutdown);
    XP_OSSL_SYM(SSL_get_error);
    XP_OSSL_SYM(SSL_ctrl);
    XP_OSSL_SYM(SSL_set1_host);
    XP_OSSL_SYM(SSL_get_verify_result);
    /* ERR_* live in libcrypto; with RTLD_GLOBAL / DLL imports they
     * usually resolve through libssl's dependency. Optional: error
     * text degrades, TLS itself does not. */
    xp_ossl.ERR_get_error = (void*)xp_dl_sym(lib, "ERR_get_error");
    xp_ossl.ERR_error_string_n = (void*)xp_dl_sym(lib, "ERR_error_string_n");
    if (!ok)
        return xp_net_fail(13, "OpenSSL library found but missing required symbols (need OpenSSL 1.1.1+, 3.x or 4.x)");
    xp_ossl.loaded = 1;
    return 0;
}

static int64_t xp_tls_load(void) {
    xp_mutex_lock(&xp_load_mutex);
    int64_t r = xp_tls_load_locked();
    xp_mutex_unlock(&xp_load_mutex);
    return r;
}

/* kind-13 failure with the OpenSSL error queue text when present. */
static int64_t xp_tls_fail(const char* what) {
    char detail[256] = "";
    if (xp_ossl.ERR_get_error && xp_ossl.ERR_error_string_n) {
        unsigned long e = xp_ossl.ERR_get_error();
        if (e) xp_ossl.ERR_error_string_n(e, detail, sizeof(detail));
    }
    char msg[512];
    if (detail[0]) snprintf(msg, sizeof(msg), "%s: %s", what, detail);
    else snprintf(msg, sizeof(msg), "%s", what);
    return xp_net_fail(13, msg);
}

#define XP_TLS_MAX 64
static struct { xp_ssl* ssl; xp_ssl_ctx* ctx; int64_t fd; } xp_tls_slots[XP_TLS_MAX];

static int xp_tls_alloc(xp_ssl* ssl, xp_ssl_ctx* ctx, int64_t fd) {
    int found = 0;
    xp_mutex_lock(&xp_load_mutex);
    for (int i = 0; i < XP_TLS_MAX && !found; i++) {
        if (!xp_tls_slots[i].ssl) {
            xp_tls_slots[i].ssl = ssl;
            xp_tls_slots[i].ctx = ctx;
            xp_tls_slots[i].fd = fd;
            found = i + 1;
        }
    }
    xp_mutex_unlock(&xp_load_mutex);
    return found;
}
static int xp_tls_slot(int64_t h) {
    if (h < 1 || h > XP_TLS_MAX || !xp_tls_slots[h - 1].ssl) return -1;
    return (int)h - 1;
}

/* Client: TCP connect + TLS handshake. verify=1 (default at the
 * XPhage layer): peer cert verified against system CAs, or
 * ca_file when non-empty; hostname checked; SNI set.
 * verify=0 is the explicit insecure opt-in. Returns handle > 0
 * or -kind. */
int64_t xprt_tls_client_connect(const char* host, int64_t port,
                                int64_t verify, const char* ca_file) {
    int64_t st = xp_tls_load();
    if (st != 0) return -st;
    int64_t fd = xprt_net_tcp_connect(host, port);
    if (fd < 0) return fd;
    xp_ssl_ctx* ctx = xp_ossl.SSL_CTX_new(xp_ossl.TLS_client_method());
    if (!ctx) { xp_net_close_sock((xp_sock_t)fd); return -xp_tls_fail("TLS context creation failed"); }
    if (verify) {
        xp_ossl.SSL_CTX_set_verify(ctx, 0x01 /* SSL_VERIFY_PEER */, NULL);
        int loaded = 0;
        if (ca_file && *ca_file)
            loaded = xp_ossl.SSL_CTX_load_verify_locations(ctx, ca_file, NULL);
        else
            loaded = xp_ossl.SSL_CTX_set_default_verify_paths(ctx);
        if (!loaded) {
            xp_ossl.SSL_CTX_free(ctx);
            xp_net_close_sock((xp_sock_t)fd);
            return -xp_tls_fail("could not load CA certificates for verification");
        }
    }
    xp_ssl* ssl = xp_ossl.SSL_new(ctx);
    if (!ssl) {
        xp_ossl.SSL_CTX_free(ctx);
        xp_net_close_sock((xp_sock_t)fd);
        return -xp_tls_fail("TLS session creation failed");
    }
    xp_ossl.SSL_set_fd(ssl, (int)fd);
    /* SNI: SSL_CTRL_SET_TLSEXT_HOSTNAME = 55, type 0. SNI is a
     * DNS name, never an IP literal (LibreSSL servers reject IP
     * SNI); hostname verification still checks IP SANs. */
    {
        int is_ip = 1;
        for (const char* c = host; *c; c++) {
            if (!((*c >= '0' && *c <= '9') || *c == '.' || *c == ':'
                  || (*c >= 'a' && *c <= 'f') || (*c >= 'A' && *c <= 'F'))) {
                is_ip = 0;
                break;
            }
        }
        if (!is_ip) xp_ossl.SSL_ctrl(ssl, 55, 0, (void*)host);
    }
    if (verify) xp_ossl.SSL_set1_host(ssl, host);
    if (xp_ossl.SSL_connect(ssl) != 1) {
        int64_t k = xp_tls_fail("TLS handshake failed");
        xp_ossl.SSL_free(ssl);
        xp_ossl.SSL_CTX_free(ctx);
        xp_net_close_sock((xp_sock_t)fd);
        return -k;
    }
    if (verify && xp_ossl.SSL_get_verify_result(ssl) != 0) {
        int64_t k = xp_tls_fail("TLS certificate verification failed");
        xp_ossl.SSL_free(ssl);
        xp_ossl.SSL_CTX_free(ctx);
        xp_net_close_sock((xp_sock_t)fd);
        return -k;
    }
    int h = xp_tls_alloc(ssl, ctx, fd);
    if (!h) {
        xp_ossl.SSL_free(ssl);
        xp_ossl.SSL_CTX_free(ctx);
        xp_net_close_sock((xp_sock_t)fd);
        return -xp_net_fail(8, "too many open TLS connections");
    }
    xp_errmsg_buf[0] = '\0';
    return h;
}

/* Server: accept one TCP connection on listener_fd and wrap it
 * in TLS with the given certificate chain + private key (PEM).
 * Returns handle > 0 or -kind. */
int64_t xprt_tls_server_accept(int64_t listener_fd,
                               const char* cert_file, const char* key_file) {
    int64_t st = xp_tls_load();
    if (st != 0) return -st;
    xp_ssl_ctx* ctx = xp_ossl.SSL_CTX_new(xp_ossl.TLS_server_method());
    if (!ctx) return -xp_tls_fail("TLS context creation failed");
    if (xp_ossl.SSL_CTX_use_certificate_chain_file(ctx, cert_file) != 1 ||
        xp_ossl.SSL_CTX_use_PrivateKey_file(ctx, key_file, 1 /* PEM */) != 1 ||
        xp_ossl.SSL_CTX_check_private_key(ctx) != 1) {
        int64_t k = xp_tls_fail("could not load TLS certificate/key");
        xp_ossl.SSL_CTX_free(ctx);
        return -k;
    }
    int64_t fd = xprt_net_accept(listener_fd);
    if (fd < 0) { xp_ossl.SSL_CTX_free(ctx); return fd; }
    xp_ssl* ssl = xp_ossl.SSL_new(ctx);
    if (!ssl) {
        xp_ossl.SSL_CTX_free(ctx);
        xp_net_close_sock((xp_sock_t)fd);
        return -xp_tls_fail("TLS session creation failed");
    }
    xp_ossl.SSL_set_fd(ssl, (int)fd);
    if (xp_ossl.SSL_accept(ssl) != 1) {
        int64_t k = xp_tls_fail("TLS handshake failed");
        xp_ossl.SSL_free(ssl);
        xp_ossl.SSL_CTX_free(ctx);
        xp_net_close_sock((xp_sock_t)fd);
        return -k;
    }
    int h = xp_tls_alloc(ssl, ctx, fd);
    if (!h) {
        xp_ossl.SSL_free(ssl);
        xp_ossl.SSL_CTX_free(ctx);
        xp_net_close_sock((xp_sock_t)fd);
        return -xp_net_fail(8, "too many open TLS connections");
    }
    xp_errmsg_buf[0] = '\0';
    return h;
}

/* > 0 bytes (result slot), 0 = clean EOF, < 0 = -kind. */
int64_t xprt_tls_read(int64_t h, int64_t max) {
    int i = xp_tls_slot(h);
    if (i < 0) return -xp_net_fail(7, "invalid TLS handle");
    if (max <= 0) return -xp_net_fail(7, "invalid byte count");
    if (max > 65536) max = 65536;
    char buf[65536];
    int r = xp_ossl.SSL_read(xp_tls_slots[i].ssl, buf, (int)max);
    if (r > 0) {
        xp_result_setn(buf, (size_t)r);
        xp_errmsg_buf[0] = '\0';
        return r;
    }
    int e = xp_ossl.SSL_get_error(xp_tls_slots[i].ssl, r);
    if (e == 6 /* SSL_ERROR_ZERO_RETURN */) return 0;
    if (e == 2 || e == 3) /* WANT_READ / WANT_WRITE: timeout on
                             a blocking socket surfaces here */
        return -xp_net_fail(10, "TLS read timed out");
    /* Abrupt close without close_notify is common from HTTP
     * clients; treat a syscall EOF as clean end of stream. */
    if (e == 5 /* SSL_ERROR_SYSCALL */) return 0;
    return -xp_tls_fail("TLS read failed");
}

int64_t xprt_tls_write_len(int64_t h, const char* data, int64_t nbytes) {
    int i = xp_tls_slot(h);
    if (i < 0) return -xp_net_fail(7, "invalid TLS handle");
    if (nbytes < 0) return -xp_net_fail(7, "negative TLS write length");
    size_t len = (size_t)nbytes;
    if (len == 0) return 0;
    int r = xp_ossl.SSL_write(xp_tls_slots[i].ssl, data, (int)len);
    if (r > 0) { xp_errmsg_buf[0] = '\0'; return r; }
    return -xp_tls_fail("TLS write failed");
}
int64_t xprt_tls_write(int64_t h, const char* data) {
    return xprt_tls_write_len(h, data, data ? (int64_t)strlen(data) : 0);
}

int64_t xprt_tls_close(int64_t h) {
    int i = xp_tls_slot(h);
    if (i < 0) return xp_net_fail(7, "invalid TLS handle");
    xp_ossl.SSL_shutdown(xp_tls_slots[i].ssl);
    xp_ossl.SSL_free(xp_tls_slots[i].ssl);
    xp_ossl.SSL_CTX_free(xp_tls_slots[i].ctx);
    xp_net_close_sock((xp_sock_t)xp_tls_slots[i].fd);
    xp_tls_slots[i].ssl = NULL;
    xp_tls_slots[i].ctx = NULL;
    xp_tls_slots[i].fd = -1;
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* 1 when an OpenSSL library can be loaded, else 0. */
int64_t xprt_tls_available(void) {
    return xp_tls_load() == 0 ? 1 : 0;
}

/* ─────────────────────────────────────────────────────────────
 * crypt via OpenSSL — NEVER hand-rolled crypto.
 *
 * Same runtime-loading discipline as TLS above, against
 * libcrypto (the EVP layer): generated programs neither link
 * nor start-depend on OpenSSL; a machine without OpenSSL 3/4
 * gets a loud failure naming what to install, never a stub
 * answer. Only high-level EVP APIs are used (digest, HMAC,
 * AES-256-GCM, RSA OAEP/PSS, Ed25519, X25519, RAND_bytes);
 * hex/base64 encoding lives in library/crypt/crypt.xh (it is
 * encoding, not cryptography, and works without OpenSSL).
 *
 * Contract (mirrors the fs/net primitives): status calls
 * return 0 on success, else an IoError-style kind (7 invalid
 * input, 8 crypto/OpenSSL failure) with text in
 * xprt_fs_errmsg(); string results land in the shared result
 * slot (xprt_fs_result), a second result (private key) in
 * xprt_crypt_result2(). Verify calls return 1 valid / 0
 * invalid (malformed signature or key is simply invalid).
 * Binary outputs are hex; inputs that are keys/ciphertext/
 * signatures are hex (PEM for RSA). Plaintext/message/data
 * are C strings, so they truncate at NUL like io/net str.
 * ───────────────────────────────────────────────────────────── */
static XP_TLS char*  xp_result2_buf = NULL;
static XP_TLS size_t xp_result2_cap = 0;
static void xp_result2_setn(const char* s, size_t n) {
    if (xp_result2_cap < n + 1) {
        size_t cap = n + 64;
        char* nb = (char*)realloc(xp_result2_buf, cap);
        if (!nb) { xp_result2_buf = NULL; xp_result2_cap = 0; return; }
        xp_result2_buf = nb; xp_result2_cap = cap;
    }
    memcpy(xp_result2_buf, s, n);
    xp_result2_buf[n] = '\0';
}
const char* xprt_crypt_result2(void) { return xp_result2_buf ? xp_result2_buf : ""; }

typedef void xp_evp_md;
typedef void xp_evp_md_ctx;
typedef void xp_evp_cipher;
typedef void xp_evp_cipher_ctx;
typedef void xp_evp_pkey;
typedef void xp_evp_pkey_ctx;
typedef void xp_bio;
typedef void xp_bio_method;

static struct {
    int tried;
    int loaded;
    const xp_evp_md* (*EVP_get_digestbyname)(const char*);
    const xp_evp_md* (*EVP_sha256)(void);
    xp_evp_md_ctx* (*EVP_MD_CTX_new)(void);
    void (*EVP_MD_CTX_free)(xp_evp_md_ctx*);
    int (*EVP_DigestInit_ex)(xp_evp_md_ctx*, const xp_evp_md*, void*);
    int (*EVP_DigestUpdate)(xp_evp_md_ctx*, const void*, size_t);
    int (*EVP_DigestFinal_ex)(xp_evp_md_ctx*, unsigned char*, unsigned int*);
    unsigned char* (*HMAC)(const xp_evp_md*, const void*, int,
                           const unsigned char*, size_t, unsigned char*, unsigned int*);
    int (*RAND_bytes)(unsigned char*, int);
    const xp_evp_cipher* (*EVP_aes_256_gcm)(void);
    const xp_evp_cipher* (*EVP_chacha20_poly1305)(void);
    int (*PKCS5_PBKDF2_HMAC)(const char*, int, const unsigned char*, int, int, const xp_evp_md*, int, unsigned char*);
    int (*EVP_PBE_scrypt)(const char*, size_t, const unsigned char*, size_t, uint64_t, uint64_t, uint64_t, uint64_t, unsigned char*, size_t);
    xp_evp_cipher_ctx* (*EVP_CIPHER_CTX_new)(void);
    void (*EVP_CIPHER_CTX_free)(xp_evp_cipher_ctx*);
    int (*EVP_EncryptInit_ex)(xp_evp_cipher_ctx*, const xp_evp_cipher*, void*,
                              const unsigned char*, const unsigned char*);
    int (*EVP_EncryptUpdate)(xp_evp_cipher_ctx*, unsigned char*, int*,
                             const unsigned char*, int);
    int (*EVP_EncryptFinal_ex)(xp_evp_cipher_ctx*, unsigned char*, int*);
    int (*EVP_DecryptInit_ex)(xp_evp_cipher_ctx*, const xp_evp_cipher*, void*,
                              const unsigned char*, const unsigned char*);
    int (*EVP_DecryptUpdate)(xp_evp_cipher_ctx*, unsigned char*, int*,
                             const unsigned char*, int);
    int (*EVP_DecryptFinal_ex)(xp_evp_cipher_ctx*, unsigned char*, int*);
    int (*EVP_CIPHER_CTX_ctrl)(xp_evp_cipher_ctx*, int, int, void*);
    xp_evp_pkey_ctx* (*EVP_PKEY_CTX_new_from_name)(void*, const char*, const char*);
    xp_evp_pkey_ctx* (*EVP_PKEY_CTX_new)(xp_evp_pkey*, void*);
    void (*EVP_PKEY_CTX_free)(xp_evp_pkey_ctx*);
    int (*EVP_PKEY_keygen_init)(xp_evp_pkey_ctx*);
    int (*EVP_PKEY_keygen)(xp_evp_pkey_ctx*, xp_evp_pkey**);
    int (*EVP_PKEY_CTX_set_rsa_keygen_bits)(xp_evp_pkey_ctx*, int);
    int (*EVP_PKEY_encrypt_init)(xp_evp_pkey_ctx*);
    int (*EVP_PKEY_encrypt)(xp_evp_pkey_ctx*, unsigned char*, size_t*,
                            const unsigned char*, size_t);
    int (*EVP_PKEY_decrypt_init)(xp_evp_pkey_ctx*);
    int (*EVP_PKEY_decrypt)(xp_evp_pkey_ctx*, unsigned char*, size_t*,
                            const unsigned char*, size_t);
    int (*EVP_PKEY_CTX_set_rsa_padding)(xp_evp_pkey_ctx*, int);
    int (*EVP_PKEY_CTX_set_rsa_oaep_md)(xp_evp_pkey_ctx*, const xp_evp_md*);
    int (*EVP_PKEY_CTX_set_rsa_mgf1_md)(xp_evp_pkey_ctx*, const xp_evp_md*);
    int (*EVP_PKEY_CTX_set_rsa_pss_saltlen)(xp_evp_pkey_ctx*, int);
    int (*EVP_PKEY_derive_init)(xp_evp_pkey_ctx*);
    int (*EVP_PKEY_derive_set_peer)(xp_evp_pkey_ctx*, xp_evp_pkey*);
    int (*EVP_PKEY_derive)(xp_evp_pkey_ctx*, unsigned char*, size_t*);
    void (*EVP_PKEY_free)(xp_evp_pkey*);
    xp_evp_pkey* (*EVP_PKEY_new_raw_private_key_ex)(void*, const char*, const char*,
                                                    const unsigned char*, size_t);
    xp_evp_pkey* (*EVP_PKEY_new_raw_public_key_ex)(void*, const char*, const char*,
                                                   const unsigned char*, size_t);
    int (*EVP_PKEY_get_raw_public_key)(const xp_evp_pkey*, unsigned char*, size_t*);
    int (*EVP_PKEY_get_raw_private_key)(const xp_evp_pkey*, unsigned char*, size_t*);
    int (*EVP_DigestSignInit)(xp_evp_md_ctx*, xp_evp_pkey_ctx**, const xp_evp_md*,
                              void*, xp_evp_pkey*);
    int (*EVP_DigestSignUpdate)(xp_evp_md_ctx*, const void*, size_t);
    int (*EVP_DigestSignFinal)(xp_evp_md_ctx*, unsigned char*, size_t*);
    int (*EVP_DigestSign)(xp_evp_md_ctx*, unsigned char*, size_t*,
                          const unsigned char*, size_t);
    int (*EVP_DigestVerifyInit)(xp_evp_md_ctx*, xp_evp_pkey_ctx**, const xp_evp_md*,
                                void*, xp_evp_pkey*);
    int (*EVP_DigestVerifyUpdate)(xp_evp_md_ctx*, const void*, size_t);
    int (*EVP_DigestVerifyFinal)(xp_evp_md_ctx*, const unsigned char*, size_t);
    int (*EVP_DigestVerify)(xp_evp_md_ctx*, const unsigned char*, size_t,
                            const unsigned char*, size_t);
    xp_bio* (*BIO_new)(const xp_bio_method*);
    const xp_bio_method* (*BIO_s_mem)(void);
    xp_bio* (*BIO_new_mem_buf)(const void*, int);
    int (*BIO_read)(xp_bio*, void*, int);
    int (*BIO_free)(xp_bio*);
    int (*PEM_write_bio_PUBKEY)(xp_bio*, const xp_evp_pkey*);
    int (*PEM_write_bio_PrivateKey)(xp_bio*, const xp_evp_pkey*, const xp_evp_cipher*,
                                    const unsigned char*, int, void*, void*);
    xp_evp_pkey* (*PEM_read_bio_PUBKEY)(xp_bio*, xp_evp_pkey**, void*, void*);
    xp_evp_pkey* (*PEM_read_bio_PrivateKey)(xp_bio*, xp_evp_pkey**, void*, void*);
    unsigned long (*ERR_get_error)(void);
    void (*ERR_error_string_n)(unsigned long, char*, size_t);
} xp_crypto;

#define XP_CRYPTO_SYM(name) \
    do { xp_crypto.name = (void*)xp_dl_sym(lib, #name); \
         if (!xp_crypto.name) ok = 0; } while (0)

static int64_t xp_crypt_fail(int64_t kind, const char* what) {
    char detail[256] = "";
    if (xp_crypto.ERR_get_error && xp_crypto.ERR_error_string_n) {
        unsigned long e = xp_crypto.ERR_get_error();
        if (e) xp_crypto.ERR_error_string_n(e, detail, sizeof(detail));
    }
    if (detail[0])
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "%s: %s", what, detail);
    else
        snprintf(xp_errmsg_buf, sizeof(xp_errmsg_buf), "%s", what);
    xp_last_kind = kind;
    return kind;
}

static int64_t xp_crypto_load_locked(void) {
    if (xp_crypto.loaded) return 0;
    if (xp_crypto.tried)
        return xp_crypt_fail(8, "OpenSSL libcrypto not found (install OpenSSL 3 or 4: libssl3/libssl4 / brew openssl@3 or openssl@4 / MSYS2 openssl)");
    xp_crypto.tried = 1;
    static const char* names[] = {
#ifdef _WIN32
        "libcrypto-4-x64.dll", "libcrypto-4-arm64.dll", "libcrypto-4.dll",
        "libcrypto-3-x64.dll", "libcrypto-3-arm64.dll", "libcrypto-3.dll",
#elif defined(__APPLE__)
        "/opt/homebrew/opt/openssl@4/lib/libcrypto.4.dylib",
        "/usr/local/opt/openssl@4/lib/libcrypto.4.dylib",
        "/opt/homebrew/opt/openssl@3/lib/libcrypto.3.dylib",
        "/usr/local/opt/openssl@3/lib/libcrypto.3.dylib",
        "libcrypto.4.dylib", "libcrypto.3.dylib", "libcrypto.dylib",
#else
        "libcrypto.so.4", "libcrypto.so.3",
        "/usr/local/lib/eopenssl36/libcrypto.so",
        "/usr/local/lib/eopenssl35/libcrypto.so",
        "/usr/local/lib/eopenssl34/libcrypto.so",
        "/usr/local/lib/eopenssl33/libcrypto.so",
        "/usr/local/lib/eopenssl32/libcrypto.so",
        "libcrypto.so",
#endif
        NULL
    };
    xp_dl_t lib = NULL;
    for (int i = 0; names[i] && !lib; i++) lib = xp_dl_open(names[i]);
    if (!lib)
        return xp_crypt_fail(8, "OpenSSL libcrypto not found (install OpenSSL 3 or 4: libssl3/libssl4 / brew openssl@3 or openssl@4 / MSYS2 openssl)");
    int ok = 1;
    XP_CRYPTO_SYM(EVP_get_digestbyname); XP_CRYPTO_SYM(EVP_sha256);
    XP_CRYPTO_SYM(EVP_MD_CTX_new); XP_CRYPTO_SYM(EVP_MD_CTX_free);
    XP_CRYPTO_SYM(EVP_DigestInit_ex); XP_CRYPTO_SYM(EVP_DigestUpdate);
    XP_CRYPTO_SYM(EVP_DigestFinal_ex); XP_CRYPTO_SYM(HMAC);
    XP_CRYPTO_SYM(RAND_bytes); XP_CRYPTO_SYM(EVP_aes_256_gcm);
    xp_crypto.EVP_chacha20_poly1305 = (void*)xp_dl_sym(lib, "EVP_chacha20_poly1305");
    xp_crypto.PKCS5_PBKDF2_HMAC = (void*)xp_dl_sym(lib, "PKCS5_PBKDF2_HMAC");
    xp_crypto.EVP_PBE_scrypt = (void*)xp_dl_sym(lib, "EVP_PBE_scrypt");
    XP_CRYPTO_SYM(EVP_CIPHER_CTX_new); XP_CRYPTO_SYM(EVP_CIPHER_CTX_free);
    XP_CRYPTO_SYM(EVP_EncryptInit_ex); XP_CRYPTO_SYM(EVP_EncryptUpdate);
    XP_CRYPTO_SYM(EVP_EncryptFinal_ex); XP_CRYPTO_SYM(EVP_DecryptInit_ex);
    XP_CRYPTO_SYM(EVP_DecryptUpdate); XP_CRYPTO_SYM(EVP_DecryptFinal_ex);
    XP_CRYPTO_SYM(EVP_CIPHER_CTX_ctrl);
    XP_CRYPTO_SYM(EVP_PKEY_CTX_new_from_name); XP_CRYPTO_SYM(EVP_PKEY_CTX_new);
    XP_CRYPTO_SYM(EVP_PKEY_CTX_free); XP_CRYPTO_SYM(EVP_PKEY_keygen_init);
    XP_CRYPTO_SYM(EVP_PKEY_keygen); XP_CRYPTO_SYM(EVP_PKEY_CTX_set_rsa_keygen_bits);
    XP_CRYPTO_SYM(EVP_PKEY_encrypt_init); XP_CRYPTO_SYM(EVP_PKEY_encrypt);
    XP_CRYPTO_SYM(EVP_PKEY_decrypt_init); XP_CRYPTO_SYM(EVP_PKEY_decrypt);
    XP_CRYPTO_SYM(EVP_PKEY_CTX_set_rsa_padding);
    XP_CRYPTO_SYM(EVP_PKEY_CTX_set_rsa_oaep_md);
    XP_CRYPTO_SYM(EVP_PKEY_CTX_set_rsa_mgf1_md);
    XP_CRYPTO_SYM(EVP_PKEY_CTX_set_rsa_pss_saltlen);
    XP_CRYPTO_SYM(EVP_PKEY_derive_init); XP_CRYPTO_SYM(EVP_PKEY_derive_set_peer);
    XP_CRYPTO_SYM(EVP_PKEY_derive); XP_CRYPTO_SYM(EVP_PKEY_free);
    XP_CRYPTO_SYM(EVP_PKEY_new_raw_private_key_ex);
    XP_CRYPTO_SYM(EVP_PKEY_new_raw_public_key_ex);
    XP_CRYPTO_SYM(EVP_PKEY_get_raw_public_key);
    XP_CRYPTO_SYM(EVP_PKEY_get_raw_private_key);
    XP_CRYPTO_SYM(EVP_DigestSignInit); XP_CRYPTO_SYM(EVP_DigestSignUpdate);
    XP_CRYPTO_SYM(EVP_DigestSignFinal); XP_CRYPTO_SYM(EVP_DigestSign);
    XP_CRYPTO_SYM(EVP_DigestVerifyInit); XP_CRYPTO_SYM(EVP_DigestVerifyUpdate);
    XP_CRYPTO_SYM(EVP_DigestVerifyFinal); XP_CRYPTO_SYM(EVP_DigestVerify);
    XP_CRYPTO_SYM(BIO_new); XP_CRYPTO_SYM(BIO_s_mem);
    XP_CRYPTO_SYM(BIO_new_mem_buf); XP_CRYPTO_SYM(BIO_read);
    XP_CRYPTO_SYM(BIO_free); XP_CRYPTO_SYM(PEM_write_bio_PUBKEY);
    XP_CRYPTO_SYM(PEM_write_bio_PrivateKey); XP_CRYPTO_SYM(PEM_read_bio_PUBKEY);
    XP_CRYPTO_SYM(PEM_read_bio_PrivateKey);
    xp_crypto.ERR_get_error = (void*)xp_dl_sym(lib, "ERR_get_error");
    xp_crypto.ERR_error_string_n = (void*)xp_dl_sym(lib, "ERR_error_string_n");
    if (!ok)
        return xp_crypt_fail(8, "OpenSSL libcrypto found but missing required symbols (need OpenSSL 3.x or 4.x)");
    xp_crypto.loaded = 1;
    return 0;
}

static int64_t xp_crypto_load(void) {
    xp_mutex_lock(&xp_load_mutex);
    int64_t r = xp_crypto_load_locked();
    xp_mutex_unlock(&xp_load_mutex);
    return r;
}

/* hex helpers (encoding only) */
static void xp_hex_encode(const unsigned char* in, size_t n, int second) {
    static const char* digits = "0123456789abcdef";
    char* out = (char*)malloc(n * 2 + 1);
    if (!out) { if (second) xp_result2_setn("", 0); else xp_result_set(""); return; }
    for (size_t i = 0; i < n; i++) {
        out[i * 2] = digits[in[i] >> 4];
        out[i * 2 + 1] = digits[in[i] & 15];
    }
    out[n * 2] = '\0';
    if (second) xp_result2_setn(out, n * 2); else xp_result_setn(out, n * 2);
    free(out);
}
/* Decode hex into a fresh buffer; NULL on malformed input. */
static unsigned char* xp_hex_decode(const char* hex, size_t* out_len) {
    if (!hex) return NULL;
    size_t n = strlen(hex);
    if (n % 2 != 0) return NULL;
    unsigned char* out = (unsigned char*)malloc(n / 2 + 1);
    if (!out) return NULL;
    for (size_t i = 0; i < n / 2; i++) {
        int v[2];
        for (int k = 0; k < 2; k++) {
            char c = hex[i * 2 + k];
            if (c >= '0' && c <= '9') v[k] = c - '0';
            else if (c >= 'a' && c <= 'f') v[k] = c - 'a' + 10;
            else if (c >= 'A' && c <= 'F') v[k] = c - 'A' + 10;
            else { free(out); return NULL; }
        }
        out[i] = (unsigned char)(v[0] * 16 + v[1]);
    }
    *out_len = n / 2;
    return out;
}

int64_t xprt_crypt_hash(const char* algo, const char* data) {
    int64_t st = xp_crypto_load(); if (st) return st;
    const xp_evp_md* md = xp_crypto.EVP_get_digestbyname(algo ? algo : "");
    if (!md) return xp_crypt_fail(7, "unknown digest algorithm");
    xp_evp_md_ctx* ctx = xp_crypto.EVP_MD_CTX_new();
    unsigned char out[64]; unsigned int out_len = 0;
    int ok = ctx &&
        xp_crypto.EVP_DigestInit_ex(ctx, md, NULL) == 1 &&
        xp_crypto.EVP_DigestUpdate(ctx, data ? data : "", data ? strlen(data) : 0) == 1 &&
        xp_crypto.EVP_DigestFinal_ex(ctx, out, &out_len) == 1;
    if (ctx) xp_crypto.EVP_MD_CTX_free(ctx);
    if (!ok) return xp_crypt_fail(8, "digest failed");
    xp_hex_encode(out, out_len, 0);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_crypt_hash_file(const char* path) {
    int64_t st = xp_crypto_load(); if (st) return st;
    FILE* f = fopen(path ? path : "", "rb");
    if (!f) return xp_fail();
    xp_evp_md_ctx* ctx = xp_crypto.EVP_MD_CTX_new();
    int ok = ctx && xp_crypto.EVP_DigestInit_ex(ctx, xp_crypto.EVP_sha256(), NULL) == 1;
    unsigned char buf[65536]; size_t r;
    while (ok && (r = fread(buf, 1, sizeof(buf), f)) > 0)
        ok = xp_crypto.EVP_DigestUpdate(ctx, buf, r) == 1;
    if (ferror(f)) ok = 0;
    fclose(f);
    unsigned char out[64]; unsigned int out_len = 0;
    if (ok) ok = xp_crypto.EVP_DigestFinal_ex(ctx, out, &out_len) == 1;
    if (ctx) xp_crypto.EVP_MD_CTX_free(ctx);
    if (!ok) return xp_crypt_fail(8, "hash_file_sha256 failed");
    xp_hex_encode(out, out_len, 0);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_crypt_hmac(const char* algo, const char* data, const char* key) {
    int64_t st = xp_crypto_load(); if (st) return st;
    const xp_evp_md* md = xp_crypto.EVP_get_digestbyname(algo ? algo : "");
    if (!md) return xp_crypt_fail(7, "unknown digest algorithm");
    unsigned char out[64]; unsigned int out_len = 0;
    if (!xp_crypto.HMAC(md, key ? key : "", (int)(key ? strlen(key) : 0),
                        (const unsigned char*)(data ? data : ""),
                        data ? strlen(data) : 0, out, &out_len))
        return xp_crypt_fail(8, "HMAC failed");
    xp_hex_encode(out, out_len, 0);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_crypt_rand_bytes(int64_t n) {
    int64_t st = xp_crypto_load(); if (st) return st;
    if (n < 0 || n > 1048576) return xp_crypt_fail(7, "crypt_rand_bytes: byte count out of range (0..1048576)");
    unsigned char* buf = (unsigned char*)malloc((size_t)n + 1);
    if (!buf) return xp_crypt_fail(8, "out of memory");
    if (n > 0 && xp_crypto.RAND_bytes(buf, (int)n) != 1) {
        free(buf); return xp_crypt_fail(8, "secure random generation failed");
    }
    xp_hex_encode(buf, (size_t)n, 0);
    free(buf);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* Uniform in [lo, hi) via rejection sampling on RAND_bytes. */
int64_t xprt_crypt_rand_int(int64_t lo, int64_t hi) {
    int64_t st = xp_crypto_load(); if (st) return st;
    if (hi <= lo) return xp_crypt_fail(7, "crypt_rand_int: hi must be greater than lo");
    uint64_t span = (uint64_t)hi - (uint64_t)lo;
    uint64_t limit = UINT64_MAX - (UINT64_MAX % span);
    uint64_t v = 0;
    do {
        if (xp_crypto.RAND_bytes((unsigned char*)&v, 8) != 1)
            return xp_crypt_fail(8, "secure random generation failed");
    } while (v >= limit);
    int64_t result = lo + (int64_t)(v % span);
    char tmp[32];
    snprintf(tmp, sizeof(tmp), "%lld", (long long)result);
    xp_result_set(tmp);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_crypt_uuid(int64_t version) {
    int64_t st = xp_crypto_load(); if (st) return st;
    if (version != 4 && version != 7)
        return xp_crypt_fail(7, "uuid version must be 4 or 7");
    unsigned char b[16];
    if (xp_crypto.RAND_bytes(b, 16) != 1)
        return xp_crypt_fail(8, "secure random generation failed");
    if (version == 7) {
        uint64_t ms = (uint64_t)xprt_sys_time_ms();
        for (int i = 5; i >= 0; i--) { b[i] = (unsigned char)(ms & 0xff); ms >>= 8; }
    }
    b[6] = (unsigned char)((b[6] & 0x0f) | (version << 4));
    b[8] = (unsigned char)((b[8] & 0x3f) | 0x80);
    char out[37];
    snprintf(out, sizeof(out),
             "%02x%02x%02x%02x-%02x%02x-%02x%02x-%02x%02x-%02x%02x%02x%02x%02x%02x",
             b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
             b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]);
    xp_result_set(out);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* AES-256-GCM: key 32 bytes hex, iv 12 bytes hex, result hex of
 * ciphertext||tag(16). Decrypt reverses; any failure is a status
 * error (the XPhage layer maps it to "" per the declared API). */
int64_t xprt_crypt_aes_encrypt(const char* plain, const char* key_hex, const char* iv_hex) {
    int64_t st = xp_crypto_load(); if (st) return st;
    size_t klen = 0, ilen = 0;
    unsigned char* key = xp_hex_decode(key_hex, &klen);
    unsigned char* iv = xp_hex_decode(iv_hex, &ilen);
    if (!key || klen != 32 || !iv || ilen != 12) {
        free(key); free(iv);
        return xp_crypt_fail(7, "aes_encrypt: key must be 32 bytes hex and iv 12 bytes hex");
    }
    size_t plen = plain ? strlen(plain) : 0;
    unsigned char* out = (unsigned char*)malloc(plen + 16 + 1);
    xp_evp_cipher_ctx* ctx = xp_crypto.EVP_CIPHER_CTX_new();
    int len = 0, ok = ctx && out &&
        xp_crypto.EVP_EncryptInit_ex(ctx, xp_crypto.EVP_aes_256_gcm(), NULL, NULL, NULL) == 1 &&
        xp_crypto.EVP_CIPHER_CTX_ctrl(ctx, 0x9 /* EVP_CTRL_GCM_SET_IVLEN */, 12, NULL) == 1 &&
        xp_crypto.EVP_EncryptInit_ex(ctx, NULL, NULL, key, iv) == 1 &&
        xp_crypto.EVP_EncryptUpdate(ctx, out, &len,
            (const unsigned char*)(plain ? plain : ""), (int)plen) == 1;
    int total = ok ? len : 0;
    if (ok) ok = xp_crypto.EVP_EncryptFinal_ex(ctx, out + total, &len) == 1;
    if (ok) { total += len;
        ok = xp_crypto.EVP_CIPHER_CTX_ctrl(ctx, 0x10 /* EVP_CTRL_GCM_GET_TAG */,
                                           16, out + total) == 1;
    }
    if (ctx) xp_crypto.EVP_CIPHER_CTX_free(ctx);
    free(key); free(iv);
    if (!ok) { free(out); return xp_crypt_fail(8, "aes_encrypt failed"); }
    xp_hex_encode(out, (size_t)total + 16, 0);
    free(out);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_crypt_aes_decrypt(const char* ct_hex, const char* key_hex, const char* iv_hex) {
    int64_t st = xp_crypto_load(); if (st) return st;
    size_t klen = 0, ilen = 0, clen = 0;
    unsigned char* key = xp_hex_decode(key_hex, &klen);
    unsigned char* iv = xp_hex_decode(iv_hex, &ilen);
    unsigned char* ct = xp_hex_decode(ct_hex, &clen);
    if (!key || klen != 32 || !iv || ilen != 12 || !ct || clen < 16) {
        free(key); free(iv); free(ct);
        return xp_crypt_fail(7, "aes_decrypt: key must be 32 bytes hex, iv 12 bytes hex, ciphertext hex with 16-byte tag");
    }
    size_t plen = clen - 16;
    unsigned char* out = (unsigned char*)malloc(plen + 1);
    xp_evp_cipher_ctx* ctx = xp_crypto.EVP_CIPHER_CTX_new();
    int len = 0, ok = ctx && out &&
        xp_crypto.EVP_DecryptInit_ex(ctx, xp_crypto.EVP_aes_256_gcm(), NULL, NULL, NULL) == 1 &&
        xp_crypto.EVP_CIPHER_CTX_ctrl(ctx, 0x9, 12, NULL) == 1 &&
        xp_crypto.EVP_DecryptInit_ex(ctx, NULL, NULL, key, iv) == 1 &&
        xp_crypto.EVP_DecryptUpdate(ctx, out, &len, ct, (int)plen) == 1;
    int total = ok ? len : 0;
    if (ok) ok = xp_crypto.EVP_CIPHER_CTX_ctrl(ctx, 0x11 /* EVP_CTRL_GCM_SET_TAG */,
                                               16, ct + plen) == 1;
    /* Final verifies the tag: a tampered ciphertext fails here. */
    if (ok) ok = xp_crypto.EVP_DecryptFinal_ex(ctx, out + total, &len) == 1;
    if (ctx) xp_crypto.EVP_CIPHER_CTX_free(ctx);
    free(key); free(iv); free(ct);
    if (!ok) { free(out); return xp_crypt_fail(8, "aes_decrypt failed (wrong key/iv or tampered ciphertext)"); }
    total += len;
    xp_result_setn((const char*)out, (size_t)total);
    free(out);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

static xp_evp_pkey* xp_keygen(const char* name, int rsa_bits) {
    xp_evp_pkey_ctx* ctx = xp_crypto.EVP_PKEY_CTX_new_from_name(NULL, name, NULL);
    if (!ctx) return NULL;
    xp_evp_pkey* pkey = NULL;
    int ok = xp_crypto.EVP_PKEY_keygen_init(ctx) == 1;
    if (ok && rsa_bits > 0)
        ok = xp_crypto.EVP_PKEY_CTX_set_rsa_keygen_bits(ctx, rsa_bits) == 1;
    if (ok) ok = xp_crypto.EVP_PKEY_keygen(ctx, &pkey) == 1;
    xp_crypto.EVP_PKEY_CTX_free(ctx);
    if (!ok) { if (pkey) xp_crypto.EVP_PKEY_free(pkey); return NULL; }
    return pkey;
}

static int xp_pem_write(xp_evp_pkey* pkey, int private_key, int second) {
    xp_bio* bio = xp_crypto.BIO_new(xp_crypto.BIO_s_mem());
    if (!bio) return 0;
    int ok = private_key
        ? xp_crypto.PEM_write_bio_PrivateKey(bio, pkey, NULL, NULL, 0, NULL, NULL) == 1
        : xp_crypto.PEM_write_bio_PUBKEY(bio, pkey) == 1;
    char buf[8192]; int r;
    size_t total = 0;
    char* all = NULL;
    while (ok && (r = xp_crypto.BIO_read(bio, buf, (int)sizeof(buf))) > 0) {
        char* nb = (char*)realloc(all, total + (size_t)r + 1);
        if (!nb) { ok = 0; break; }
        all = nb;
        memcpy(all + total, buf, (size_t)r);
        total += (size_t)r;
    }
    xp_crypto.BIO_free(bio);
    if (ok) {
        if (second) xp_result2_setn(all ? all : "", total);
        else xp_result_setn(all ? all : "", total);
    }
    free(all);
    return ok;
}

static xp_evp_pkey* xp_pem_read(const char* pem, int private_key) {
    if (!pem || !*pem) return NULL;
    xp_bio* bio = xp_crypto.BIO_new_mem_buf(pem, -1);
    if (!bio) return NULL;
    xp_evp_pkey* pkey = private_key
        ? xp_crypto.PEM_read_bio_PrivateKey(bio, NULL, NULL, NULL)
        : xp_crypto.PEM_read_bio_PUBKEY(bio, NULL, NULL, NULL);
    xp_crypto.BIO_free(bio);
    return pkey;
}

int64_t xprt_crypt_rsa_generate(int64_t bits) {
    int64_t st = xp_crypto_load(); if (st) return st;
    if (bits < 2048 || bits > 8192)
        return xp_crypt_fail(7, "rsa_generate: bits must be between 2048 and 8192");
    xp_evp_pkey* pkey = xp_keygen("RSA", (int)bits);
    if (!pkey) return xp_crypt_fail(8, "RSA key generation failed");
    int ok = xp_pem_write(pkey, 0, 0) && xp_pem_write(pkey, 1, 1);
    xp_crypto.EVP_PKEY_free(pkey);
    if (!ok) return xp_crypt_fail(8, "RSA key PEM encoding failed");
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* RSA OAEP with SHA-256 (encrypt) / PSS with SHA-256 (sign). */
static int64_t xp_rsa_crypt(const char* data, const char* pem, int encrypt) {
    xp_evp_pkey* pkey = xp_pem_read(pem, !encrypt);
    if (!pkey)
        return xp_crypt_fail(7, encrypt ? "rsa_encrypt: invalid public key PEM"
                                        : "rsa_decrypt: invalid private key PEM");
    xp_evp_pkey_ctx* ctx = xp_crypto.EVP_PKEY_CTX_new(pkey, NULL);
    unsigned char* in = NULL; size_t in_len = 0;
    if (encrypt) { in = (unsigned char*)(data ? data : ""); in_len = data ? strlen(data) : 0; }
    else in = xp_hex_decode(data, &in_len);
    unsigned char* out = NULL; size_t out_len = 0;
    int ok = ctx && in &&
        (encrypt ? xp_crypto.EVP_PKEY_encrypt_init(ctx)
                 : xp_crypto.EVP_PKEY_decrypt_init(ctx)) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_padding(ctx, 4 /* RSA_PKCS1_OAEP_PADDING */) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_oaep_md(ctx, xp_crypto.EVP_sha256()) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_mgf1_md(ctx, xp_crypto.EVP_sha256()) == 1 &&
        (encrypt ? xp_crypto.EVP_PKEY_encrypt(ctx, NULL, &out_len, in, in_len)
                 : xp_crypto.EVP_PKEY_decrypt(ctx, NULL, &out_len, in, in_len)) == 1;
    if (ok) {
        out = (unsigned char*)malloc(out_len + 1);
        ok = out && (encrypt ? xp_crypto.EVP_PKEY_encrypt(ctx, out, &out_len, in, in_len)
                             : xp_crypto.EVP_PKEY_decrypt(ctx, out, &out_len, in, in_len)) == 1;
    }
    if (ctx) xp_crypto.EVP_PKEY_CTX_free(ctx);
    xp_crypto.EVP_PKEY_free(pkey);
    if (!encrypt) free(in);
    if (!ok) { free(out); return xp_crypt_fail(8, encrypt ? "rsa_encrypt failed (data too long for key?)"
                                                           : "rsa_decrypt failed"); }
    if (encrypt) xp_hex_encode(out, out_len, 0);
    else xp_result_setn((const char*)out, out_len);
    free(out);
    xp_errmsg_buf[0] = '\0';
    return 0;
}
int64_t xprt_crypt_rsa_encrypt(const char* data, const char* public_pem) {
    int64_t st = xp_crypto_load(); if (st) return st;
    return xp_rsa_crypt(data, public_pem, 1);
}
int64_t xprt_crypt_rsa_decrypt(const char* ct_hex, const char* private_pem) {
    int64_t st = xp_crypto_load(); if (st) return st;
    return xp_rsa_crypt(ct_hex, private_pem, 0);
}

int64_t xprt_crypt_rsa_sign(const char* data, const char* private_pem) {
    int64_t st = xp_crypto_load(); if (st) return st;
    xp_evp_pkey* pkey = xp_pem_read(private_pem, 1);
    if (!pkey) return xp_crypt_fail(7, "rsa_sign: invalid private key PEM");
    xp_evp_md_ctx* ctx = xp_crypto.EVP_MD_CTX_new();
    xp_evp_pkey_ctx* pctx = NULL;
    unsigned char* sig = NULL; size_t sig_len = 0;
    int ok = ctx &&
        xp_crypto.EVP_DigestSignInit(ctx, &pctx, xp_crypto.EVP_sha256(), NULL, pkey) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_padding(pctx, 6 /* RSA_PKCS1_PSS_PADDING */) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_pss_saltlen(pctx, -1 /* digest length */) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_mgf1_md(pctx, xp_crypto.EVP_sha256()) == 1 &&
        xp_crypto.EVP_DigestSignUpdate(ctx, data ? data : "", data ? strlen(data) : 0) == 1 &&
        xp_crypto.EVP_DigestSignFinal(ctx, NULL, &sig_len) == 1;
    if (ok) {
        sig = (unsigned char*)malloc(sig_len + 1);
        ok = sig && xp_crypto.EVP_DigestSignFinal(ctx, sig, &sig_len) == 1;
    }
    if (ctx) xp_crypto.EVP_MD_CTX_free(ctx);
    xp_crypto.EVP_PKEY_free(pkey);
    if (!ok) { free(sig); return xp_crypt_fail(8, "rsa_sign failed"); }
    xp_hex_encode(sig, sig_len, 0);
    free(sig);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* 1 valid, 0 invalid (including malformed key/signature). */
int64_t xprt_crypt_rsa_verify(const char* data, const char* sig_hex, const char* public_pem) {
    if (xp_crypto_load()) return 0;
    xp_evp_pkey* pkey = xp_pem_read(public_pem, 0);
    size_t sig_len = 0;
    unsigned char* sig = xp_hex_decode(sig_hex, &sig_len);
    if (!pkey || !sig) {
        if (pkey) xp_crypto.EVP_PKEY_free(pkey);
        free(sig);
        return 0;
    }
    xp_evp_md_ctx* ctx = xp_crypto.EVP_MD_CTX_new();
    xp_evp_pkey_ctx* pctx = NULL;
    int ok = ctx &&
        xp_crypto.EVP_DigestVerifyInit(ctx, &pctx, xp_crypto.EVP_sha256(), NULL, pkey) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_padding(pctx, 6) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_pss_saltlen(pctx, -2 /* auto recover */) == 1 &&
        xp_crypto.EVP_PKEY_CTX_set_rsa_mgf1_md(pctx, xp_crypto.EVP_sha256()) == 1 &&
        xp_crypto.EVP_DigestVerifyUpdate(ctx, data ? data : "", data ? strlen(data) : 0) == 1;
    int valid = ok && xp_crypto.EVP_DigestVerifyFinal(ctx, sig, sig_len) == 1;
    if (ctx) xp_crypto.EVP_MD_CTX_free(ctx);
    xp_crypto.EVP_PKEY_free(pkey);
    free(sig);
    return valid ? 1 : 0;
}

/* Ed25519 / X25519 raw keys, hex (32-byte public and private). */
static int64_t xp_raw_keygen(const char* name) {
    xp_evp_pkey* pkey = xp_keygen(name, 0);
    if (!pkey) return xp_crypt_fail(8, "key generation failed");
    unsigned char pub[32], priv[32];
    size_t pub_len = sizeof(pub), priv_len = sizeof(priv);
    int ok = xp_crypto.EVP_PKEY_get_raw_public_key(pkey, pub, &pub_len) == 1 &&
             xp_crypto.EVP_PKEY_get_raw_private_key(pkey, priv, &priv_len) == 1;
    xp_crypto.EVP_PKEY_free(pkey);
    if (!ok) return xp_crypt_fail(8, "raw key export failed");
    xp_hex_encode(pub, pub_len, 0);
    xp_hex_encode(priv, priv_len, 1);
    xp_errmsg_buf[0] = '\0';
    return 0;
}
int64_t xprt_crypt_ed25519_generate(void) {
    int64_t st = xp_crypto_load(); if (st) return st;
    return xp_raw_keygen("ED25519");
}
int64_t xprt_crypt_x25519_generate(void) {
    int64_t st = xp_crypto_load(); if (st) return st;
    return xp_raw_keygen("X25519");
}

static xp_evp_pkey* xp_raw_import(const char* name, const char* hex, int private_key) {
    size_t len = 0;
    unsigned char* raw = xp_hex_decode(hex, &len);
    if (!raw || len != 32) { free(raw); return NULL; }
    xp_evp_pkey* pkey = private_key
        ? xp_crypto.EVP_PKEY_new_raw_private_key_ex(NULL, name, NULL, raw, len)
        : xp_crypto.EVP_PKEY_new_raw_public_key_ex(NULL, name, NULL, raw, len);
    free(raw);
    return pkey;
}

int64_t xprt_crypt_ed25519_sign(const char* msg, const char* private_hex) {
    int64_t st = xp_crypto_load(); if (st) return st;
    xp_evp_pkey* pkey = xp_raw_import("ED25519", private_hex, 1);
    if (!pkey) return xp_crypt_fail(7, "ed25519_sign: private key must be 32 bytes hex");
    xp_evp_md_ctx* ctx = xp_crypto.EVP_MD_CTX_new();
    unsigned char sig[64]; size_t sig_len = sizeof(sig);
    int ok = ctx &&
        xp_crypto.EVP_DigestSignInit(ctx, NULL, NULL, NULL, pkey) == 1 &&
        xp_crypto.EVP_DigestSign(ctx, sig, &sig_len,
            (const unsigned char*)(msg ? msg : ""), msg ? strlen(msg) : 0) == 1;
    if (ctx) xp_crypto.EVP_MD_CTX_free(ctx);
    xp_crypto.EVP_PKEY_free(pkey);
    if (!ok) return xp_crypt_fail(8, "ed25519_sign failed");
    xp_hex_encode(sig, sig_len, 0);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

int64_t xprt_crypt_ed25519_verify(const char* msg, const char* sig_hex, const char* public_hex) {
    if (xp_crypto_load()) return 0;
    xp_evp_pkey* pkey = xp_raw_import("ED25519", public_hex, 0);
    size_t sig_len = 0;
    unsigned char* sig = xp_hex_decode(sig_hex, &sig_len);
    if (!pkey || !sig || sig_len != 64) {
        if (pkey) xp_crypto.EVP_PKEY_free(pkey);
        free(sig);
        return 0;
    }
    xp_evp_md_ctx* ctx = xp_crypto.EVP_MD_CTX_new();
    int valid = ctx &&
        xp_crypto.EVP_DigestVerifyInit(ctx, NULL, NULL, NULL, pkey) == 1 &&
        xp_crypto.EVP_DigestVerify(ctx, sig, sig_len,
            (const unsigned char*)(msg ? msg : ""), msg ? strlen(msg) : 0) == 1;
    if (ctx) xp_crypto.EVP_MD_CTX_free(ctx);
    xp_crypto.EVP_PKEY_free(pkey);
    free(sig);
    return valid ? 1 : 0;
}

int64_t xprt_crypt_x25519_shared(const char* our_private_hex, const char* their_public_hex) {
    int64_t st = xp_crypto_load(); if (st) return st;
    xp_evp_pkey* priv = xp_raw_import("X25519", our_private_hex, 1);
    xp_evp_pkey* pub = xp_raw_import("X25519", their_public_hex, 0);
    if (!priv || !pub) {
        if (priv) xp_crypto.EVP_PKEY_free(priv);
        if (pub) xp_crypto.EVP_PKEY_free(pub);
        return xp_crypt_fail(7, "x25519_shared_secret: keys must be 32 bytes hex");
    }
    xp_evp_pkey_ctx* ctx = xp_crypto.EVP_PKEY_CTX_new(priv, NULL);
    unsigned char secret[32]; size_t secret_len = sizeof(secret);
    int ok = ctx &&
        xp_crypto.EVP_PKEY_derive_init(ctx) == 1 &&
        xp_crypto.EVP_PKEY_derive_set_peer(ctx, pub) == 1 &&
        xp_crypto.EVP_PKEY_derive(ctx, secret, &secret_len) == 1;
    if (ctx) xp_crypto.EVP_PKEY_CTX_free(ctx);
    xp_crypto.EVP_PKEY_free(priv);
    xp_crypto.EVP_PKEY_free(pub);
    if (!ok) return xp_crypt_fail(8, "x25519_shared_secret failed");
    xp_hex_encode(secret, secret_len, 0);
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* Encoding primitives for library/crypt (hex/base64/base32 are
 * encoding, not cryptography). They live in C because arbitrary
 * bytes cannot be constructed as an XPhage str from XPhage code
 * (str is UTF-8 text; a byte >= 0x80 built via char would encode
 * as two bytes). No OpenSSL needed for these. */
static const char xp_b64[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
static const char xp_b64url[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
static const char xp_b32[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567";

int64_t xprt_crypt_encode(const char* kind, const char* data) {
    const unsigned char* in = (const unsigned char*)(data ? data : "");
    size_t n = data ? strlen(data) : 0;
    if (kind && strcmp(kind, "hex") == 0) {
        xp_hex_encode(in, n, 0);
    } else if (kind && (strcmp(kind, "base64") == 0 || strcmp(kind, "base64url") == 0)) {
        const char* alpha = kind[6] == 'u' ? xp_b64url : xp_b64;
        int pad = kind[6] != 'u';
        char* out = (char*)malloc((n + 2) / 3 * 4 + 1);
        if (!out) return xp_crypt_fail(8, "out of memory");
        size_t o = 0;
        for (size_t i = 0; i < n; i += 3) {
            size_t rem = n - i;
            unsigned v = (unsigned)in[i] << 16;
            if (rem > 1) v |= (unsigned)in[i + 1] << 8;
            if (rem > 2) v |= in[i + 2];
            out[o++] = alpha[(v >> 18) & 63];
            out[o++] = alpha[(v >> 12) & 63];
            if (rem > 1) out[o++] = alpha[(v >> 6) & 63];
            else if (pad) out[o++] = '=';
            if (rem > 2) out[o++] = alpha[v & 63];
            else if (pad) out[o++] = '=';
        }
        xp_result_setn(out, o);
        free(out);
    } else if (kind && strcmp(kind, "base32") == 0) {
        char* out = (char*)malloc((n + 4) / 5 * 8 + 1);
        if (!out) return xp_crypt_fail(8, "out of memory");
        size_t o = 0;
        for (size_t i = 0; i < n; i += 5) {
            size_t rem = n - i;
            uint64_t v = 0;
            for (size_t k = 0; k < 5; k++)
                v = (v << 8) | (k < rem ? in[i + k] : 0);
            int chars = rem == 1 ? 2 : rem == 2 ? 4 : rem == 3 ? 5 : rem == 4 ? 7 : 8;
            for (int k = 0; k < 8; k++)
                out[o++] = k < chars ? xp_b32[(v >> (35 - 5 * k)) & 31] : '=';
        }
        xp_result_setn(out, o);
        free(out);
    } else {
        return xp_crypt_fail(7, "unknown encoding");
    }
    xp_errmsg_buf[0] = '\0';
    return 0;
}

static int xp_b64_value(char c, int url) {
    if (c >= 'A' && c <= 'Z') return c - 'A';
    if (c >= 'a' && c <= 'z') return c - 'a' + 26;
    if (c >= '0' && c <= '9') return c - '0' + 52;
    if (url && c == '-') return 62;
    if (url && c == '_') return 63;
    if (!url && c == '+') return 62;
    if (!url && c == '/') return 63;
    return -1;
}

int64_t xprt_crypt_decode(const char* kind, const char* data) {
    if (kind && strcmp(kind, "hex") == 0) {
        size_t n = 0;
        unsigned char* out = xp_hex_decode(data, &n);
        if (!out) return xp_crypt_fail(7, "hex_decode: malformed hex");
        xp_result_setn((const char*)out, n);
        free(out);
    } else if (kind && (strcmp(kind, "base64") == 0 || strcmp(kind, "base64url") == 0)) {
        int url = kind[6] == 'u';
        const char* in = data ? data : "";
        size_t n = strlen(in);
        while (n > 0 && in[n - 1] == '=') n--;
        if (n % 4 == 1) return xp_crypt_fail(7, "base64_decode: malformed base64");
        unsigned char* out = (unsigned char*)malloc(n * 3 / 4 + 3);
        if (!out) return xp_crypt_fail(8, "out of memory");
        size_t o = 0;
        unsigned acc = 0; int acc_bits = 0;
        for (size_t i = 0; i < n; i++) {
            int v = xp_b64_value(in[i], url);
            if (v < 0) { free(out); return xp_crypt_fail(7, "base64_decode: malformed base64"); }
            acc = (acc << 6) | (unsigned)v;
            acc_bits += 6;
            if (acc_bits >= 8) {
                acc_bits -= 8;
                out[o++] = (unsigned char)(acc >> acc_bits);
            }
        }
        xp_result_setn((const char*)out, o);
        free(out);
    } else {
        return xp_crypt_fail(7, "unknown encoding");
    }
    xp_errmsg_buf[0] = '\0';
    return 0;
}

/* Random token: RAND_bytes -> base64url (no padding) in one
 * step, so the random bytes never cross the C-string boundary
 * (where a NUL byte would truncate them). */
int64_t xprt_crypt_rand_token(int64_t n) {
    int64_t st = xp_crypto_load(); if (st) return st;
    if (n < 0 || n > 1048576) return xp_crypt_fail(7, "crypt_rand_token: byte count out of range (0..1048576)");
    unsigned char* buf = (unsigned char*)malloc((size_t)n + 1);
    if (!buf) return xp_crypt_fail(8, "out of memory");
    if (n > 0 && xp_crypto.RAND_bytes(buf, (int)n) != 1) {
        free(buf); return xp_crypt_fail(8, "secure random generation failed");
    }
    char* out = (char*)malloc(((size_t)n + 2) / 3 * 4 + 1);
    if (!out) { free(buf); return xp_crypt_fail(8, "out of memory"); }
    size_t o = 0;
    for (int64_t i = 0; i < n; i += 3) {
        size_t rem = (size_t)(n - i);
        unsigned v = (unsigned)buf[i] << 16;
        if (rem > 1) v |= (unsigned)buf[i + 1] << 8;
        if (rem > 2) v |= buf[i + 2];
        out[o++] = xp_b64url[(v >> 18) & 63];
        out[o++] = xp_b64url[(v >> 12) & 63];
        if (rem > 1) out[o++] = xp_b64url[(v >> 6) & 63];
        if (rem > 2) out[o++] = xp_b64url[v & 63];
    }
    xp_result_setn(out, o);
    free(buf); free(out);
    xp_errmsg_buf[0] = '\0';
    return 0;
}


/* ── AEAD with AAD, KDFs, OTP (RFC 8439/5869/8018/7914/4226/6238).
 * Constructions over OpenSSL EVP/HMAC only -- no hand-rolled
 * primitive. Binary in/out is hex like the rest of crypt. */
static int64_t xp_aead(int enc, int chacha, const char* data,
                       const char* key_hex, const char* nonce_hex,
                       const char* aad) {
    int64_t st = xp_crypto_load(); if (st) return st;
    if (chacha && !xp_crypto.EVP_chacha20_poly1305)
        return xp_crypt_fail(8, "OpenSSL build has no ChaCha20-Poly1305");
    size_t klen=0, nlen=0, dlen=0;
    unsigned char* key = xp_hex_decode(key_hex,&klen);
    unsigned char* nonce = xp_hex_decode(nonce_hex,&nlen);
    unsigned char* in = NULL;
    if (!enc) in = xp_hex_decode(data,&dlen); else dlen = data?strlen(data):0;
    if (!key||klen!=32||!nonce||nlen!=12||(!enc&&(!in||dlen<16))) {
        free(key);free(nonce);free(in);
        return xp_crypt_fail(7,"aead: key 32 bytes hex, nonce 12 bytes hex, ciphertext hex with 16-byte tag");
    }
    size_t plen = enc?dlen:dlen-16;
    unsigned char* out=(unsigned char*)malloc(plen+17);
    xp_evp_cipher_ctx* ctx=xp_crypto.EVP_CIPHER_CTX_new();
    const xp_evp_cipher* cipher = chacha?xp_crypto.EVP_chacha20_poly1305():xp_crypto.EVP_aes_256_gcm();
    int len=0, total=0;
    int ok = ctx && out;
    if (ok && enc) ok = xp_crypto.EVP_EncryptInit_ex(ctx,cipher,NULL,NULL,NULL)==1
        && xp_crypto.EVP_CIPHER_CTX_ctrl(ctx,0x9,12,NULL)==1
        && xp_crypto.EVP_EncryptInit_ex(ctx,NULL,NULL,key,nonce)==1;
    if (ok && !enc) ok = xp_crypto.EVP_DecryptInit_ex(ctx,cipher,NULL,NULL,NULL)==1
        && xp_crypto.EVP_CIPHER_CTX_ctrl(ctx,0x9,12,NULL)==1
        && xp_crypto.EVP_DecryptInit_ex(ctx,NULL,NULL,key,nonce)==1;
    if (ok && aad && *aad) {
        if (enc) ok = xp_crypto.EVP_EncryptUpdate(ctx,NULL,&len,(const unsigned char*)aad,(int)strlen(aad))==1;
        else ok = xp_crypto.EVP_DecryptUpdate(ctx,NULL,&len,(const unsigned char*)aad,(int)strlen(aad))==1;
    }
    if (ok && enc) ok = xp_crypto.EVP_EncryptUpdate(ctx,out,&len,(const unsigned char*)(data?data:""),(int)plen)==1;
    if (ok && !enc) ok = xp_crypto.EVP_DecryptUpdate(ctx,out,&len,in,(int)plen)==1;
    if (ok) total=len;
    if (ok && !enc) ok = xp_crypto.EVP_CIPHER_CTX_ctrl(ctx,0x11,16,in+plen)==1;
    if (ok && enc) ok = xp_crypto.EVP_EncryptFinal_ex(ctx,out+total,&len)==1;
    if (ok && !enc) ok = xp_crypto.EVP_DecryptFinal_ex(ctx,out+total,&len)==1;
    if (ok) total+=len;
    if (ok && enc) ok = xp_crypto.EVP_CIPHER_CTX_ctrl(ctx,0x10,16,out+total)==1;
    if (ctx) xp_crypto.EVP_CIPHER_CTX_free(ctx);
    free(key);free(nonce);free(in);
    if (!ok){free(out);return xp_crypt_fail(8,enc?"aead encrypt failed":"aead decrypt failed (wrong key/nonce/aad or tampered)");}
    if (enc) xp_hex_encode(out,(size_t)total+16,0); else xp_result_setn((const char*)out,(size_t)total);
    free(out); xp_errmsg_buf[0]='\0'; return 0;
}
int64_t xprt_crypt_aes_encrypt_aad(const char* p,const char* k,const char* iv,const char* aad){return xp_aead(1,0,p,k,iv,aad);}
int64_t xprt_crypt_aes_decrypt_aad(const char* c,const char* k,const char* iv,const char* aad){return xp_aead(0,0,c,k,iv,aad);}
int64_t xprt_crypt_chacha_encrypt(const char* p,const char* k,const char* n,const char* aad){return xp_aead(1,1,p,k,n,aad);}
int64_t xprt_crypt_chacha_decrypt(const char* c,const char* k,const char* n,const char* aad){return xp_aead(0,1,c,k,n,aad);}

int64_t xprt_crypt_hkdf_sha256(const char* ikm_hex,const char* salt_hex,const char* info,int64_t out_len){
    int64_t st=xp_crypto_load(); if(st)return st;
    if(out_len<1||out_len>255*32) return xp_crypt_fail(7,"hkdf_sha256: output length 1..8160");
    size_t ilen=0,slen=0; unsigned char* ikm=xp_hex_decode(ikm_hex,&ilen);
    unsigned char* salt=(salt_hex&&*salt_hex)?xp_hex_decode(salt_hex,&slen):NULL;
    if(!ikm||(salt_hex&&*salt_hex&&!salt)){free(ikm);free(salt);return xp_crypt_fail(7,"hkdf_sha256: ikm/salt must be hex");}
    unsigned char zeros[32]={0}; unsigned char prk[32]; unsigned int plen=0;
    if(!xp_crypto.HMAC(xp_crypto.EVP_sha256(),salt?salt:zeros,salt?(int)slen:32,ikm,ilen,prk,&plen)){
        free(ikm);free(salt);return xp_crypt_fail(8,"hkdf extract failed");}
    free(ikm);free(salt);
    unsigned char* out=(unsigned char*)malloc((size_t)out_len);
    unsigned char t[32]; size_t done=0; int have_t=0;
    for(unsigned char ctr=1;done<(size_t)out_len;ctr++){
        /* HMAC(prk, T_prev || info || ctr) via two-step: build msg */
        size_t il2=info?strlen(info):0;
        unsigned char* msg=(unsigned char*)malloc((have_t?32:0)+il2+1);
        size_t m=0; if(have_t){memcpy(msg,t,32);m=32;}
        if(il2){memcpy(msg+m,info,il2);m+=il2;} msg[m++]=ctr;
        unsigned int tl=0;
        int ok=xp_crypto.HMAC(xp_crypto.EVP_sha256(),prk,32,msg,m,t,&tl)!=NULL;
        free(msg); if(!ok){free(out);return xp_crypt_fail(8,"hkdf expand failed");}
        have_t=1; size_t take=(size_t)out_len-done; if(take>32)take=32;
        memcpy(out+done,t,take); done+=take;
    }
    xp_hex_encode(out,(size_t)out_len,0); free(out); xp_errmsg_buf[0]='\0'; return 0;
}
int64_t xprt_crypt_pbkdf2_sha256(const char* pass,const char* salt_hex,int64_t iter,int64_t out_len){
    int64_t st=xp_crypto_load(); if(st)return st;
    if(!xp_crypto.PKCS5_PBKDF2_HMAC) return xp_crypt_fail(8,"OpenSSL build has no PBKDF2");
    if(iter<1||iter>10000000||out_len<1||out_len>1024) return xp_crypt_fail(7,"pbkdf2_sha256: iterations 1..10000000, output 1..1024");
    size_t slen=0; unsigned char* salt=xp_hex_decode(salt_hex,&slen);
    if(!salt||slen==0){free(salt);return xp_crypt_fail(7,"pbkdf2_sha256: salt must be non-empty hex");}
    unsigned char* out=(unsigned char*)malloc((size_t)out_len);
    int ok=xp_crypto.PKCS5_PBKDF2_HMAC(pass?pass:"",pass?(int)strlen(pass):0,salt,(int)slen,(int)iter,xp_crypto.EVP_sha256(),(int)out_len,out)==1;
    free(salt); if(!ok){free(out);return xp_crypt_fail(8,"pbkdf2 failed");}
    xp_hex_encode(out,(size_t)out_len,0); free(out); xp_errmsg_buf[0]='\0'; return 0;
}
int64_t xprt_crypt_scrypt(const char* pass,const char* salt_hex,int64_t n,int64_t r,int64_t p,int64_t out_len){
    int64_t st=xp_crypto_load(); if(st)return st;
    if(!xp_crypto.EVP_PBE_scrypt) return xp_crypt_fail(8,"OpenSSL build has no scrypt");
    if(n<2||(n&(n-1))!=0||n>1048576||r<1||r>64||p<1||p>64||out_len<1||out_len>1024)
        return xp_crypt_fail(7,"scrypt: N power of two 2..1048576, r/p 1..64, output 1..1024");
    size_t slen=0; unsigned char* salt=xp_hex_decode(salt_hex,&slen);
    if(!salt||slen==0){free(salt);return xp_crypt_fail(7,"scrypt: salt must be non-empty hex");}
    unsigned char* out=(unsigned char*)malloc((size_t)out_len);
    uint64_t maxmem=(uint64_t)256*n*r*p+1048576;
    int ok=xp_crypto.EVP_PBE_scrypt(pass?pass:"",pass?strlen(pass):0,salt,slen,(uint64_t)n,(uint64_t)r,(uint64_t)p,maxmem,out,(size_t)out_len)==1;
    free(salt); if(!ok){free(out);return xp_crypt_fail(8,"scrypt failed (parameters too large?)");}
    xp_hex_encode(out,(size_t)out_len,0); free(out); xp_errmsg_buf[0]='\0'; return 0;
}
/* HOTP (RFC 4226) / TOTP (RFC 6238, SHA-1, 30s step default in
 * the XPhage layer): secret hex, result zero-padded decimal. */
int64_t xprt_crypt_hotp(const char* secret_hex,int64_t counter,int64_t digits){
    int64_t st=xp_crypto_load(); if(st)return st;
    if(counter<0||digits<6||digits>10) return xp_crypt_fail(7,"hotp: counter >= 0, digits 6..10");
    size_t slen=0; unsigned char* secret=xp_hex_decode(secret_hex,&slen);
    if(!secret||slen==0){free(secret);return xp_crypt_fail(7,"hotp: secret must be non-empty hex");}
    unsigned char msg[8]; uint64_t c=(uint64_t)counter;
    for(int i=7;i>=0;i--){msg[i]=(unsigned char)(c&0xff);c>>=8;}
    const xp_evp_md* md=xp_crypto.EVP_get_digestbyname("sha1");
    unsigned char mac[64]; unsigned int mlen=0;
    int ok=md&&xp_crypto.HMAC(md,secret,(int)slen,msg,8,mac,&mlen)!=NULL;
    free(secret); if(!ok) return xp_crypt_fail(8,"hotp HMAC failed");
    int off=mac[mlen-1]&15;
    uint32_t v=((uint32_t)(mac[off]&127)<<24)|((uint32_t)mac[off+1]<<16)|((uint32_t)mac[off+2]<<8)|mac[off+3];
    uint32_t mod=1; for(int i=0;i<digits;i++)mod*=10;
    char out[16]; snprintf(out,sizeof(out),"%0*u",(int)digits,v%mod);
    xp_result_set(out); xp_errmsg_buf[0]='\0'; return 0;
}
/* Constant-time equality over the raw strings (lengths are not
 * secret; content comparison does not early-exit). */
int64_t xprt_crypt_const_time_eq(const char* a,const char* b){
    size_t la=a?strlen(a):0, lb=b?strlen(b):0;
    unsigned diff=(unsigned)(la^lb);
    size_t n=la>lb?la:lb;
    for(size_t i=0;i<n;i++){
        unsigned char ca=i<la?(unsigned char)a[i]:0;
        unsigned char cb=i<lb?(unsigned char)b[i]:0;
        diff|=(unsigned)(ca^cb);
    }
    return diff==0?1:0;
}
/* HMAC-SHA256 as base64url of the raw MAC (JWT HS256 signing):
 * the raw bytes never cross the C-string boundary. */
int64_t xprt_crypt_hmac_b64url(const char* data,const char* key){
    int64_t st=xp_crypto_load(); if(st)return st;
    unsigned char mac[32]; unsigned int mlen=0;
    if(!xp_crypto.HMAC(xp_crypto.EVP_sha256(),key?key:"",key?(int)strlen(key):0,
        (const unsigned char*)(data?data:""),data?strlen(data):0,mac,&mlen))
        return xp_crypt_fail(8,"HMAC failed");
    char out[64]; size_t o=0;
    for(size_t i=0;i<mlen;i+=3){
        size_t rem=mlen-i; unsigned v=(unsigned)mac[i]<<16;
        if(rem>1)v|=(unsigned)mac[i+1]<<8; if(rem>2)v|=mac[i+2];
        out[o++]=xp_b64url[(v>>18)&63]; out[o++]=xp_b64url[(v>>12)&63];
        if(rem>1)out[o++]=xp_b64url[(v>>6)&63];
        if(rem>2)out[o++]=xp_b64url[v&63];
    }
    xp_result_setn(out,o); xp_errmsg_buf[0]='\0'; return 0;
}

// ─────────────────────────────────────────────────────────────
// TASK primitives (task stdlib module): OS threads, bounded
// channels, atomic int, mutex. See xprt.h for the contract.
//
// Handle tables: one per kind, guarded by xp_task_table_mutex.
// A handle encodes (generation << 32) | (slot + 1); freeing or
// joining bumps the slot generation, so a stale handle never
// aliases a later object. Channel/atomic/mutex objects are
// heap-allocated and intentionally NOT freed on *_free (the
// slot is released and the object marked dead): another task
// may be blocked inside send/recv/with_lock holding the object
// pointer, and waking it to a named panic is defined behaviour
// where freeing under it would be use-after-free. The leak is
// one small object per freed handle, bounded by the number of
// handles a program creates and frees.
// ─────────────────────────────────────────────────────────────
typedef int64_t (*XpTaskFn)(void* env);
static void xp_task_panic(const char* msg) { xprt_panic(xprt_str_new(msg)); }

static XP_TLS int64_t xp_task_tls_id = -1;
static int64_t xp_task_next_id = 0; /* atomic; main task is 0 */
int64_t xprt_task_current_id(void) {
    if (xp_task_tls_id < 0)
        xp_task_tls_id = xp_atomic_add(&xp_task_next_id, 1) - 1;
    return xp_task_tls_id;
}
void xprt_task_yield(void) {
#ifdef _WIN32
    SwitchToThread();
#else
    sched_yield();
#endif
}

typedef struct {
    void* box;              /* closure box, retained by spawn */
    int64_t result;
    int state;              /* 0 running, 1 done, 2 joining */
    int64_t owner_id;       /* task id of the spawned thread */
#ifdef _WIN32
    HANDLE thread;
#else
    pthread_t thread;
#endif
} XpTask;

static xp_mutex_t xp_task_table_mutex = XP_MUTEX_INIT;
#define XP_TASK_TABLE(T) \
    static T** xp_##T##_slots = NULL; \
    static int64_t* xp_##T##_gens = NULL; \
    static int64_t xp_##T##_count = 0, xp_##T##_cap = 0

/* Caller holds xp_task_table_mutex. Returns the encoded handle. */
#define XP_TASK_TABLE_PUT(T, obj)                                       \
    do {                                                                \
        int64_t idx_ = -1;                                              \
        for (int64_t i_ = 0; i_ < xp_##T##_count; i_++)                \
            if (!xp_##T##_slots[i_]) { idx_ = i_; break; }              \
        if (idx_ < 0) {                                                 \
            if (xp_##T##_count == xp_##T##_cap) {                       \
                int64_t ncap_ = xp_##T##_cap ? xp_##T##_cap * 2 : 16;   \
                xp_##T##_slots = (T**)realloc(xp_##T##_slots,           \
                    (size_t)ncap_ * sizeof(T*));                        \
                xp_##T##_gens = (int64_t*)realloc(xp_##T##_gens,        \
                    (size_t)ncap_ * sizeof(int64_t));                   \
                if (!xp_##T##_slots || !xp_##T##_gens)                  \
                    xp_task_panic("task: out of memory");               \
                for (int64_t i_ = xp_##T##_cap; i_ < ncap_; i_++) {     \
                    xp_##T##_slots[i_] = NULL; xp_##T##_gens[i_] = 1;   \
                }                                                       \
                xp_##T##_cap = ncap_;                                   \
            }                                                           \
            idx_ = xp_##T##_count++;                                    \
        }                                                               \
        xp_##T##_slots[idx_] = (obj);                                   \
        handle = (xp_##T##_gens[idx_] << 32) | (idx_ + 1);              \
    } while (0)

/* Caller holds xp_task_table_mutex. NULL for a stale handle. */
#define XP_TASK_TABLE_GET(T, handle)                                    \
    (((handle) > 0 && ((handle) & 0xffffffffLL) >= 1 &&                 \
      ((handle) & 0xffffffffLL) <= xp_##T##_count &&                    \
      xp_##T##_gens[((handle) & 0xffffffffLL) - 1] == ((handle) >> 32)) \
        ? xp_##T##_slots[((handle) & 0xffffffffLL) - 1] : NULL)

/* Caller holds xp_task_table_mutex. Releases the slot. */
#define XP_TASK_TABLE_DEL(T, handle)                                    \
    do {                                                                \
        int64_t idx_ = ((handle) & 0xffffffffLL) - 1;                   \
        xp_##T##_slots[idx_] = NULL;                                    \
        xp_##T##_gens[idx_]++;                                          \
    } while (0)

XP_TASK_TABLE(XpTask);

static void xp_task_run(XpTask* t) {
    t->owner_id = xprt_task_current_id();
    void** box = (void**)t->box;
    XpTaskFn fn = (XpTaskFn)box[0];
    int64_t r = fn(box[1]);
    xprt_closure_release(t->box);
    xp_mutex_lock(&xp_task_table_mutex);
    t->result = r;
    t->state = 1;
    xp_mutex_unlock(&xp_task_table_mutex);
}
#ifdef _WIN32
static DWORD WINAPI xp_task_thread_proc(LPVOID p) { xp_task_run((XpTask*)p); return 0; }
#else
static void* xp_task_thread_proc(void* p) { xp_task_run((XpTask*)p); return NULL; }
#endif

int64_t xprt_task_spawn(void* closure_box) {
    if (!closure_box || !((void**)closure_box)[0])
        xp_task_panic("task_spawn: empty closure (it was never assigned a value)");
    (void)xprt_task_current_id(); /* main task claims id 0 first */
    XpTask* t = (XpTask*)calloc(1, sizeof(XpTask));
    if (!t) xp_task_panic("task_spawn: out of memory");
    t->box = closure_box;
    t->owner_id = -1;
    xprt_closure_retain(closure_box);
    xp_mutex_lock(&xp_task_table_mutex);
    int64_t handle;
    XP_TASK_TABLE_PUT(XpTask, t);
    xp_mutex_unlock(&xp_task_table_mutex);
#ifdef _WIN32
    t->thread = CreateThread(NULL, 0, xp_task_thread_proc, t, 0, NULL);
    int ok = t->thread != NULL;
#else
    int ok = pthread_create(&t->thread, NULL, xp_task_thread_proc, t) == 0;
#endif
    if (!ok) {
        xp_mutex_lock(&xp_task_table_mutex);
        XP_TASK_TABLE_DEL(XpTask, handle);
        xp_mutex_unlock(&xp_task_table_mutex);
        xprt_closure_release(closure_box);
        free(t);
        xp_task_panic("task_spawn: could not create an OS thread");
    }
    return handle;
}

int64_t xprt_task_join(int64_t handle) {
    xp_mutex_lock(&xp_task_table_mutex);
    XpTask* t = XP_TASK_TABLE_GET(XpTask, handle);
    if (!t) {
        xp_mutex_unlock(&xp_task_table_mutex);
        xp_task_panic("task_join: unknown or already-joined task handle");
    }
    if (t->state == 2) {
        xp_mutex_unlock(&xp_task_table_mutex);
        xp_task_panic("task_join: another task is already joining this handle");
    }
    if (t->owner_id >= 0 && t->owner_id == xprt_task_current_id()) {
        xp_mutex_unlock(&xp_task_table_mutex);
        xp_task_panic("task_join: a task cannot join itself");
    }
    t->state = 2;
    xp_mutex_unlock(&xp_task_table_mutex);
#ifdef _WIN32
    WaitForSingleObject(t->thread, INFINITE);
    CloseHandle(t->thread);
#else
    pthread_join(t->thread, NULL);
#endif
    int64_t r = t->result;
    xp_mutex_lock(&xp_task_table_mutex);
    XP_TASK_TABLE_DEL(XpTask, handle);
    xp_mutex_unlock(&xp_task_table_mutex);
    free(t);
    return r;
}

/* ── bounded channel of int ─────────────────────────────────── */
typedef struct {
    xp_mutex_t mutex;
    xp_cond_t not_empty, not_full;
    int64_t* buf;
    int64_t cap, head, len;
    int closed, dead;
} XpTaskChannel;
XP_TASK_TABLE(XpTaskChannel);
static XP_TLS int64_t xp_task_recv_ok_tls = 0;
int64_t xprt_task_recv_ok(void) { return xp_task_recv_ok_tls; }

static XpTaskChannel* xp_task_channel_of(int64_t handle, const char* what) {
    xp_mutex_lock(&xp_task_table_mutex);
    XpTaskChannel* c = XP_TASK_TABLE_GET(XpTaskChannel, handle);
    xp_mutex_unlock(&xp_task_table_mutex);
    if (!c) {
        char msg[128];
        snprintf(msg, sizeof msg, "%s: unknown or freed channel handle", what);
        xp_task_panic(msg);
    }
    return c;
}

int64_t xprt_task_channel(int64_t capacity) {
    if (capacity < 1)
        xp_task_panic("task_channel: capacity must be at least 1");
    XpTaskChannel* c = (XpTaskChannel*)calloc(1, sizeof(XpTaskChannel));
    if (!c) xp_task_panic("task_channel: out of memory");
    c->buf = (int64_t*)malloc((size_t)capacity * sizeof(int64_t));
    if (!c->buf) xp_task_panic("task_channel: out of memory");
    c->cap = capacity;
    xp_mutex_init(&c->mutex);
    xp_cond_init(&c->not_empty);
    xp_cond_init(&c->not_full);
    xp_mutex_lock(&xp_task_table_mutex);
    int64_t handle;
    XP_TASK_TABLE_PUT(XpTaskChannel, c);
    xp_mutex_unlock(&xp_task_table_mutex);
    return handle;
}

void xprt_task_send(int64_t handle, int64_t value) {
    XpTaskChannel* c = xp_task_channel_of(handle, "task_send");
    xp_mutex_lock(&c->mutex);
    while (c->len == c->cap && !c->closed && !c->dead)
        xp_cond_wait(&c->not_full, &c->mutex);
    if (c->dead) { xp_mutex_unlock(&c->mutex); xp_task_panic("task_send: channel was freed"); }
    if (c->closed) { xp_mutex_unlock(&c->mutex); xp_task_panic("task_send: channel is closed"); }
    c->buf[(c->head + c->len) % c->cap] = value;
    c->len++;
    xp_cond_signal(&c->not_empty);
    xp_mutex_unlock(&c->mutex);
}

int64_t xprt_task_recv(int64_t handle) {
    XpTaskChannel* c = xp_task_channel_of(handle, "task_recv");
    xp_mutex_lock(&c->mutex);
    while (c->len == 0 && !c->closed && !c->dead)
        xp_cond_wait(&c->not_empty, &c->mutex);
    if (c->dead) { xp_mutex_unlock(&c->mutex); xp_task_panic("task_recv: channel was freed"); }
    if (c->len == 0) { /* closed and drained */
        xp_mutex_unlock(&c->mutex);
        xp_task_recv_ok_tls = 0;
        return 0;
    }
    int64_t v = c->buf[c->head];
    c->head = (c->head + 1) % c->cap;
    c->len--;
    xp_task_recv_ok_tls = 1;
    xp_cond_signal(&c->not_full);
    xp_mutex_unlock(&c->mutex);
    return v;
}

void xprt_task_close(int64_t handle) {
    XpTaskChannel* c = xp_task_channel_of(handle, "task_close");
    xp_mutex_lock(&c->mutex);
    c->closed = 1;
    xp_cond_broadcast(&c->not_empty);
    xp_cond_broadcast(&c->not_full);
    xp_mutex_unlock(&c->mutex);
}

void xprt_task_channel_free(int64_t handle) {
    XpTaskChannel* c = xp_task_channel_of(handle, "task_channel_free");
    xp_mutex_lock(&xp_task_table_mutex);
    XP_TASK_TABLE_DEL(XpTaskChannel, handle);
    xp_mutex_unlock(&xp_task_table_mutex);
    xp_mutex_lock(&c->mutex);
    c->dead = 1;
    xp_cond_broadcast(&c->not_empty);
    xp_cond_broadcast(&c->not_full);
    xp_mutex_unlock(&c->mutex);
    /* object intentionally leaked: see the table comment above */
}

/* ── atomic int ─────────────────────────────────────────────── */
typedef struct { int64_t value; int64_t dead; } XpTaskAtomic;
XP_TASK_TABLE(XpTaskAtomic);

static XpTaskAtomic* xp_task_atomic_of(int64_t handle, const char* what) {
    xp_mutex_lock(&xp_task_table_mutex);
    XpTaskAtomic* a = XP_TASK_TABLE_GET(XpTaskAtomic, handle);
    xp_mutex_unlock(&xp_task_table_mutex);
    if (!a || xp_atomic_load(&a->dead)) {
        char msg[128];
        snprintf(msg, sizeof msg, "%s: unknown or freed atomic handle", what);
        xp_task_panic(msg);
    }
    return a;
}

int64_t xprt_task_atomic_new(int64_t initial) {
    XpTaskAtomic* a = (XpTaskAtomic*)calloc(1, sizeof(XpTaskAtomic));
    if (!a) xp_task_panic("task_atomic: out of memory");
    a->value = initial;
    xp_mutex_lock(&xp_task_table_mutex);
    int64_t handle;
    XP_TASK_TABLE_PUT(XpTaskAtomic, a);
    xp_mutex_unlock(&xp_task_table_mutex);
    return handle;
}
int64_t xprt_task_atomic_get(int64_t h) {
    return xp_atomic_load(&xp_task_atomic_of(h, "task_atomic_get")->value);
}
void xprt_task_atomic_set(int64_t h, int64_t v) {
    xp_atomic_swap(&xp_task_atomic_of(h, "task_atomic_set")->value, v);
}
int64_t xprt_task_atomic_add(int64_t h, int64_t d) {
    return xp_atomic_add(&xp_task_atomic_of(h, "task_atomic_add")->value, d);
}
int64_t xprt_task_atomic_swap(int64_t h, int64_t v) {
    return xp_atomic_swap(&xp_task_atomic_of(h, "task_atomic_swap")->value, v);
}
int64_t xprt_task_atomic_cas(int64_t h, int64_t expected, int64_t desired) {
    return xp_atomic_cas(&xp_task_atomic_of(h, "task_atomic_cas")->value,
                         expected, desired) ? 1 : 0;
}
void xprt_task_atomic_free(int64_t h) {
    XpTaskAtomic* a = xp_task_atomic_of(h, "task_atomic_free");
    xp_mutex_lock(&xp_task_table_mutex);
    XP_TASK_TABLE_DEL(XpTaskAtomic, h);
    xp_mutex_unlock(&xp_task_table_mutex);
    xp_atomic_swap(&a->dead, 1); /* object leaked: see table comment */
}

/* ── mutex (closure-guarded: the lock cannot be forgotten) ──── */
typedef struct {
    xp_mutex_t mutex;
    int64_t owner; /* task id of holder, -1 when free (atomic) */
    int64_t dead;
} XpTaskMutex;
XP_TASK_TABLE(XpTaskMutex);

static XpTaskMutex* xp_task_mutex_of(int64_t handle, const char* what) {
    xp_mutex_lock(&xp_task_table_mutex);
    XpTaskMutex* m = XP_TASK_TABLE_GET(XpTaskMutex, handle);
    xp_mutex_unlock(&xp_task_table_mutex);
    if (!m || xp_atomic_load(&m->dead)) {
        char msg[128];
        snprintf(msg, sizeof msg, "%s: unknown or freed mutex handle", what);
        xp_task_panic(msg);
    }
    return m;
}

int64_t xprt_task_mutex_new(void) {
    XpTaskMutex* m = (XpTaskMutex*)calloc(1, sizeof(XpTaskMutex));
    if (!m) xp_task_panic("task_mutex: out of memory");
    xp_mutex_init(&m->mutex);
    m->owner = -1;
    xp_mutex_lock(&xp_task_table_mutex);
    int64_t handle;
    XP_TASK_TABLE_PUT(XpTaskMutex, m);
    xp_mutex_unlock(&xp_task_table_mutex);
    return handle;
}

int64_t xprt_task_with_lock(int64_t handle, void* closure_box) {
    if (!closure_box || !((void**)closure_box)[0])
        xp_task_panic("task_with_lock: empty closure (it was never assigned a value)");
    XpTaskMutex* m = xp_task_mutex_of(handle, "task_with_lock");
    int64_t me = xprt_task_current_id();
    if (xp_atomic_load(&m->owner) == me)
        xp_task_panic("task_with_lock: mutex already held by this task (task mutexes are not recursive)");
    xprt_closure_retain(closure_box);
    xp_mutex_lock(&m->mutex);
    if (xp_atomic_load(&m->dead)) {
        xp_mutex_unlock(&m->mutex);
        xprt_closure_release(closure_box);
        xp_task_panic("task_with_lock: mutex was freed");
    }
    xp_atomic_swap(&m->owner, me);
    void** box = (void**)closure_box;
    int64_t r = ((XpTaskFn)box[0])(box[1]);
    xp_atomic_swap(&m->owner, -1);
    xp_mutex_unlock(&m->mutex);
    xprt_closure_release(closure_box);
    return r;
}

void xprt_task_mutex_free(int64_t handle) {
    XpTaskMutex* m = xp_task_mutex_of(handle, "task_mutex_free");
    if (xp_atomic_load(&m->owner) == xprt_task_current_id())
        xp_task_panic("task_mutex_free: mutex is held by this task");
    xp_mutex_lock(&xp_task_table_mutex);
    XP_TASK_TABLE_DEL(XpTaskMutex, handle);
    xp_mutex_unlock(&xp_task_table_mutex);
    xp_atomic_swap(&m->dead, 1); /* object leaked: see table comment */
}

/* ── result slot (typed Echo: one byte string + one double) ── */
typedef struct {
    char* str;      /* owned copy, NUL-terminated, len bytes */
    int64_t len;
    double num;
    int64_t dead;
} XpTaskSlot;
XP_TASK_TABLE(XpTaskSlot);

static XpTaskSlot* xp_task_slot_of(int64_t handle, const char* what) {
    xp_mutex_lock(&xp_task_table_mutex);
    XpTaskSlot* sl = XP_TASK_TABLE_GET(XpTaskSlot, handle);
    xp_mutex_unlock(&xp_task_table_mutex);
    if (!sl || xp_atomic_load(&sl->dead)) {
        char msg[128];
        snprintf(msg, sizeof msg, "%s: unknown or freed result slot handle", what);
        xp_task_panic(msg);
    }
    return sl;
}

int64_t xprt_task_slot_new(void) {
    XpTaskSlot* sl = (XpTaskSlot*)calloc(1, sizeof(XpTaskSlot));
    if (!sl) xp_task_panic("task_slot: out of memory");
    xp_mutex_lock(&xp_task_table_mutex);
    int64_t handle;
    XP_TASK_TABLE_PUT(XpTaskSlot, sl);
    xp_mutex_unlock(&xp_task_table_mutex);
    return handle;
}
void xprt_task_slot_set_str(int64_t handle, const char* v, int64_t len) {
    XpTaskSlot* sl = xp_task_slot_of(handle, "task_slot_set_str");
    if (len < 0) len = 0;
    char* copy = (char*)malloc((size_t)len + 1);
    if (!copy) xp_task_panic("task_slot_set_str: out of memory");
    if (len > 0 && v) memcpy(copy, v, (size_t)len);
    copy[len] = '\0';
    xp_mutex_lock(&xp_task_table_mutex);
    char* old = sl->str;
    sl->str = copy;
    sl->len = len;
    xp_mutex_unlock(&xp_task_table_mutex);
    free(old);
}
const char* xprt_task_slot_get_str(int64_t handle) {
    XpTaskSlot* sl = xp_task_slot_of(handle, "task_slot_get_str");
    xp_mutex_lock(&xp_task_table_mutex);
    const char* v = sl->str ? sl->str : "";
    xp_mutex_unlock(&xp_task_table_mutex);
    return v;
}
int64_t xprt_task_slot_get_len(int64_t handle) {
    XpTaskSlot* sl = xp_task_slot_of(handle, "task_slot_get_len");
    xp_mutex_lock(&xp_task_table_mutex);
    int64_t n = sl->len;
    xp_mutex_unlock(&xp_task_table_mutex);
    return n;
}
int64_t xprt_task_slot_get_byte(int64_t handle, int64_t i) {
    XpTaskSlot* sl = xp_task_slot_of(handle, "task_slot_get_byte");
    xp_mutex_lock(&xp_task_table_mutex);
    int64_t b = (sl->str && i >= 0 && i < sl->len)
        ? (uint8_t)sl->str[i] : 0;
    xp_mutex_unlock(&xp_task_table_mutex);
    return b;
}
void xprt_task_slot_set_float(int64_t handle, double v) {
    XpTaskSlot* sl = xp_task_slot_of(handle, "task_slot_set_float");
    xp_mutex_lock(&xp_task_table_mutex);
    sl->num = v;
    xp_mutex_unlock(&xp_task_table_mutex);
}
double xprt_task_slot_get_float(int64_t handle) {
    XpTaskSlot* sl = xp_task_slot_of(handle, "task_slot_get_float");
    xp_mutex_lock(&xp_task_table_mutex);
    double v = sl->num;
    xp_mutex_unlock(&xp_task_table_mutex);
    return v;
}
void xprt_task_slot_free(int64_t handle) {
    XpTaskSlot* sl = xp_task_slot_of(handle, "task_slot_free");
    xp_mutex_lock(&xp_task_table_mutex);
    XP_TASK_TABLE_DEL(XpTaskSlot, handle);
    char* old = sl->str;
    sl->str = NULL;
    sl->len = 0;
    xp_mutex_unlock(&xp_task_table_mutex);
    xp_atomic_swap(&sl->dead, 1); /* object leaked: see table comment */
    free(old);
}

// ─────────────────────────────────────────────────────────────
// GFX primitives (gfx stdlib module): SDL2 window + 2D renderer
// + events, OpenGL basic triangles, BOTH loaded at runtime
// (the OpenSSL pattern): no -lSDL2/-lGL link dependency, and a
// machine without SDL2 gets gfx_available() == 0 plus a named
// error instead of a dynamic-loader failure at program start.
// One window at a time, main task only (SDL requirement).
// ─────────────────────────────────────────────────────────────
typedef struct { int32_t x, y, w, h; } XpSdlRect;
static struct {
    int tried, loaded;
    int (*Init)(uint32_t);
    void (*Quit)(void);
    void* (*CreateWin)(const char*, int, int, int, int, uint32_t); /* not CreateWindow: windows.h macro */
    void* (*CreateRenderer)(void*, int, uint32_t);
    void (*DestroyRenderer)(void*);
    void (*DestroyWindow)(void*);
    int (*SetRenderDrawColor)(void*, uint8_t, uint8_t, uint8_t, uint8_t);
    int (*RenderClear)(void*);
    void (*RenderPresent)(void*);
    int (*RenderFillRect)(void*, const XpSdlRect*);
    int (*RenderDrawLine)(void*, int, int, int, int);
    int (*RenderDrawPoint)(void*, int, int);
    int (*RenderReadPixels)(void*, const XpSdlRect*, uint32_t, void*, int);
    int (*PollEvent)(void*);
    uint32_t (*GetMouseState)(int*, int*);
    void (*Delay)(uint32_t);
    uint32_t (*GetTicks)(void);
    const char* (*GetError)(void);
    void (*ClearError)(void);
    void* (*GL_CreateContext)(void*);
    void (*GL_SwapWindow)(void*);
    int (*GL_SetAttribute)(int, int);
    /* Optional (image/audio): loaded when present, not required
       for the window/drawing surface. */
    int (*InitSubSystem)(uint32_t);
    void* (*CreateTexture)(void*, uint32_t, int, int, int);
    void (*DestroyTexture)(void*);
    int (*UpdateTexture)(void*, const XpSdlRect*, const void*, int);
    int (*RenderCopy)(void*, void*, const XpSdlRect*, const XpSdlRect*);
    uint32_t (*OpenAudioDevice)(const char*, int, const void*, void*, int);
    void (*CloseAudioDevice)(uint32_t);
    int (*QueueAudio)(uint32_t, const void*, uint32_t);
    uint32_t (*GetQueuedAudioSize)(uint32_t);
    void (*PauseAudioDevice)(uint32_t, int);
    void (*ClearQueuedAudio)(uint32_t);
} xp_sdl;
static struct {
    int tried, loaded;
    void (*ClearColor)(float, float, float, float);
    void (*Clear)(uint32_t);
    void (*Begin)(uint32_t);
    void (*End)(void);
    void (*Color3f)(float, float, float);
    void (*Vertex3f)(float, float, float);
    void (*Flush)(void);
    void (*ReadPixels)(int, int, int, int, uint32_t, uint32_t, void*);
} xp_gl;

static XP_TLS char xp_gfx_err[256] = "";
static void* xp_gfx_window = NULL;
static void* xp_gfx_renderer = NULL;
static void* xp_gfx_glctx = NULL;
static int xp_gfx_gl_mode = 0;
static int xp_gfx_quit = 0;
static uint8_t xp_gfx_keys[512];
static int64_t xp_gfx_w = 0, xp_gfx_h = 0;

#define XP_GFX_MAX_IMAGES 64
#define XP_GFX_MAX_AUDIO 64
static struct { void* tex; int w, h; int gen; } xp_gfx_images[XP_GFX_MAX_IMAGES];
static struct {
    uint8_t* pcm; uint32_t bytes;
    int freq, channels, bits, gen;
} xp_gfx_audio[XP_GFX_MAX_AUDIO];
static uint32_t xp_gfx_audio_dev = 0;
static int xp_gfx_audio_freq = 0, xp_gfx_audio_ch = 0, xp_gfx_audio_bits = 0;

static int64_t xp_gfx_fail(const char* msg) {
    const char* sdl_err = (xp_sdl.loaded && xp_sdl.GetError) ? xp_sdl.GetError() : "";
    if (sdl_err && sdl_err[0])
        snprintf(xp_gfx_err, sizeof xp_gfx_err, "%s: %s", msg, sdl_err);
    else
        snprintf(xp_gfx_err, sizeof xp_gfx_err, "%s", msg);
    return 0;
}
const char* xprt_gfx_last_error(void) { return xp_gfx_err; }

#define XP_SDL_SYM(name) \
    do { xp_sdl.name = (void*)xp_dl_sym(lib, "SDL_" #name); \
         if (!xp_sdl.name) ok = 0; } while (0)
static int xp_sdl_load_locked(void) {
    if (xp_sdl.loaded) return 1;
    if (xp_sdl.tried) return 0;
    xp_sdl.tried = 1;
    static const char* names[] = {
#ifdef _WIN32
        "SDL2.dll",
#elif defined(__APPLE__)
        "libSDL2-2.0.0.dylib", "/opt/homebrew/lib/libSDL2-2.0.0.dylib",
        "/usr/local/lib/libSDL2-2.0.0.dylib", "libSDL2.dylib",
#else
        "libSDL2-2.0.so.0", "libSDL2.so",
#endif
        NULL
    };
    xp_dl_t lib = NULL;
    for (int i = 0; names[i] && !lib; i++) lib = xp_dl_open(names[i]);
    if (!lib) {
        snprintf(xp_gfx_err, sizeof xp_gfx_err,
                 "SDL2 library not found (install SDL2: libsdl2-2.0-0 / brew sdl2 / SDL2.dll next to the program)");
        return 0;
    }
    int ok = 1;
    XP_SDL_SYM(Init); XP_SDL_SYM(Quit);
    xp_sdl.CreateWin = (void*)xp_dl_sym(lib, "SDL_CreateWindow"); if (!xp_sdl.CreateWin) ok = 0;
    XP_SDL_SYM(CreateRenderer); XP_SDL_SYM(DestroyRenderer);
    XP_SDL_SYM(DestroyWindow); XP_SDL_SYM(SetRenderDrawColor);
    XP_SDL_SYM(RenderClear); XP_SDL_SYM(RenderPresent);
    XP_SDL_SYM(RenderFillRect); XP_SDL_SYM(RenderDrawLine);
    XP_SDL_SYM(RenderDrawPoint); XP_SDL_SYM(RenderReadPixels);
    XP_SDL_SYM(PollEvent); XP_SDL_SYM(GetMouseState);
    XP_SDL_SYM(Delay); XP_SDL_SYM(GetTicks); XP_SDL_SYM(GetError);
    xp_sdl.ClearError = (void*)xp_dl_sym(lib, "SDL_ClearError");
    XP_SDL_SYM(GL_CreateContext); XP_SDL_SYM(GL_SwapWindow);
    XP_SDL_SYM(GL_SetAttribute);
    /* Optional image/audio symbols: absence disables only those
       calls (named error), never the whole gfx surface. */
    xp_sdl.InitSubSystem = (void*)xp_dl_sym(lib, "SDL_InitSubSystem");
    xp_sdl.CreateTexture = (void*)xp_dl_sym(lib, "SDL_CreateTexture");
    xp_sdl.DestroyTexture = (void*)xp_dl_sym(lib, "SDL_DestroyTexture");
    xp_sdl.UpdateTexture = (void*)xp_dl_sym(lib, "SDL_UpdateTexture");
    xp_sdl.RenderCopy = (void*)xp_dl_sym(lib, "SDL_RenderCopy");
    xp_sdl.OpenAudioDevice = (void*)xp_dl_sym(lib, "SDL_OpenAudioDevice");
    xp_sdl.CloseAudioDevice = (void*)xp_dl_sym(lib, "SDL_CloseAudioDevice");
    xp_sdl.QueueAudio = (void*)xp_dl_sym(lib, "SDL_QueueAudio");
    xp_sdl.GetQueuedAudioSize = (void*)xp_dl_sym(lib, "SDL_GetQueuedAudioSize");
    xp_sdl.PauseAudioDevice = (void*)xp_dl_sym(lib, "SDL_PauseAudioDevice");
    xp_sdl.ClearQueuedAudio = (void*)xp_dl_sym(lib, "SDL_ClearQueuedAudio");
    if (!ok) {
        snprintf(xp_gfx_err, sizeof xp_gfx_err,
                 "SDL2 library found but missing required symbols (need SDL 2.x)");
        return 0;
    }
    xp_sdl.loaded = 1;
    return 1;
}
static int xp_sdl_load(void) {
    xp_mutex_lock(&xp_load_mutex);
    int r = xp_sdl_load_locked();
    xp_mutex_unlock(&xp_load_mutex);
    return r;
}
int64_t xprt_gfx_available(void) { return xp_sdl_load() ? 1 : 0; }

#define XP_GL_SYM(name) \
    do { xp_gl.name = (void*)xp_dl_sym(lib, "gl" #name); \
         if (!xp_gl.name) ok = 0; } while (0)
static int xp_gl_load_locked(void) {
    if (xp_gl.loaded) return 1;
    if (xp_gl.tried) return 0;
    xp_gl.tried = 1;
    static const char* names[] = {
#ifdef _WIN32
        "opengl32.dll",
#elif defined(__APPLE__)
        "/System/Library/Frameworks/OpenGL.framework/OpenGL",
#else
        "libGL.so.1", "libGL.so",
#endif
        NULL
    };
    xp_dl_t lib = NULL;
    for (int i = 0; names[i] && !lib; i++) lib = xp_dl_open(names[i]);
    if (!lib) {
        snprintf(xp_gfx_err, sizeof xp_gfx_err,
                 "OpenGL library not found (install Mesa/libGL, or use the 2D gfx_open)");
        return 0;
    }
    int ok = 1;
    XP_GL_SYM(ClearColor); XP_GL_SYM(Clear); XP_GL_SYM(Begin);
    XP_GL_SYM(End); XP_GL_SYM(Color3f); XP_GL_SYM(Vertex3f);
    XP_GL_SYM(Flush); XP_GL_SYM(ReadPixels);
    if (!ok) {
        snprintf(xp_gfx_err, sizeof xp_gfx_err,
                 "OpenGL library found but missing required symbols");
        return 0;
    }
    xp_gl.loaded = 1;
    return 1;
}
static int xp_gl_load(void) {
    xp_mutex_lock(&xp_load_mutex);
    int r = xp_gl_load_locked();
    xp_mutex_unlock(&xp_load_mutex);
    return r;
}

int64_t xprt_gfx_open(const char* title, int64_t w, int64_t h, int64_t gl) {
    if (xp_gfx_window) return xp_gfx_fail("gfx_open: a window is already open (gfx_close first)");
    if (w < 1 || h < 1) return xp_gfx_fail("gfx_open: width and height must be at least 1");
    if (!xp_sdl_load()) return 0;
    if (gl && !xp_gl_load()) return 0;
    if (xp_sdl.Init(0x20 /* SDL_INIT_VIDEO */) != 0)
        return xp_gfx_fail("gfx_open: SDL_Init failed (no display?)");
    uint32_t flags = 0x4 /* SDL_WINDOW_SHOWN */;
    if (gl) {
        flags |= 0x2; /* SDL_WINDOW_OPENGL */
        xp_sdl.GL_SetAttribute(17 /* SDL_GL_CONTEXT_MAJOR_VERSION */, 2);
        xp_sdl.GL_SetAttribute(18 /* SDL_GL_CONTEXT_MINOR_VERSION */, 1);
    }
    xp_gfx_window = xp_sdl.CreateWin(title ? title : "XPhage",
                                        0x2fff0000, 0x2fff0000,
                                        (int)w, (int)h, flags);
    if (!xp_gfx_window) {
        int64_t r = xp_gfx_fail("gfx_open: SDL_CreateWindow failed");
        xp_sdl.Quit();
        return r;
    }
    xp_gfx_w = w; xp_gfx_h = h; xp_gfx_gl_mode = gl ? 1 : 0;
    xp_gfx_quit = 0;
    memset(xp_gfx_keys, 0, sizeof xp_gfx_keys);
    if (gl) {
        xp_gfx_glctx = xp_sdl.GL_CreateContext(xp_gfx_window);
        if (!xp_gfx_glctx) {
            int64_t r = xp_gfx_fail("gfx_open: SDL_GL_CreateContext failed");
            xprt_gfx_close();
            return r;
        }
    } else {
        xp_gfx_renderer = xp_sdl.CreateRenderer(xp_gfx_window, -1, 0);
        if (!xp_gfx_renderer) {
            int64_t r = xp_gfx_fail("gfx_open: SDL_CreateRenderer failed");
            xprt_gfx_close();
            return r;
        }
    }
    xp_gfx_err[0] = '\0';
    return 1;
}

void xprt_gfx_close(void) {
    if (!xp_sdl.loaded) return;
    for (int i = 0; i < XP_GFX_MAX_IMAGES; i++) {
        if (xp_gfx_images[i].tex) {
            if (xp_sdl.DestroyTexture) xp_sdl.DestroyTexture(xp_gfx_images[i].tex);
            xp_gfx_images[i].tex = NULL;
            xp_gfx_images[i].gen++;
        }
    }
    if (xp_gfx_audio_dev) {
        if (xp_sdl.CloseAudioDevice) xp_sdl.CloseAudioDevice(xp_gfx_audio_dev);
        xp_gfx_audio_dev = 0;
    }
    if (xp_gfx_renderer) { xp_sdl.DestroyRenderer(xp_gfx_renderer); xp_gfx_renderer = NULL; }
    if (xp_gfx_window) { xp_sdl.DestroyWindow(xp_gfx_window); xp_gfx_window = NULL; }
    xp_gfx_glctx = NULL;
    xp_gfx_w = xp_gfx_h = 0;
}

int64_t xprt_gfx_poll(void) {
    if (!xp_gfx_window) return 0;
    /* SDL_Event is a 56-byte union; type is the first uint32.
       Keyboard: keysym.scancode is the int32 at byte 16. */
    uint8_t ev[64];
    while (xp_sdl.PollEvent(ev)) {
        uint32_t type;
        memcpy(&type, ev, 4);
        if (type == 0x100 /* SDL_QUIT */) xp_gfx_quit = 1;
        else if (type == 0x300 || type == 0x301) { /* KEYDOWN/KEYUP */
            int32_t sc;
            memcpy(&sc, ev + 16, 4);
            if (sc >= 0 && sc < 512)
                xp_gfx_keys[sc] = (type == 0x300) ? 1 : 0;
            if (type == 0x300 && sc == 41 /* SDL_SCANCODE_ESCAPE */)
                xp_gfx_quit = 1;
        }
    }
    return xp_gfx_quit ? 0 : 1;
}
int64_t xprt_gfx_key_down(int64_t scancode) {
    if (scancode < 0 || scancode >= 512) return 0;
    return xp_gfx_keys[scancode] ? 1 : 0;
}
int64_t xprt_gfx_mouse_x(void) {
    if (!xp_sdl.loaded) return 0;
    int x = 0, y = 0; xp_sdl.GetMouseState(&x, &y); return x;
}
int64_t xprt_gfx_mouse_y(void) {
    if (!xp_sdl.loaded) return 0;
    int x = 0, y = 0; xp_sdl.GetMouseState(&x, &y); return y;
}
int64_t xprt_gfx_mouse_down(void) {
    if (!xp_sdl.loaded) return 0;
    return (int64_t)xp_sdl.GetMouseState(NULL, NULL);
}

static void xp_gfx_set_color(int64_t color) {
    xp_sdl.SetRenderDrawColor(xp_gfx_renderer,
        (uint8_t)(color >> 24), (uint8_t)(color >> 16),
        (uint8_t)(color >> 8), (uint8_t)color);
}
void xprt_gfx_clear(int64_t color) {
    if (!xp_gfx_renderer) return;
    xp_gfx_set_color(color);
    xp_sdl.RenderClear(xp_gfx_renderer);
}
void xprt_gfx_rect(int64_t x, int64_t y, int64_t w, int64_t h, int64_t color) {
    if (!xp_gfx_renderer) return;
    xp_gfx_set_color(color);
    XpSdlRect r = { (int32_t)x, (int32_t)y, (int32_t)w, (int32_t)h };
    xp_sdl.RenderFillRect(xp_gfx_renderer, &r);
}
void xprt_gfx_line(int64_t x1, int64_t y1, int64_t x2, int64_t y2, int64_t color) {
    if (!xp_gfx_renderer) return;
    xp_gfx_set_color(color);
    xp_sdl.RenderDrawLine(xp_gfx_renderer, (int)x1, (int)y1, (int)x2, (int)y2);
}
void xprt_gfx_point(int64_t x, int64_t y, int64_t color) {
    if (!xp_gfx_renderer) return;
    xp_gfx_set_color(color);
    xp_sdl.RenderDrawPoint(xp_gfx_renderer, (int)x, (int)y);
}
void xprt_gfx_present(void) {
    if (xp_gfx_renderer) xp_sdl.RenderPresent(xp_gfx_renderer);
}
int64_t xprt_gfx_read_pixel(int64_t x, int64_t y) {
    if (!xp_gfx_renderer) return -1;
    uint32_t px = 0;
    XpSdlRect r = { (int32_t)x, (int32_t)y, 1, 1 };
    /* SDL_PIXELFORMAT_ABGR8888 (0x16762004) lands in the register
       as 0xAABBGGRR on little-endian; repack to 0xRRGGBBAA. */
    if (xp_sdl.RenderReadPixels(xp_gfx_renderer, &r, 0x16762004u, &px, 4) != 0)
        return -1;
    return (int64_t)(((px & 0xffu) << 24) | ((px & 0xff00u) << 8) |
                     ((px >> 8) & 0xff00u) | (px >> 24));
}

/* GL triangles, immediate mode: clear begins the batch, each
   vertex emits, present ends/flushes/swaps. Reading a pixel
   after the vertices and before present is well-defined. */
void xprt_gfx_gl_clear(int64_t color) {
    if (!xp_gl.loaded || !xp_gfx_glctx) return;
    xp_gl.ClearColor((float)((color >> 24) & 0xff) / 255.0f,
                     (float)((color >> 16) & 0xff) / 255.0f,
                     (float)((color >> 8) & 0xff) / 255.0f,
                     (float)(color & 0xff) / 255.0f);
    xp_gl.Clear(0x4000 /* GL_COLOR_BUFFER_BIT */);
    xp_gl.Begin(0x0004 /* GL_TRIANGLES */);
}
void xprt_gfx_gl_vertex(double x, double y, double z, int64_t color) {
    if (!xp_gl.loaded || !xp_gfx_glctx) return;
    xp_gl.Color3f((float)((color >> 24) & 0xff) / 255.0f,
                  (float)((color >> 16) & 0xff) / 255.0f,
                  (float)((color >> 8) & 0xff) / 255.0f);
    xp_gl.Vertex3f((float)x, (float)y, (float)z);
}
void xprt_gfx_gl_present(void) {
    if (!xp_gl.loaded || !xp_gfx_glctx) return;
    xp_gl.End();
    xp_gl.Flush();
    xp_sdl.GL_SwapWindow(xp_gfx_window);
}
int64_t xprt_gfx_gl_read_pixel(int64_t x, int64_t y) {
    if (!xp_gl.loaded || !xp_gfx_glctx) return -1;
    uint8_t px[4] = {0, 0, 0, 0};
    /* GL origin is bottom-left; flip y to match 2D coordinates. */
    xp_gl.ReadPixels((int)x, (int)(xp_gfx_h - 1 - y), 1, 1,
                     0x1908 /* GL_RGBA */, 0x1401 /* GL_UNSIGNED_BYTE */, px);
    return ((int64_t)px[0] << 24) | ((int64_t)px[1] << 16) |
           ((int64_t)px[2] << 8) | (int64_t)px[3];
}
void xprt_gfx_delay(int64_t ms) {
    if (ms <= 0) return;
    if (xp_sdl_load()) xp_sdl.Delay((uint32_t)ms);
    else xprt_sleep_ms(ms);
}
int64_t xprt_gfx_ticks(void) {
    if (!xp_sdl_load()) return 0;
    return (int64_t)xp_sdl.GetTicks();
}

/* ── images (BMP) + audio (WAV) ───────────────────────────────
   Bounded, bounds-checked parsers for the two uncompressed
   formats that need no decoder library: 24/32-bit BMP images
   and PCM WAV audio. Anything else is a named failure, never a
   guess. Handles are slot+generation ints like the task tables. */

static uint16_t xp_rd16(const uint8_t* p) { return (uint16_t)(p[0] | (p[1] << 8)); }
static uint32_t xp_rd32(const uint8_t* p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint8_t* xp_read_file(const char* path, size_t* out_len) {
    FILE* f = fopen(path ? path : "", "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (n < 0 || n > 256 * 1024 * 1024) { fclose(f); return NULL; }
    uint8_t* buf = (uint8_t*)malloc((size_t)n + 1);
    if (!buf) { fclose(f); return NULL; }
    if (n > 0 && fread(buf, 1, (size_t)n, f) != (size_t)n) {
        free(buf); fclose(f); return NULL;
    }
    fclose(f);
    *out_len = (size_t)n;
    return buf;
}

int64_t xprt_gfx_image_load_bmp(const char* path) {
    if (xp_sdl.loaded && xp_sdl.ClearError) xp_sdl.ClearError();
    if (!xp_gfx_renderer)
        return xp_gfx_fail("gfx_image_load_bmp: open a window first (gfx_open)");
    if (!xp_sdl.CreateTexture || !xp_sdl.UpdateTexture)
        return xp_gfx_fail("gfx_image_load_bmp: SDL2 texture symbols unavailable");
    size_t n = 0;
    uint8_t* buf = xp_read_file(path, &n);
    if (!buf) return xp_gfx_fail("gfx_image_load_bmp: cannot read file");
    int64_t result = 0;
    uint8_t* rgba = NULL;
    do {
        if (n < 54 || buf[0] != 'B' || buf[1] != 'M') {
            result = xp_gfx_fail("gfx_image_load_bmp: not a BMP file"); break;
        }
        uint32_t data_off = xp_rd32(buf + 10);
        uint32_t dib = xp_rd32(buf + 14);
        if (dib < 40) { result = xp_gfx_fail("gfx_image_load_bmp: unsupported BMP header"); break; }
        int32_t w = (int32_t)xp_rd32(buf + 18);
        int32_t h = (int32_t)xp_rd32(buf + 22);
        uint16_t planes = xp_rd16(buf + 26);
        uint16_t bpp = xp_rd16(buf + 28);
        uint32_t compression = xp_rd32(buf + 30);
        int top_down = h < 0;
        if (h < 0) h = -h;
        if (planes != 1 || (bpp != 24 && bpp != 32) || compression != 0) {
            result = xp_gfx_fail("gfx_image_load_bmp: only uncompressed 24/32-bit BMP is supported");
            break;
        }
        if (w < 1 || h < 1 || w > 16384 || h > 16384) {
            result = xp_gfx_fail("gfx_image_load_bmp: bad image dimensions"); break;
        }
        size_t stride = (((size_t)w * bpp + 31) / 32) * 4;
        if ((size_t)data_off + stride * (size_t)h > n) {
            result = xp_gfx_fail("gfx_image_load_bmp: truncated pixel data"); break;
        }
        rgba = (uint8_t*)malloc((size_t)w * (size_t)h * 4);
        if (!rgba) { result = xp_gfx_fail("gfx_image_load_bmp: out of memory"); break; }
        for (int32_t y = 0; y < h; y++) {
            int32_t src_y = top_down ? y : (h - 1 - y);
            const uint8_t* row = buf + data_off + (size_t)src_y * stride;
            uint8_t* dst = rgba + (size_t)y * (size_t)w * 4;
            for (int32_t x = 0; x < w; x++) {
                const uint8_t* px = row + (size_t)x * (bpp / 8);
                dst[x * 4 + 0] = px[2]; /* R */
                dst[x * 4 + 1] = px[1]; /* G */
                dst[x * 4 + 2] = px[0]; /* B */
                dst[x * 4 + 3] = bpp == 32 ? px[3] : 255;
            }
        }
        int slot = -1;
        for (int i = 0; i < XP_GFX_MAX_IMAGES; i++)
            if (!xp_gfx_images[i].tex) { slot = i; break; }
        if (slot < 0) { result = xp_gfx_fail("gfx_image_load_bmp: too many images"); break; }
        /* SDL_PIXELFORMAT_ABGR8888, SDL_TEXTUREACCESS_STATIC */
        void* tex = xp_sdl.CreateTexture(xp_gfx_renderer, 0x16762004u, 0, w, h);
        if (!tex) { result = xp_gfx_fail("gfx_image_load_bmp: SDL_CreateTexture failed"); break; }
        if (xp_sdl.UpdateTexture(tex, NULL, rgba, w * 4) != 0) {
            if (xp_sdl.DestroyTexture) xp_sdl.DestroyTexture(tex);
            result = xp_gfx_fail("gfx_image_load_bmp: SDL_UpdateTexture failed");
            break;
        }
        if (xp_gfx_images[slot].gen == 0) xp_gfx_images[slot].gen = 1;
        xp_gfx_images[slot].tex = tex;
        xp_gfx_images[slot].w = w;
        xp_gfx_images[slot].h = h;
        result = ((int64_t)xp_gfx_images[slot].gen << 32) | (slot + 1);
        xp_gfx_err[0] = '\0';
    } while (0);
    free(rgba);
    free(buf);
    return result;
}
static int xp_gfx_image_slot(int64_t handle) {
    int64_t idx = (handle & 0xffffffffLL) - 1;
    if (idx < 0 || idx >= XP_GFX_MAX_IMAGES) return -1;
    if (!xp_gfx_images[idx].tex) return -1;
    if (xp_gfx_images[idx].gen != (handle >> 32)) return -1;
    return (int)idx;
}
int64_t xprt_gfx_image_width(int64_t handle) {
    int s = xp_gfx_image_slot(handle);
    return s < 0 ? 0 : xp_gfx_images[s].w;
}
int64_t xprt_gfx_image_height(int64_t handle) {
    int s = xp_gfx_image_slot(handle);
    return s < 0 ? 0 : xp_gfx_images[s].h;
}
int64_t xprt_gfx_image_draw(int64_t handle, int64_t x, int64_t y) {
    int s = xp_gfx_image_slot(handle);
    if (s < 0) return xp_gfx_fail("gfx_image_draw: unknown or freed image handle");
    if (!xp_gfx_renderer || !xp_sdl.RenderCopy)
        return xp_gfx_fail("gfx_image_draw: no renderer");
    XpSdlRect dst = { (int32_t)x, (int32_t)y,
                      xp_gfx_images[s].w, xp_gfx_images[s].h };
    if (xp_sdl.RenderCopy(xp_gfx_renderer, xp_gfx_images[s].tex, NULL, &dst) != 0)
        return xp_gfx_fail("gfx_image_draw: SDL_RenderCopy failed");
    return 1;
}
void xprt_gfx_image_free(int64_t handle) {
    int s = xp_gfx_image_slot(handle);
    if (s < 0) return;
    if (xp_sdl.DestroyTexture) xp_sdl.DestroyTexture(xp_gfx_images[s].tex);
    xp_gfx_images[s].tex = NULL;
    xp_gfx_images[s].gen++;
}

int64_t xprt_gfx_audio_load_wav(const char* path) {
    if (xp_sdl.loaded && xp_sdl.ClearError) xp_sdl.ClearError();
    if (!xp_sdl_load()) return 0;
    size_t n = 0;
    uint8_t* buf = xp_read_file(path, &n);
    if (!buf) return xp_gfx_fail("gfx_audio_load_wav: cannot read file");
    int64_t result = 0;
    do {
        if (n < 44 || memcmp(buf, "RIFF", 4) != 0 || memcmp(buf + 8, "WAVE", 4) != 0) {
            result = xp_gfx_fail("gfx_audio_load_wav: not a WAV file"); break;
        }
        int fmt = -1, channels = 0, freq = 0, bits = 0;
        const uint8_t* data = NULL;
        uint32_t data_bytes = 0;
        size_t pos = 12;
        while (pos + 8 <= n) {
            uint32_t chunk = xp_rd32(buf + pos + 4);
            if (pos + 8 + chunk > n) break;
            if (memcmp(buf + pos, "fmt ", 4) == 0 && chunk >= 16) {
                fmt = xp_rd16(buf + pos + 8);
                channels = xp_rd16(buf + pos + 10);
                freq = (int)xp_rd32(buf + pos + 12);
                bits = xp_rd16(buf + pos + 22);
            } else if (memcmp(buf + pos, "data", 4) == 0) {
                data = buf + pos + 8;
                data_bytes = chunk;
            }
            pos += 8 + chunk + (chunk & 1);
        }
        if (fmt != 1 || (bits != 8 && bits != 16) ||
            channels < 1 || channels > 2 || freq < 4000 || freq > 192000 ||
            !data || data_bytes == 0) {
            result = xp_gfx_fail("gfx_audio_load_wav: only PCM 8/16-bit mono/stereo WAV is supported");
            break;
        }
        int slot = -1;
        for (int i = 0; i < XP_GFX_MAX_AUDIO; i++)
            if (!xp_gfx_audio[i].pcm) { slot = i; break; }
        if (slot < 0) { result = xp_gfx_fail("gfx_audio_load_wav: too many sounds"); break; }
        uint8_t* pcm = (uint8_t*)malloc(data_bytes);
        if (!pcm) { result = xp_gfx_fail("gfx_audio_load_wav: out of memory"); break; }
        memcpy(pcm, data, data_bytes);
        if (xp_gfx_audio[slot].gen == 0) xp_gfx_audio[slot].gen = 1;
        xp_gfx_audio[slot].pcm = pcm;
        xp_gfx_audio[slot].bytes = data_bytes;
        xp_gfx_audio[slot].freq = freq;
        xp_gfx_audio[slot].channels = channels;
        xp_gfx_audio[slot].bits = bits;
        result = ((int64_t)xp_gfx_audio[slot].gen << 32) | (slot + 1);
        xp_gfx_err[0] = '\0';
    } while (0);
    free(buf);
    return result;
}
static int xp_gfx_audio_slot(int64_t handle) {
    int64_t idx = (handle & 0xffffffffLL) - 1;
    if (idx < 0 || idx >= XP_GFX_MAX_AUDIO) return -1;
    if (!xp_gfx_audio[idx].pcm) return -1;
    if (xp_gfx_audio[idx].gen != (handle >> 32)) return -1;
    return (int)idx;
}
int64_t xprt_gfx_audio_play(int64_t handle) {
    if (xp_sdl.loaded && xp_sdl.ClearError) xp_sdl.ClearError();
    int s = xp_gfx_audio_slot(handle);
    if (s < 0) return xp_gfx_fail("gfx_audio_play: unknown or freed audio handle");
    if (!xp_sdl.OpenAudioDevice || !xp_sdl.QueueAudio)
        return xp_gfx_fail("gfx_audio_play: SDL2 audio symbols unavailable");
    if (xp_gfx_audio_dev &&
        (xp_gfx_audio_freq != xp_gfx_audio[s].freq ||
         xp_gfx_audio_ch != xp_gfx_audio[s].channels ||
         xp_gfx_audio_bits != xp_gfx_audio[s].bits)) {
        if (xp_sdl.CloseAudioDevice) xp_sdl.CloseAudioDevice(xp_gfx_audio_dev);
        xp_gfx_audio_dev = 0;
    }
    if (!xp_gfx_audio_dev) {
        if (xp_sdl.InitSubSystem) xp_sdl.InitSubSystem(0x10 /* SDL_INIT_AUDIO */);
        else xp_sdl.Init(0x10);
        /* SDL_AudioSpec: freq, format, channels, silence, samples,
           padding, size, callback, userdata (32 bytes). */
        uint8_t spec[32];
        memset(spec, 0, sizeof spec);
        int32_t freq = xp_gfx_audio[s].freq;
        uint16_t format = xp_gfx_audio[s].bits == 16 ? 0x8010 /* AUDIO_S16LSB */
                                                     : 0x0008 /* AUDIO_U8 */;
        uint16_t samples = 4096;
        memcpy(spec, &freq, 4);
        memcpy(spec + 4, &format, 2);
        spec[6] = (uint8_t)xp_gfx_audio[s].channels;
        memcpy(spec + 8, &samples, 2);
        uint8_t obtained[32];
        memset(obtained, 0, sizeof obtained);
        xp_gfx_audio_dev = xp_sdl.OpenAudioDevice(NULL, 0, spec, obtained, 0);
        if (!xp_gfx_audio_dev)
            return xp_gfx_fail("gfx_audio_play: SDL_OpenAudioDevice failed (no audio device?)");
        xp_gfx_audio_freq = xp_gfx_audio[s].freq;
        xp_gfx_audio_ch = xp_gfx_audio[s].channels;
        xp_gfx_audio_bits = xp_gfx_audio[s].bits;
    }
    if (xp_sdl.QueueAudio(xp_gfx_audio_dev, xp_gfx_audio[s].pcm,
                          xp_gfx_audio[s].bytes) != 0)
        return xp_gfx_fail("gfx_audio_play: SDL_QueueAudio failed");
    if (xp_sdl.PauseAudioDevice) xp_sdl.PauseAudioDevice(xp_gfx_audio_dev, 0);
    xp_gfx_err[0] = '\0';
    return 1;
}
int64_t xprt_gfx_audio_playing(void) {
    if (!xp_gfx_audio_dev || !xp_sdl.GetQueuedAudioSize) return 0;
    return xp_sdl.GetQueuedAudioSize(xp_gfx_audio_dev) > 0 ? 1 : 0;
}
void xprt_gfx_audio_stop(void) {
    if (xp_gfx_audio_dev && xp_sdl.ClearQueuedAudio)
        xp_sdl.ClearQueuedAudio(xp_gfx_audio_dev);
}
void xprt_gfx_audio_free(int64_t handle) {
    int s = xp_gfx_audio_slot(handle);
    if (s < 0) return;
    free(xp_gfx_audio[s].pcm);
    xp_gfx_audio[s].pcm = NULL;
    xp_gfx_audio[s].gen++;
}

// ─────────────────────────────────────────────────────────────
// Vulkan primitives (gfx module): runtime-loaded loader
// (libvulkan.so.1 / vulkan-1.dll / libvulkan.dylib via MoltenVK),
// instance + device enumeration, compute buffers (embedded
// multiply shader or a caller-supplied SPIR-V compute shader),
// and offscreen graphics rendering: a render target with a
// clear color and colored triangles (embedded vertex/fragment
// shaders, or a caller-supplied SPIR-V fragment shader), read
// back to host pixels. No window surface/swapchain yet --
// presentation needs a platform surface, which is stated, not
// stubbed; offscreen rendering is the verifiable core.
// ─────────────────────────────────────────────────────────────
typedef void* XpVkHandle;
static struct {
    int tried, loaded;
    int32_t (*CreateInstance)(const void*, const void*, XpVkHandle*);
    void (*DestroyInstance)(XpVkHandle, const void*);
    int32_t (*EnumeratePhysicalDevices)(XpVkHandle, uint32_t*, XpVkHandle*);
    void (*GetPhysicalDeviceProperties)(XpVkHandle, void*);
    void (*GetPhysicalDeviceQueueFamilyProperties)(XpVkHandle, uint32_t*, void*);
    void (*GetPhysicalDeviceMemoryProperties)(XpVkHandle, void*);
    int32_t (*CreateDevice)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyDevice)(XpVkHandle, const void*);
    void (*GetDeviceQueue)(XpVkHandle, uint32_t, uint32_t, XpVkHandle*);
    int32_t (*CreateBuffer)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyBuffer)(XpVkHandle, XpVkHandle, const void*);
    void (*GetBufferMemoryRequirements)(XpVkHandle, XpVkHandle, void*);
    int32_t (*AllocateMemory)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*FreeMemory)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*BindBufferMemory)(XpVkHandle, XpVkHandle, XpVkHandle, uint64_t);
    int32_t (*MapMemory)(XpVkHandle, XpVkHandle, uint64_t, uint64_t, uint32_t, void**);
    void (*UnmapMemory)(XpVkHandle, XpVkHandle);
    int32_t (*CreateShaderModule)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyShaderModule)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*CreateDescriptorSetLayout)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyDescriptorSetLayout)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*CreateDescriptorPool)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyDescriptorPool)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*AllocateDescriptorSets)(XpVkHandle, const void*, XpVkHandle*);
    void (*UpdateDescriptorSets)(XpVkHandle, uint32_t, const void*, uint32_t, const void*);
    int32_t (*CreatePipelineLayout)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyPipelineLayout)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*CreateComputePipelines)(XpVkHandle, XpVkHandle, uint32_t, const void*, const void*, XpVkHandle*);
    void (*DestroyPipeline)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*CreateCommandPool)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyCommandPool)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*AllocateCommandBuffers)(XpVkHandle, const void*, XpVkHandle*);
    int32_t (*BeginCommandBuffer)(XpVkHandle, const void*);
    int32_t (*EndCommandBuffer)(XpVkHandle);
    void (*CmdBindPipeline)(XpVkHandle, uint32_t, XpVkHandle);
    void (*CmdBindDescriptorSets)(XpVkHandle, uint32_t, XpVkHandle, uint32_t, uint32_t, const XpVkHandle*, uint32_t, const uint32_t*);
    void (*CmdPushConstants)(XpVkHandle, XpVkHandle, uint32_t, uint32_t, uint32_t, const void*);
    void (*CmdDispatch)(XpVkHandle, uint32_t, uint32_t, uint32_t);
    int32_t (*QueueSubmit)(XpVkHandle, uint32_t, const void*, XpVkHandle);
    int32_t (*QueueWaitIdle)(XpVkHandle);
    int32_t (*CreateImage)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyImage)(XpVkHandle, XpVkHandle, const void*);
    void (*GetImageMemoryRequirements)(XpVkHandle, XpVkHandle, void*);
    int32_t (*BindImageMemory)(XpVkHandle, XpVkHandle, XpVkHandle, uint64_t);
    int32_t (*CreateImageView)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyImageView)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*CreateRenderPass)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyRenderPass)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*CreateFramebuffer)(XpVkHandle, const void*, const void*, XpVkHandle*);
    void (*DestroyFramebuffer)(XpVkHandle, XpVkHandle, const void*);
    int32_t (*CreateGraphicsPipelines)(XpVkHandle, XpVkHandle, uint32_t, const void*, const void*, XpVkHandle*);
    void (*CmdBeginRenderPass)(XpVkHandle, const void*, uint32_t);
    void (*CmdEndRenderPass)(XpVkHandle);
    void (*CmdDraw)(XpVkHandle, uint32_t, uint32_t, uint32_t, uint32_t);
    void (*CmdSetViewport)(XpVkHandle, uint32_t, uint32_t, const void*);
    void (*CmdSetScissor)(XpVkHandle, uint32_t, uint32_t, const void*);
    void (*CmdBindVertexBuffers)(XpVkHandle, uint32_t, uint32_t, const XpVkHandle*, const uint64_t*);
    void (*CmdCopyImageToBuffer)(XpVkHandle, XpVkHandle, uint32_t, XpVkHandle, uint32_t, const void*);
    int32_t (*EnumerateInstanceVersion)(uint32_t*); /* optional */
} xp_vk;

static XP_TLS char xp_vk_err[256] = "";
static XpVkHandle xp_vk_instance = NULL;
static XpVkHandle xp_vk_phys[16];
static int xp_vk_nphys = 0;
static XpVkHandle xp_vk_device = NULL;
static XpVkHandle xp_vk_queue = NULL;
static uint32_t xp_vk_queue_family = 0;
static int xp_vk_phys_index = -1;
static int xp_vk_has_graphics = 0;
static void xp_vk_free_all_buffers(void);
static void xp_vk_free_all_targets(void);
static char xp_vk_name_buf[256] = "";
static char xp_vk_version_buf[32] = "";

static int64_t xp_vk_fail(const char* what, int32_t result) {
    snprintf(xp_vk_err, sizeof xp_vk_err, "%s (VkResult %d)", what, (int)result);
    return 0;
}
const char* xprt_vk_last_error(void) { return xp_vk_err; }

#define XP_VK_SYM(name) \
    do { xp_vk.name = (void*)xp_dl_sym(lib, "vk" #name); \
         if (!xp_vk.name) ok = 0; } while (0)
static int xp_vk_load_locked(void) {
    if (xp_vk.loaded) return 1;
    if (xp_vk.tried) return 0;
    xp_vk.tried = 1;
    static const char* names[] = {
#ifdef _WIN32
        "vulkan-1.dll",
#elif defined(__APPLE__)
        "libvulkan.1.dylib", "libvulkan.dylib",
        "/opt/homebrew/lib/libvulkan.1.dylib",
        "/usr/local/lib/libvulkan.1.dylib",
#else
        "libvulkan.so.1", "libvulkan.so",
#endif
        NULL
    };
    xp_dl_t lib = NULL;
    for (int i = 0; names[i] && !lib; i++) lib = xp_dl_open(names[i]);
    if (!lib) {
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "Vulkan loader not found (install libvulkan1 / Vulkan runtime / MoltenVK)");
        return 0;
    }
    int ok = 1;
    XP_VK_SYM(CreateInstance); XP_VK_SYM(DestroyInstance);
    XP_VK_SYM(EnumeratePhysicalDevices);
    XP_VK_SYM(GetPhysicalDeviceProperties);
    XP_VK_SYM(GetPhysicalDeviceQueueFamilyProperties);
    XP_VK_SYM(GetPhysicalDeviceMemoryProperties);
    XP_VK_SYM(CreateDevice); XP_VK_SYM(DestroyDevice);
    XP_VK_SYM(GetDeviceQueue); XP_VK_SYM(CreateBuffer);
    XP_VK_SYM(DestroyBuffer); XP_VK_SYM(GetBufferMemoryRequirements);
    XP_VK_SYM(AllocateMemory); XP_VK_SYM(FreeMemory);
    XP_VK_SYM(BindBufferMemory); XP_VK_SYM(MapMemory);
    XP_VK_SYM(UnmapMemory); XP_VK_SYM(CreateShaderModule);
    XP_VK_SYM(DestroyShaderModule);
    XP_VK_SYM(CreateDescriptorSetLayout);
    XP_VK_SYM(DestroyDescriptorSetLayout);
    XP_VK_SYM(CreateDescriptorPool); XP_VK_SYM(DestroyDescriptorPool);
    XP_VK_SYM(AllocateDescriptorSets); XP_VK_SYM(UpdateDescriptorSets);
    XP_VK_SYM(CreatePipelineLayout); XP_VK_SYM(DestroyPipelineLayout);
    XP_VK_SYM(CreateComputePipelines); XP_VK_SYM(DestroyPipeline);
    XP_VK_SYM(CreateCommandPool); XP_VK_SYM(DestroyCommandPool);
    XP_VK_SYM(AllocateCommandBuffers); XP_VK_SYM(BeginCommandBuffer);
    XP_VK_SYM(EndCommandBuffer); XP_VK_SYM(CmdBindPipeline);
    XP_VK_SYM(CmdBindDescriptorSets); XP_VK_SYM(CmdPushConstants);
    XP_VK_SYM(CmdDispatch); XP_VK_SYM(QueueSubmit);
    XP_VK_SYM(QueueWaitIdle);
    XP_VK_SYM(CreateImage); XP_VK_SYM(DestroyImage);
    XP_VK_SYM(GetImageMemoryRequirements); XP_VK_SYM(BindImageMemory);
    XP_VK_SYM(CreateImageView); XP_VK_SYM(DestroyImageView);
    XP_VK_SYM(CreateRenderPass); XP_VK_SYM(DestroyRenderPass);
    XP_VK_SYM(CreateFramebuffer); XP_VK_SYM(DestroyFramebuffer);
    XP_VK_SYM(CreateGraphicsPipelines);
    XP_VK_SYM(CmdBeginRenderPass); XP_VK_SYM(CmdEndRenderPass);
    XP_VK_SYM(CmdDraw); XP_VK_SYM(CmdSetViewport);
    XP_VK_SYM(CmdSetScissor); XP_VK_SYM(CmdBindVertexBuffers);
    XP_VK_SYM(CmdCopyImageToBuffer);
    xp_vk.EnumerateInstanceVersion =
        (void*)xp_dl_sym(lib, "vkEnumerateInstanceVersion");
    if (!ok) {
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "Vulkan loader found but missing required symbols");
        return 0;
    }
    xp_vk.loaded = 1;
    return 1;
}
static int xp_vk_load(void) {
    xp_mutex_lock(&xp_load_mutex);
    int r = xp_vk_load_locked();
    xp_mutex_unlock(&xp_load_mutex);
    return r;
}
int64_t xprt_vk_available(void) { return xp_vk_load() ? 1 : 0; }

int64_t xprt_vk_init(void) {
    if (xp_vk_instance) return 1;
    if (!xp_vk_load()) return 0;
    struct { uint32_t sType; const void* pNext; const char* app;
             uint32_t appVer; const char* engine; uint32_t engineVer;
             uint32_t apiVer; } app = { 0, NULL, "XPhage", 1, "XPhage", 1,
                                        (1u << 22) /* Vulkan 1.0 */ };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             const void* appInfo; uint32_t layerCount;
             const char* const* layers; uint32_t extCount;
             const char* const* exts; } ci =
        { 1, NULL, 0, &app, 0, NULL, 0, NULL };
    int32_t r = xp_vk.CreateInstance(&ci, NULL, &xp_vk_instance);
    if (r != 0) {
        xp_vk_instance = NULL;
        if (r == -9)
            snprintf(xp_vk_err, sizeof xp_vk_err,
                     "Vulkan instance creation failed: no compatible driver/ICD installed (VkResult -9)");
        else
            xp_vk_fail("Vulkan instance creation failed", r);
        return 0;
    }
    uint32_t n = 16;
    r = xp_vk.EnumeratePhysicalDevices(xp_vk_instance, &n, xp_vk_phys);
    if (r != 0 && r != 5 /* VK_INCOMPLETE */) {
        xp_vk_fail("Vulkan device enumeration failed", r);
        xprt_vk_shutdown();
        return 0;
    }
    xp_vk_nphys = (int)n;
    xp_vk_err[0] = '\0';
    return 1;
}

void xprt_vk_shutdown(void) {
    xp_vk_free_all_buffers();
    xp_vk_free_all_targets();
    if (xp_vk_device) { xp_vk.DestroyDevice(xp_vk_device, NULL); xp_vk_device = NULL; }
    if (xp_vk_instance) { xp_vk.DestroyInstance(xp_vk_instance, NULL); xp_vk_instance = NULL; }
    xp_vk_nphys = 0;
    xp_vk_phys_index = -1;
    xp_vk_queue = NULL;
    xp_vk_has_graphics = 0;
}
int64_t xprt_vk_device_count(void) {
    if (!xp_vk_instance && !xprt_vk_init()) return 0;
    return xp_vk_nphys;
}
const char* xprt_vk_device_name(int64_t index) {
    if (index < 0 || index >= xp_vk_nphys) return "";
    uint8_t props[1024];
    memset(props, 0, sizeof props);
    xp_vk.GetPhysicalDeviceProperties(xp_vk_phys[index], props);
    /* deviceName is char[256] at offset 20 */
    memcpy(xp_vk_name_buf, props + 20, 255);
    xp_vk_name_buf[255] = '\0';
    return xp_vk_name_buf;
}
int64_t xprt_vk_device_type(int64_t index) {
    if (index < 0 || index >= xp_vk_nphys) return -1;
    uint8_t props[1024];
    memset(props, 0, sizeof props);
    xp_vk.GetPhysicalDeviceProperties(xp_vk_phys[index], props);
    uint32_t t;
    memcpy(&t, props + 16, 4);
    return (int64_t)t;
}
const char* xprt_vk_api_version(void) {
    if (!xp_vk_load() || !xp_vk.EnumerateInstanceVersion) return "";
    uint32_t v = 0;
    if (xp_vk.EnumerateInstanceVersion(&v) != 0) return "";
    snprintf(xp_vk_version_buf, sizeof xp_vk_version_buf, "%u.%u.%u",
             v >> 22, (v >> 12) & 0x3ff, v & 0xfff);
    return xp_vk_version_buf;
}

/* Logical device, created lazily by the first compute buffer
   or render target. Prefers a queue family with both graphics
   and compute (rendering + compute on one queue); falls back
   to compute-only, in which case rendering fails loudly. */
static int xp_vk_ensure_device(void) {
    if (xp_vk_device) return 1;
    if (!xp_vk_instance && !xprt_vk_init()) return 0;
    for (int pass = 0; pass < 2; pass++) {
        for (int i = 0; i < xp_vk_nphys; i++) {
            uint32_t nq = 0;
            xp_vk.GetPhysicalDeviceQueueFamilyProperties(xp_vk_phys[i], &nq, NULL);
            if (nq == 0 || nq > 64) continue;
            uint8_t qprops[64 * 24];
            xp_vk.GetPhysicalDeviceQueueFamilyProperties(xp_vk_phys[i], &nq, qprops);
            for (uint32_t q = 0; q < nq; q++) {
                uint32_t flags;
                memcpy(&flags, qprops + q * 24, 4);
                int compute = (flags & 0x2) != 0;   /* COMPUTE */
                int graphics = (flags & 0x1) != 0;  /* GRAPHICS */
                if (!compute) continue;
                if (pass == 0 && !graphics) continue;
                float prio = 1.0f;
                struct { uint32_t sType; const void* pNext; uint32_t flags;
                         uint32_t family; uint32_t count;
                         const float* priorities; } qci =
                    { 2, NULL, 0, q, 1, &prio };
                struct { uint32_t sType; const void* pNext; uint32_t flags;
                         uint32_t queueCount; const void* queues;
                         uint32_t layerCount; const char* const* layers;
                         uint32_t extCount; const char* const* exts;
                         const void* features; } dci =
                    { 3, NULL, 0, 1, &qci, 0, NULL, 0, NULL, NULL };
                int32_t r = xp_vk.CreateDevice(xp_vk_phys[i], &dci, NULL,
                                               &xp_vk_device);
                if (r != 0) return (int)xp_vk_fail("Vulkan device creation failed", r);
                xp_vk_phys_index = i;
                xp_vk_queue_family = q;
                xp_vk_has_graphics = graphics;
                xp_vk.GetDeviceQueue(xp_vk_device, q, 0, &xp_vk_queue);
                return 1;
            }
        }
    }
    snprintf(xp_vk_err, sizeof xp_vk_err,
             "no Vulkan device with a compute queue (devices found: %d)",
             xp_vk_nphys);
    return 0;
}

/* Compute buffers: host-visible storage buffers of int32, with
   a host mirror so set/get are plain memory accesses and the
   dispatch uploads, runs, and downloads. */
#define XP_VK_MAX_BUFFERS 64
static struct {
    int64_t count;
    int32_t* host;
    XpVkHandle buffer, memory;
} xp_vk_buffers[XP_VK_MAX_BUFFERS];

int64_t xprt_vk_buffer_new(int64_t count) {
    if (count < 1) {
        snprintf(xp_vk_err, sizeof xp_vk_err, "vk buffer: count must be at least 1");
        return 0;
    }
    if (!xp_vk_ensure_device()) return 0;
    int slot = -1;
    for (int i = 0; i < XP_VK_MAX_BUFFERS; i++)
        if (!xp_vk_buffers[i].host) { slot = i; break; }
    if (slot < 0) {
        snprintf(xp_vk_err, sizeof xp_vk_err, "vk buffer: too many live buffers");
        return 0;
    }
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint64_t size; uint32_t usage; uint32_t sharing;
             uint32_t qfCount; const uint32_t* qf; } bci =
        { 12, NULL, 0, (uint64_t)count * 4, 0x20 /* STORAGE_BUFFER */,
          0, 0, NULL };
    XpVkHandle buffer = NULL, memory = NULL;
    int32_t r = xp_vk.CreateBuffer(xp_vk_device, &bci, NULL, &buffer);
    if (r != 0) return xp_vk_fail("Vulkan buffer creation failed", r);
    struct { uint64_t size; uint64_t alignment; uint32_t typeBits; } req;
    xp_vk.GetBufferMemoryRequirements(xp_vk_device, buffer, &req);
    uint8_t memprops[1024];
    memset(memprops, 0, sizeof memprops);
    xp_vk.GetPhysicalDeviceMemoryProperties(xp_vk_phys[xp_vk_phys_index],
                                            memprops);
    uint32_t type_count;
    memcpy(&type_count, memprops, 4);
    int type_index = -1;
    for (uint32_t i = 0; i < type_count && i < 32; i++) {
        uint32_t pflags;
        memcpy(&pflags, memprops + 4 + i * 8, 4);
        if ((req.typeBits & (1u << i)) &&
            (pflags & 0x2 /* HOST_VISIBLE */) &&
            (pflags & 0x4 /* HOST_COHERENT */)) { type_index = (int)i; break; }
    }
    if (type_index < 0) {
        xp_vk.DestroyBuffer(xp_vk_device, buffer, NULL);
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "no host-visible coherent Vulkan memory type");
        return 0;
    }
    struct { uint32_t sType; const void* pNext; uint64_t size;
             uint32_t typeIndex; } mai = { 5, NULL, req.size,
                                           (uint32_t)type_index };
    r = xp_vk.AllocateMemory(xp_vk_device, &mai, NULL, &memory);
    if (r != 0) {
        xp_vk.DestroyBuffer(xp_vk_device, buffer, NULL);
        return xp_vk_fail("Vulkan memory allocation failed", r);
    }
    r = xp_vk.BindBufferMemory(xp_vk_device, buffer, memory, 0);
    if (r != 0) {
        xp_vk.FreeMemory(xp_vk_device, memory, NULL);
        xp_vk.DestroyBuffer(xp_vk_device, buffer, NULL);
        return xp_vk_fail("Vulkan buffer bind failed", r);
    }
    xp_vk_buffers[slot].count = count;
    xp_vk_buffers[slot].host = (int32_t*)calloc((size_t)count, 4);
    xp_vk_buffers[slot].buffer = buffer;
    xp_vk_buffers[slot].memory = memory;
    return slot + 1;
}
void xprt_vk_buffer_set(int64_t handle, int64_t index, int64_t value) {
    if (handle < 1 || handle > XP_VK_MAX_BUFFERS) return;
    if (!xp_vk_buffers[handle - 1].host) return;
    if (index < 0 || index >= xp_vk_buffers[handle - 1].count) return;
    xp_vk_buffers[handle - 1].host[index] = (int32_t)value;
}
int64_t xprt_vk_buffer_get(int64_t handle, int64_t index) {
    if (handle < 1 || handle > XP_VK_MAX_BUFFERS) return 0;
    if (!xp_vk_buffers[handle - 1].host) return 0;
    if (index < 0 || index >= xp_vk_buffers[handle - 1].count) return 0;
    return xp_vk_buffers[handle - 1].host[index];
}
void xprt_vk_buffer_free(int64_t handle) {
    if (handle < 1 || handle > XP_VK_MAX_BUFFERS) return;
    if (!xp_vk_buffers[handle - 1].host) return;
    if (xp_vk_device) {
        xp_vk.DestroyBuffer(xp_vk_device, xp_vk_buffers[handle - 1].buffer, NULL);
        xp_vk.FreeMemory(xp_vk_device, xp_vk_buffers[handle - 1].memory, NULL);
    }
    free(xp_vk_buffers[handle - 1].host);
    memset(&xp_vk_buffers[handle - 1], 0, sizeof xp_vk_buffers[0]);
}
static void xp_vk_free_all_buffers(void) {
    for (int i = 1; i <= XP_VK_MAX_BUFFERS; i++) xprt_vk_buffer_free(i);
}

/* First memory type in typeBits with all required flags, or
   -1. required=0 accepts any type in the mask. */
static int xp_vk_memory_type(uint32_t type_bits, uint32_t required) {
    uint8_t memprops[1024];
    memset(memprops, 0, sizeof memprops);
    xp_vk.GetPhysicalDeviceMemoryProperties(xp_vk_phys[xp_vk_phys_index],
                                            memprops);
    uint32_t type_count;
    memcpy(&type_count, memprops, 4);
    for (uint32_t i = 0; i < type_count && i < 32; i++) {
        uint32_t pflags;
        memcpy(&pflags, memprops + 4 + i * 8, 4);
        if ((type_bits & (1u << i)) && (pflags & required) == required)
            return (int)i;
    }
    return -1;
}

/* Load a SPIR-V module from a file: size must be a nonzero
   multiple of 4 and the magic must match; anything else is a
   loud error naming the file, never a silent no-op. Caller
   frees *out_words. */
static int xp_vk_load_spirv(const char* path, uint32_t** out_words,
                            size_t* out_bytes) {
    *out_words = NULL; *out_bytes = 0;
    if (!path || !*path) {
        snprintf(xp_vk_err, sizeof xp_vk_err, "vk shader: empty path");
        return 0;
    }
    FILE* f = fopen(path, "rb");
    if (!f) {
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "vk shader: cannot open SPIR-V file '%s'", path);
        return 0;
    }
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (size <= 0 || size % 4 != 0 || size > 64 * 1024 * 1024) {
        fclose(f);
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "vk shader: '%s' is not a SPIR-V module (size %ld)",
                 path, size);
        return 0;
    }
    uint32_t* words = (uint32_t*)malloc((size_t)size);
    if (!words || fread(words, 1, (size_t)size, f) != (size_t)size) {
        free(words); fclose(f);
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "vk shader: cannot read SPIR-V file '%s'", path);
        return 0;
    }
    fclose(f);
    if (words[0] != 0x07230203u) {
        free(words);
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "vk shader: '%s' has no SPIR-V magic (compile GLSL/HLSL "
                 "to .spv first, e.g. glslangValidator -V)", path);
        return 0;
    }
    *out_words = words; *out_bytes = (size_t)size;
    return 1;
}

/* Embedded SPIR-V (hand-assembled, no shader compiler needed):
     layout(local_size_x=64) in;
     layout(std430,binding=0) buffer Buf { int data[]; };
     layout(push_constant) uniform PC { int factor; int count; };
     void main(){ uint i=gl_GlobalInvocationID.x;
                  if(int(i)<count) data[i]*=factor; } */
static const uint32_t xp_vk_mul_spirv[] = {
0x7230203, 0x10000, 0x0, 0x28, 0x0, 0x20011, 0x1, 0x3000e, 0x0, 0x1, 0x8000f, 0x5, 0x16, 0x6e69616d, 0x0, 0x10, 0xa, 0xd, 0x60010, 0x16, 0x11, 0x40, 0x1, 0x1, 0x40047, 0x10, 0xb, 0x1c, 0x40047, 0x7, 0x6, 0x4, 0x30047, 0x8, 0x2, 0x50048, 0x8, 0x0, 0x23, 0x0, 0x40047, 0xa, 0x22, 0x0, 0x40047, 0xa, 0x21, 0x0, 0x30047, 0xb, 0x2, 0x50048, 0xb, 0x0, 0x23, 0x0, 0x50048, 0xb, 0x1, 0x23, 0x4, 0x20013, 0x1, 0x20014, 0x2, 0x40015, 0x3, 0x20, 0x1, 0x40015, 0x4, 0x20, 0x0, 0x30021, 0x5, 0x1, 0x3001d, 0x7, 0x3, 0x3001e, 0x8, 0x7, 0x40020, 0x9, 0xc, 0x8, 0x4003b, 0x9, 0xa, 0xc, 0x4001e, 0xb, 0x3, 0x3, 0x40020, 0xc, 0x9, 0xb, 0x4003b, 0xc, 0xd, 0x9, 0x40017, 0xe, 0x4, 0x3, 0x40020, 0xf, 0x1, 0xe, 0x4003b, 0xf, 0x10, 0x1, 0x4002b, 0x3, 0x11, 0x0, 0x4002b, 0x3, 0x12, 0x1, 0x40020, 0x14, 0xc, 0x3, 0x40020, 0x15, 0x9, 0x3, 0x50036, 0x1, 0x16, 0x0, 0x5, 0x200f8, 0x17, 0x4003d, 0xe, 0x18, 0x10, 0x50051, 0x4, 0x19, 0x18, 0x0, 0x4007c, 0x3, 0x1a, 0x19, 0x50041, 0x15, 0x1b, 0xd, 0x12, 0x4003d, 0x3, 0x1c, 0x1b, 0x500b1, 0x2, 0x1d, 0x1a, 0x1c, 0x300f7, 0x1f, 0x0, 0x400fa, 0x1d, 0x1e, 0x1f, 0x200f8, 0x1e, 0x60041, 0x14, 0x20, 0xa, 0x11, 0x19, 0x4003d, 0x3, 0x21, 0x20, 0x50041, 0x15, 0x22, 0xd, 0x11, 0x4003d, 0x3, 0x23, 0x22, 0x50084, 0x3, 0x24, 0x21, 0x23, 0x3003e, 0x20, 0x24, 0x200f9, 0x1f, 0x200f8, 0x1f, 0x100fd, 0x10038};

/* Shared compute dispatch: binding 0 is the int32 storage
   buffer, push constants are {int32 push; int32 count}. The
   embedded multiply shader and caller-supplied SPIR-V both use
   exactly this contract. */
static int64_t xp_vk_dispatch(int64_t handle, const uint32_t* spirv,
                              size_t spirv_bytes, uint32_t groups_x,
                              int64_t push_value) {
    if (handle < 1 || handle > XP_VK_MAX_BUFFERS ||
        !xp_vk_buffers[handle - 1].host) {
        snprintf(xp_vk_err, sizeof xp_vk_err, "vk compute: unknown buffer handle");
        return 0;
    }
    if (!xp_vk_ensure_device()) return 0;
    int64_t count = xp_vk_buffers[handle - 1].count;
    /* upload */
    void* mapped = NULL;
    int32_t r = xp_vk.MapMemory(xp_vk_device,
                                xp_vk_buffers[handle - 1].memory,
                                0, (uint64_t)count * 4, 0, &mapped);
    if (r != 0) return xp_vk_fail("Vulkan memory map failed", r);
    memcpy(mapped, xp_vk_buffers[handle - 1].host, (size_t)count * 4);
    xp_vk.UnmapMemory(xp_vk_device, xp_vk_buffers[handle - 1].memory);

    XpVkHandle shader = NULL, set_layout = NULL, pool = NULL, set = NULL;
    XpVkHandle layout = NULL, pipeline = NULL, cmd_pool = NULL, cmd = NULL;
    int64_t ok = 0;
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             size_t codeSize; const uint32_t* code; } smci =
        { 16, NULL, 0, spirv_bytes, spirv };
    r = xp_vk.CreateShaderModule(xp_vk_device, &smci, NULL, &shader);
    if (r != 0) { xp_vk_fail("Vulkan shader module creation failed", r); goto done; }
    struct { uint32_t binding; uint32_t type; uint32_t count;
             uint32_t stages; const void* samplers; } binding =
        { 0, 7 /* STORAGE_BUFFER */, 1, 0x20 /* COMPUTE */, NULL };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t bindingCount; const void* bindings; } slci =
        { 32, NULL, 0, 1, &binding };
    r = xp_vk.CreateDescriptorSetLayout(xp_vk_device, &slci, NULL, &set_layout);
    if (r != 0) { xp_vk_fail("Vulkan descriptor layout failed", r); goto done; }
    struct { uint32_t type; uint32_t count; } pool_size = { 7, 1 };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t maxSets; uint32_t poolSizeCount;
             const void* poolSizes; } dpci = { 33, NULL, 0, 1, 1, &pool_size };
    r = xp_vk.CreateDescriptorPool(xp_vk_device, &dpci, NULL, &pool);
    if (r != 0) { xp_vk_fail("Vulkan descriptor pool failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; XpVkHandle pool;
             uint32_t setCount; const XpVkHandle* layouts; } dsai =
        { 34, NULL, pool, 1, &set_layout };
    r = xp_vk.AllocateDescriptorSets(xp_vk_device, &dsai, &set);
    if (r != 0) { xp_vk_fail("Vulkan descriptor set allocation failed", r); goto done; }
    struct { XpVkHandle buffer; uint64_t offset; uint64_t range; } dbi =
        { xp_vk_buffers[handle - 1].buffer, 0, (uint64_t)count * 4 };
    struct { uint32_t sType; const void* pNext; XpVkHandle dstSet;
             uint32_t dstBinding; uint32_t dstArrayElement;
             uint32_t descriptorCount; uint32_t descriptorType;
             const void* imageInfo; const void* bufferInfo;
             const void* texelView; } write =
        { 35, NULL, set, 0, 0, 1, 7, NULL, &dbi, NULL };
    xp_vk.UpdateDescriptorSets(xp_vk_device, 1, &write, 0, NULL);
    struct { uint32_t stages; uint32_t offset; uint32_t size; } pcr =
        { 0x20, 0, 8 };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t setLayoutCount; const XpVkHandle* setLayouts;
             uint32_t pushRangeCount; const void* pushRanges; } plci =
        { 30, NULL, 0, 1, &set_layout, 1, &pcr };
    r = xp_vk.CreatePipelineLayout(xp_vk_device, &plci, NULL, &layout);
    if (r != 0) { xp_vk_fail("Vulkan pipeline layout failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t stage; XpVkHandle module; const char* name;
             const void* spec; } stage =
        { 18, NULL, 0, 0x20, shader, "main", NULL };
    /* stage is a 48-byte struct by value at offset 24 (its
       pointer members force 8-byte alignment) */
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t pad; uint8_t stage[48]; XpVkHandle layout;
             XpVkHandle base; int32_t baseIndex; } cpci;
    memset(&cpci, 0, sizeof cpci);
    cpci.sType = 29;
    memcpy(cpci.stage, &stage, sizeof stage);
    cpci.layout = layout;
    cpci.baseIndex = -1;
    r = xp_vk.CreateComputePipelines(xp_vk_device, NULL, 1, &cpci, NULL,
                                     &pipeline);
    if (r != 0) { xp_vk_fail("Vulkan compute pipeline failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t family; } cpoci = { 39, NULL, 0x2 /* RESET */, xp_vk_queue_family };
    r = xp_vk.CreateCommandPool(xp_vk_device, &cpoci, NULL, &cmd_pool);
    if (r != 0) { xp_vk_fail("Vulkan command pool failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; XpVkHandle pool;
             uint32_t level; uint32_t count; } cbai =
        { 40, NULL, cmd_pool, 0, 1 };
    r = xp_vk.AllocateCommandBuffers(xp_vk_device, &cbai, &cmd);
    if (r != 0) { xp_vk_fail("Vulkan command buffer allocation failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             const void* inheritance; } cbbi = { 42, NULL, 0, NULL };
    r = xp_vk.BeginCommandBuffer(cmd, &cbbi);
    if (r != 0) { xp_vk_fail("Vulkan command begin failed", r); goto done; }
    xp_vk.CmdBindPipeline(cmd, 1 /* COMPUTE */, pipeline);
    xp_vk.CmdBindDescriptorSets(cmd, 1, layout, 0, 1, &set, 0, NULL);
    struct { int32_t factor; int32_t count; } pc =
        { (int32_t)push_value, (int32_t)count };
    xp_vk.CmdPushConstants(cmd, layout, 0x20, 0, 8, &pc);
    xp_vk.CmdDispatch(cmd, groups_x, 1, 1);
    r = xp_vk.EndCommandBuffer(cmd);
    if (r != 0) { xp_vk_fail("Vulkan command end failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; uint32_t waitCount;
             const XpVkHandle* waits; const uint32_t* waitStages;
             uint32_t cmdCount; const XpVkHandle* cmds;
             uint32_t signalCount; const XpVkHandle* signals; } submit =
        { 4, NULL, 0, NULL, NULL, 1, &cmd, 0, NULL };
    r = xp_vk.QueueSubmit(xp_vk_queue, 1, &submit, NULL);
    if (r != 0) { xp_vk_fail("Vulkan queue submit failed", r); goto done; }
    r = xp_vk.QueueWaitIdle(xp_vk_queue);
    if (r != 0) { xp_vk_fail("Vulkan queue wait failed", r); goto done; }
    /* download */
    r = xp_vk.MapMemory(xp_vk_device, xp_vk_buffers[handle - 1].memory,
                        0, (uint64_t)count * 4, 0, &mapped);
    if (r != 0) { xp_vk_fail("Vulkan memory map failed", r); goto done; }
    memcpy(xp_vk_buffers[handle - 1].host, mapped, (size_t)count * 4);
    xp_vk.UnmapMemory(xp_vk_device, xp_vk_buffers[handle - 1].memory);
    ok = 1;
done:
    if (cmd_pool) xp_vk.DestroyCommandPool(xp_vk_device, cmd_pool, NULL);
    if (pipeline) xp_vk.DestroyPipeline(xp_vk_device, pipeline, NULL);
    if (layout) xp_vk.DestroyPipelineLayout(xp_vk_device, layout, NULL);
    if (pool) xp_vk.DestroyDescriptorPool(xp_vk_device, pool, NULL);
    if (set_layout) xp_vk.DestroyDescriptorSetLayout(xp_vk_device, set_layout, NULL);
    if (shader) xp_vk.DestroyShaderModule(xp_vk_device, shader, NULL);
    return ok;
}

int64_t xprt_vk_compute_mul(int64_t handle, int64_t factor) {
    if (handle < 1 || handle > XP_VK_MAX_BUFFERS ||
        !xp_vk_buffers[handle - 1].host) {
        snprintf(xp_vk_err, sizeof xp_vk_err, "vk compute: unknown buffer handle");
        return 0;
    }
    uint32_t groups = (uint32_t)((xp_vk_buffers[handle - 1].count + 63) / 64);
    return xp_vk_dispatch(handle, xp_vk_mul_spirv,
                          sizeof xp_vk_mul_spirv, groups, factor);
}

/* Caller-supplied SPIR-V compute shader. Contract: entry point
   "main", binding 0 = storage buffer of int32 (the buffer),
   push constants {int32 push; int32 count}. groups_x is the
   workgroup count in X (the shader's local size is its own).
   A missing/invalid file or a shader the driver rejects is a
   loud 0 + gfx_vk_last_error(), never a silent skip. */
int64_t xprt_vk_compute_spirv_file(int64_t handle, const char* path,
                                   int64_t groups_x, int64_t push_value) {
    if (groups_x < 1 || groups_x > 65535) {
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "vk compute: groups_x must be 1..65535");
        return 0;
    }
    uint32_t* words = NULL;
    size_t bytes = 0;
    if (!xp_vk_load_spirv(path, &words, &bytes)) return 0;
    int64_t ok = xp_vk_dispatch(handle, words, bytes,
                                (uint32_t)groups_x, push_value);
    free(words);
    return ok;
}

/* ── Offscreen rendering ─────────────────────────────────────
   A render target is a host-side description (size, clear
   color, colored triangles in Vulkan NDC: x -1..1 left..right,
   y -1..1 top..bottom) plus, after xprt_vk_target_render(),
   the read-back RGBA pixels. Rendering builds a real graphics
   pipeline (embedded vertex shader; embedded fragment shader
   or a caller-supplied SPIR-V fragment shader with entry
   "main", input location 0 = vec4 color, output location 0 =
   vec4), draws into an R8G8B8A8 image, copies it to a staging
   buffer, and maps it back. No surface/swapchain: presenting
   to a window is not claimed. */
static const uint32_t xp_vk_vert_spirv[] = {
    0x07230203, 0x00010000, 0x00000000, 0x00000016, 0x00000000, 0x00020011, 0x00000001, 0x0003000e,
    0x00000000, 0x00000001, 0x0009000f, 0x00000000, 0x0000000f, 0x6e69616d, 0x00000000, 0x00000007,
    0x00000009, 0x0000000b, 0x0000000c, 0x00040047, 0x00000007, 0x0000001e, 0x00000000, 0x00040047,
    0x00000009, 0x0000001e, 0x00000001, 0x00040047, 0x0000000c, 0x0000001e, 0x00000000, 0x00040047,
    0x0000000b, 0x0000000b, 0x00000000, 0x00020013, 0x00000001, 0x00030016, 0x00000003, 0x00000020,
    0x00040017, 0x00000004, 0x00000003, 0x00000002, 0x00040017, 0x00000005, 0x00000003, 0x00000004,
    0x00040020, 0x00000006, 0x00000001, 0x00000004, 0x0004003b, 0x00000006, 0x00000007, 0x00000001,
    0x00040020, 0x00000008, 0x00000001, 0x00000005, 0x0004003b, 0x00000008, 0x00000009, 0x00000001,
    0x00040020, 0x0000000a, 0x00000003, 0x00000005, 0x0004003b, 0x0000000a, 0x0000000b, 0x00000003,
    0x0004003b, 0x0000000a, 0x0000000c, 0x00000003, 0x0004002b, 0x00000003, 0x0000000d, 0x00000000,
    0x0004002b, 0x00000003, 0x0000000e, 0x3f800000, 0x00030021, 0x00000002, 0x00000001, 0x00050036,
    0x00000001, 0x0000000f, 0x00000000, 0x00000002, 0x000200f8, 0x00000010, 0x0004003d, 0x00000004,
    0x00000011, 0x00000007, 0x0004003d, 0x00000005, 0x00000012, 0x00000009, 0x00050051, 0x00000003,
    0x00000014, 0x00000011, 0x00000000, 0x00050051, 0x00000003, 0x00000015, 0x00000011, 0x00000001,
    0x00070050, 0x00000005, 0x00000013, 0x00000014, 0x00000015, 0x0000000d, 0x0000000e, 0x0003003e,
    0x0000000b, 0x00000013, 0x0003003e, 0x0000000c, 0x00000012, 0x000100fd, 0x00010038,
};
static const uint32_t xp_vk_frag_spirv[] = {
    0x07230203, 0x00010000, 0x00000000, 0x0000000c, 0x00000000, 0x00020011, 0x00000001, 0x0003000e,
    0x00000000, 0x00000001, 0x0007000f, 0x00000004, 0x00000008, 0x6e69616d, 0x00000000, 0x00000005,
    0x00000007, 0x00030010, 0x00000008, 0x00000007, 0x00040047, 0x00000005, 0x0000001e, 0x00000000,
    0x00040047, 0x00000007, 0x0000001e, 0x00000000, 0x00020013, 0x00000001, 0x00030016, 0x00000002,
    0x00000020, 0x00040017, 0x00000003, 0x00000002, 0x00000004, 0x00040020, 0x00000004, 0x00000001,
    0x00000003, 0x0004003b, 0x00000004, 0x00000005, 0x00000001, 0x00040020, 0x00000006, 0x00000003,
    0x00000003, 0x0004003b, 0x00000006, 0x00000007, 0x00000003, 0x00030021, 0x00000009, 0x00000001,
    0x00050036, 0x00000001, 0x00000008, 0x00000000, 0x00000009, 0x000200f8, 0x0000000a, 0x0004003d,
    0x00000003, 0x0000000b, 0x00000005, 0x0003003e, 0x00000007, 0x0000000b, 0x000100fd, 0x00010038,
};

#define XP_VK_MAX_TARGETS 16
static struct {
    int w, h;
    float clear_rgba[4];
    float* verts;          /* 6 floats per vertex: x y r g b a */
    size_t vert_count, vert_cap;
    char* frag_path;       /* NULL = embedded fragment shader */
    uint8_t* pixels;       /* RGBA after render, else NULL */
} xp_vk_targets[XP_VK_MAX_TARGETS];

static int xp_vk_target_slot(int64_t handle) {
    if (handle < 1 || handle > XP_VK_MAX_TARGETS) return -1;
    return xp_vk_targets[handle - 1].w > 0 ? (int)(handle - 1) : -1;
}
static void xp_vk_unpack_color(int64_t color, float rgba[4]) {
    rgba[0] = (float)((color >> 24) & 255) / 255.0f;
    rgba[1] = (float)((color >> 16) & 255) / 255.0f;
    rgba[2] = (float)((color >> 8) & 255) / 255.0f;
    rgba[3] = (float)(color & 255) / 255.0f;
}

int64_t xprt_vk_target_new(int64_t w, int64_t h) {
    if (w < 1 || h < 1 || w > 8192 || h > 8192) {
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "vk target: size must be 1..8192 in each dimension");
        return 0;
    }
    if (!xp_vk_ensure_device()) return 0;
    if (!xp_vk_has_graphics) {
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "vk target: device has no graphics queue "
                 "(compute-only device)");
        return 0;
    }
    for (int i = 0; i < XP_VK_MAX_TARGETS; i++) {
        if (xp_vk_targets[i].w != 0) continue;
        memset(&xp_vk_targets[i], 0, sizeof xp_vk_targets[i]);
        xp_vk_targets[i].w = (int)w;
        xp_vk_targets[i].h = (int)h;
        xp_vk_targets[i].clear_rgba[3] = 1.0f;
        xp_vk_err[0] = '\0';
        return i + 1;
    }
    snprintf(xp_vk_err, sizeof xp_vk_err, "vk target: too many live targets");
    return 0;
}
void xprt_vk_target_clear(int64_t handle, int64_t color) {
    int s = xp_vk_target_slot(handle);
    if (s < 0) return;
    xp_vk_unpack_color(color, xp_vk_targets[s].clear_rgba);
}
int64_t xprt_vk_target_triangle(int64_t handle,
                                double x1, double y1, double x2, double y2,
                                double x3, double y3, int64_t color) {
    int s = xp_vk_target_slot(handle);
    if (s < 0) {
        snprintf(xp_vk_err, sizeof xp_vk_err, "vk target: unknown handle");
        return 0;
    }
    float rgba[4];
    xp_vk_unpack_color(color, rgba);
    double xs[3] = {x1, x2, x3}, ys[3] = {y1, y2, y3};
    if (xp_vk_targets[s].vert_count + 3 > xp_vk_targets[s].vert_cap) {
        size_t cap = xp_vk_targets[s].vert_cap
                         ? xp_vk_targets[s].vert_cap * 2 : 48;
        float* nv = (float*)realloc(xp_vk_targets[s].verts,
                                    cap * 6 * sizeof(float));
        if (!nv) {
            snprintf(xp_vk_err, sizeof xp_vk_err, "vk target: out of memory");
            return 0;
        }
        xp_vk_targets[s].verts = nv;
        xp_vk_targets[s].vert_cap = cap;
    }
    for (int i = 0; i < 3; i++) {
        float* v = xp_vk_targets[s].verts +
                   xp_vk_targets[s].vert_count * 6;
        v[0] = (float)xs[i]; v[1] = (float)ys[i];
        v[2] = rgba[0]; v[3] = rgba[1]; v[4] = rgba[2]; v[5] = rgba[3];
        xp_vk_targets[s].vert_count++;
    }
    return 1;
}
int64_t xprt_vk_target_fragment_file(int64_t handle, const char* path) {
    int s = xp_vk_target_slot(handle);
    if (s < 0) {
        snprintf(xp_vk_err, sizeof xp_vk_err, "vk target: unknown handle");
        return 0;
    }
    uint32_t* words = NULL;
    size_t bytes = 0;
    if (!xp_vk_load_spirv(path, &words, &bytes)) return 0;
    free(words);
    free(xp_vk_targets[s].frag_path);
    size_t n = strlen(path) + 1;
    xp_vk_targets[s].frag_path = (char*)malloc(n);
    if (!xp_vk_targets[s].frag_path) return 0;
    memcpy(xp_vk_targets[s].frag_path, path, n);
    return 1;
}
void xprt_vk_target_free(int64_t handle) {
    int s = xp_vk_target_slot(handle);
    if (s < 0) return;
    free(xp_vk_targets[s].verts);
    free(xp_vk_targets[s].frag_path);
    free(xp_vk_targets[s].pixels);
    memset(&xp_vk_targets[s], 0, sizeof xp_vk_targets[s]);
}
static void xp_vk_free_all_targets(void) {
    for (int i = 1; i <= XP_VK_MAX_TARGETS; i++) xprt_vk_target_free(i);
}
int64_t xprt_vk_target_pixel(int64_t handle, int64_t x, int64_t y) {
    int s = xp_vk_target_slot(handle);
    if (s < 0 || !xp_vk_targets[s].pixels) return -1;
    if (x < 0 || y < 0 || x >= xp_vk_targets[s].w ||
        y >= xp_vk_targets[s].h)
        return -1;
    const uint8_t* p = xp_vk_targets[s].pixels +
                       ((size_t)y * xp_vk_targets[s].w + x) * 4;
    return ((int64_t)p[0] << 24) | ((int64_t)p[1] << 16) |
           ((int64_t)p[2] << 8) | p[3];
}

/* Buffer + bound memory; required memory flags (0 = any). */
static int xp_vk_create_buffer(uint64_t size, uint32_t usage,
                               uint32_t required,
                               XpVkHandle* out_buffer,
                               XpVkHandle* out_memory) {
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint64_t size; uint32_t usage; uint32_t sharing;
             uint32_t qfCount; const uint32_t* qf; } bci =
        { 12, NULL, 0, size, usage, 0, 0, NULL };
    XpVkHandle buffer = NULL, memory = NULL;
    int32_t r = xp_vk.CreateBuffer(xp_vk_device, &bci, NULL, &buffer);
    if (r != 0) return (int)xp_vk_fail("Vulkan buffer creation failed", r);
    struct { uint64_t size; uint64_t alignment; uint32_t typeBits; } req;
    xp_vk.GetBufferMemoryRequirements(xp_vk_device, buffer, &req);
    int type_index = xp_vk_memory_type(req.typeBits, required);
    if (type_index < 0) {
        xp_vk.DestroyBuffer(xp_vk_device, buffer, NULL);
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "no Vulkan memory type for buffer (flags %u)", required);
        return 0;
    }
    struct { uint32_t sType; const void* pNext; uint64_t size;
             uint32_t typeIndex; } mai =
        { 5, NULL, req.size, (uint32_t)type_index };
    r = xp_vk.AllocateMemory(xp_vk_device, &mai, NULL, &memory);
    if (r != 0) {
        xp_vk.DestroyBuffer(xp_vk_device, buffer, NULL);
        return (int)xp_vk_fail("Vulkan memory allocation failed", r);
    }
    r = xp_vk.BindBufferMemory(xp_vk_device, buffer, memory, 0);
    if (r != 0) {
        xp_vk.FreeMemory(xp_vk_device, memory, NULL);
        xp_vk.DestroyBuffer(xp_vk_device, buffer, NULL);
        return (int)xp_vk_fail("Vulkan buffer bind failed", r);
    }
    *out_buffer = buffer;
    *out_memory = memory;
    return 1;
}
static int xp_vk_shader_module(const uint32_t* words, size_t bytes,
                               XpVkHandle* out) {
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             size_t codeSize; const uint32_t* code; } smci =
        { 16, NULL, 0, bytes, words };
    int32_t r = xp_vk.CreateShaderModule(xp_vk_device, &smci, NULL, out);
    if (r != 0)
        return (int)xp_vk_fail("Vulkan shader module creation failed "
                               "(driver rejected the SPIR-V)", r);
    return 1;
}

int64_t xprt_vk_target_render(int64_t handle) {
    int s = xp_vk_target_slot(handle);
    if (s < 0) {
        snprintf(xp_vk_err, sizeof xp_vk_err, "vk target: unknown handle");
        return 0;
    }
    if (!xp_vk_ensure_device()) return 0;
    if (!xp_vk_has_graphics) {
        snprintf(xp_vk_err, sizeof xp_vk_err,
                 "vk target: device has no graphics queue");
        return 0;
    }
    const uint32_t W = (uint32_t)xp_vk_targets[s].w;
    const uint32_t H = (uint32_t)xp_vk_targets[s].h;
    const uint32_t FORMAT = 37; /* VK_FORMAT_R8G8B8A8_UNORM */
    XpVkHandle image = NULL, image_mem = NULL, view = NULL;
    XpVkHandle render_pass = NULL, framebuffer = NULL;
    XpVkHandle vert_mod = NULL, frag_mod = NULL, layout = NULL;
    XpVkHandle pipeline = NULL, cmd_pool = NULL, cmd = NULL;
    XpVkHandle vbuf = NULL, vbuf_mem = NULL;
    XpVkHandle staging = NULL, staging_mem = NULL;
    uint32_t* frag_words = NULL;
    size_t frag_bytes = 0;
    int64_t ok = 0;
    int32_t r;

    /* Color image: optimal tiling, device-local if available. */
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t imageType; uint32_t format;
             uint32_t ew, eh, ed; uint32_t mipLevels, arrayLayers;
             uint32_t samples; uint32_t tiling; uint32_t usage;
             uint32_t sharing; uint32_t qfCount; const uint32_t* qf;
             uint32_t initialLayout; } ici =
        { 14, NULL, 0, 1 /*2D*/, FORMAT, W, H, 1, 1, 1, 1, 0 /*OPTIMAL*/,
          0x10 /*COLOR_ATTACHMENT*/ | 0x1 /*TRANSFER_SRC*/, 0, 0, NULL,
          0 /*UNDEFINED*/ };
    r = xp_vk.CreateImage(xp_vk_device, &ici, NULL, &image);
    if (r != 0) { xp_vk_fail("Vulkan image creation failed", r); goto done; }
    {
        struct { uint64_t size; uint64_t alignment; uint32_t typeBits; } req;
        xp_vk.GetImageMemoryRequirements(xp_vk_device, image, &req);
        int ti = xp_vk_memory_type(req.typeBits, 0x1 /*DEVICE_LOCAL*/);
        if (ti < 0) ti = xp_vk_memory_type(req.typeBits, 0);
        if (ti < 0) {
            snprintf(xp_vk_err, sizeof xp_vk_err,
                     "no Vulkan memory type for render image");
            goto done;
        }
        struct { uint32_t sType; const void* pNext; uint64_t size;
                 uint32_t typeIndex; } mai =
            { 5, NULL, req.size, (uint32_t)ti };
        r = xp_vk.AllocateMemory(xp_vk_device, &mai, NULL, &image_mem);
        if (r != 0) { xp_vk_fail("Vulkan image memory allocation failed", r); goto done; }
        r = xp_vk.BindImageMemory(xp_vk_device, image, image_mem, 0);
        if (r != 0) { xp_vk_fail("Vulkan image bind failed", r); goto done; }
    }
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             XpVkHandle image; uint32_t viewType; uint32_t format;
             uint32_t comp[4];
             uint32_t aspect, baseMip, levelCount, baseLayer, layerCount;
           } ivci =
        { 15, NULL, 0, image, 1 /*2D*/, FORMAT, {0, 0, 0, 0},
          0x1 /*COLOR*/, 0, 1, 0, 1 };
    r = xp_vk.CreateImageView(xp_vk_device, &ivci, NULL, &view);
    if (r != 0) { xp_vk_fail("Vulkan image view creation failed", r); goto done; }

    /* Render pass: clear -> store, final layout transfer-src. */
    struct { uint32_t flags, format, samples, loadOp, storeOp,
             stencilLoadOp, stencilStoreOp, initialLayout,
             finalLayout; } att =
        { 0, FORMAT, 1, 1 /*LOAD_CLEAR*/, 0 /*STORE*/,
          2 /*DONT_CARE*/, 1 /*DONT_CARE*/, 0 /*UNDEFINED*/,
          6 /*TRANSFER_SRC_OPTIMAL*/ };
    struct { uint32_t attachment, layout; } att_ref =
        { 0, 2 /*COLOR_ATTACHMENT_OPTIMAL*/ };
    struct { uint32_t flags, bindPoint, inputCount;
             const void* inputs; uint32_t colorCount;
             const void* colors; const void* resolves;
             const void* depth; uint32_t preserveCount;
             const uint32_t* preserves; } subpass =
        { 0, 0 /*GRAPHICS*/, 0, NULL, 1, &att_ref, NULL, NULL, 0, NULL };
    struct { uint32_t src, dst, srcStage, dstStage, srcAccess,
             dstAccess, flags; } deps[2] = {
        { ~0u /*EXTERNAL*/, 0, 0x400 /*COLOR_ATTACHMENT_OUTPUT*/,
          0x400, 0, 0x100 /*COLOR_ATTACHMENT_WRITE*/, 0 },
        { 0, ~0u, 0x400, 0x1000 /*TRANSFER*/,
          0x100, 0x800 /*TRANSFER_READ*/, 0 },
    };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t attCount; const void* atts;
             uint32_t subCount; const void* subs;
             uint32_t depCount; const void* deps; } rpci =
        { 38, NULL, 0, 1, &att, 1, &subpass, 2, deps };
    r = xp_vk.CreateRenderPass(xp_vk_device, &rpci, NULL, &render_pass);
    if (r != 0) { xp_vk_fail("Vulkan render pass creation failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             XpVkHandle renderPass; uint32_t attCount;
             const XpVkHandle* atts; uint32_t w, h, layers; } fbci =
        { 37, NULL, 0, render_pass, 1, &view, W, H, 1 };
    r = xp_vk.CreateFramebuffer(xp_vk_device, &fbci, NULL, &framebuffer);
    if (r != 0) { xp_vk_fail("Vulkan framebuffer creation failed", r); goto done; }

    if (!xp_vk_shader_module(xp_vk_vert_spirv, sizeof xp_vk_vert_spirv,
                             &vert_mod))
        goto done;
    if (xp_vk_targets[s].frag_path) {
        if (!xp_vk_load_spirv(xp_vk_targets[s].frag_path,
                              &frag_words, &frag_bytes))
            goto done;
        if (!xp_vk_shader_module(frag_words, frag_bytes, &frag_mod))
            goto done;
    } else if (!xp_vk_shader_module(xp_vk_frag_spirv,
                                    sizeof xp_vk_frag_spirv, &frag_mod)) {
        goto done;
    }
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t setLayoutCount; const XpVkHandle* setLayouts;
             uint32_t pushRangeCount; const void* pushRanges; } plci =
        { 30, NULL, 0, 0, NULL, 0, NULL };
    r = xp_vk.CreatePipelineLayout(xp_vk_device, &plci, NULL, &layout);
    if (r != 0) { xp_vk_fail("Vulkan pipeline layout failed", r); goto done; }

    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t stage; XpVkHandle module; const char* name;
             const void* spec; } stages[2] = {
        { 18, NULL, 0, 0x1 /*VERTEX*/, vert_mod, "main", NULL },
        { 18, NULL, 0, 0x10 /*FRAGMENT*/, frag_mod, "main", NULL },
    };
    struct { uint32_t binding, stride, inputRate; } vbind =
        { 0, 24, 0 /*VERTEX*/ };
    struct { uint32_t location, binding, format, offset; } vattrs[2] = {
        { 0, 0, 103 /*R32G32_SFLOAT*/, 0 },
        { 1, 0, 109 /*R32G32B32A32_SFLOAT*/, 8 },
    };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t bindCount; const void* binds;
             uint32_t attrCount; const void* attrs; } vinput =
        { 19, NULL, 0, 1, &vbind, 2, vattrs };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t topology, restart; } iasm =
        { 20, NULL, 0, 3 /*TRIANGLE_LIST*/, 0 };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t vpCount; const void* vps;
             uint32_t scCount; const void* scs; } vpstate =
        { 22, NULL, 0, 1, NULL, 1, NULL };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t depthClamp, discard, polygonMode, cullMode,
             frontFace, depthBias; float biasConst, biasClamp,
             biasSlope, lineWidth; } raster =
        { 23, NULL, 0, 0, 0, 0 /*FILL*/, 0 /*CULL_NONE*/, 0, 0,
          0, 0, 0, 1.0f };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t samples, sampleShading; float minShading;
             const uint32_t* sampleMask; uint32_t alphaCoverage,
             alphaOne; } msaa =
        { 24, NULL, 0, 1, 0, 1.0f, NULL, 0, 0 };
    struct { uint32_t blendEnable, srcColor, dstColor, colorOp,
             srcAlpha, dstAlpha, alphaOp, writeMask; } blend_att =
        { 0, 0, 0, 0, 0, 0, 0, 0xF };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t logicOpEnable, logicOp, attCount;
             const void* atts; float constants[4]; } blend =
        { 26, NULL, 0, 0, 0, 1, &blend_att, {0, 0, 0, 0} };
    uint32_t dyn_states[2] = { 0 /*VIEWPORT*/, 1 /*SCISSOR*/ };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t count; const uint32_t* states; } dynstate =
        { 27, NULL, 0, 2, dyn_states };
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t stageCount; const void* stages;
             const void* vinput; const void* iasm; const void* tess;
             const void* vp; const void* raster; const void* msaa;
             const void* depth; const void* blend; const void* dyn;
             XpVkHandle layout; XpVkHandle renderPass; uint32_t subpass;
             XpVkHandle base; int32_t baseIndex; } gpci =
        { 28, NULL, 0, 2, stages, &vinput, &iasm, NULL, &vpstate,
          &raster, &msaa, NULL, &blend, &dynstate, layout, render_pass,
          0, NULL, -1 };
    r = xp_vk.CreateGraphicsPipelines(xp_vk_device, NULL, 1, &gpci,
                                      NULL, &pipeline);
    if (r != 0) { xp_vk_fail("Vulkan graphics pipeline failed", r); goto done; }

    /* Vertex + staging buffers (host-visible coherent). */
    if (xp_vk_targets[s].vert_count > 0) {
        if (!xp_vk_create_buffer(
                xp_vk_targets[s].vert_count * 24, 0x80 /*VERTEX_BUFFER*/,
                0x2 /*HOST_VISIBLE*/ | 0x4 /*HOST_COHERENT*/,
                &vbuf, &vbuf_mem))
            goto done;
        void* mapped = NULL;
        r = xp_vk.MapMemory(xp_vk_device, vbuf_mem, 0,
                            xp_vk_targets[s].vert_count * 24, 0, &mapped);
        if (r != 0) { xp_vk_fail("Vulkan memory map failed", r); goto done; }
        memcpy(mapped, xp_vk_targets[s].verts,
               xp_vk_targets[s].vert_count * 24);
        xp_vk.UnmapMemory(xp_vk_device, vbuf_mem);
    }
    if (!xp_vk_create_buffer((uint64_t)W * H * 4, 0x2 /*TRANSFER_DST*/,
                             0x2 | 0x4, &staging, &staging_mem))
        goto done;

    struct { uint32_t sType; const void* pNext; uint32_t flags;
             uint32_t family; } cpoci =
        { 39, NULL, 0x2 /*RESET*/, xp_vk_queue_family };
    r = xp_vk.CreateCommandPool(xp_vk_device, &cpoci, NULL, &cmd_pool);
    if (r != 0) { xp_vk_fail("Vulkan command pool failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; XpVkHandle pool;
             uint32_t level, count; } cbai = { 40, NULL, cmd_pool, 0, 1 };
    r = xp_vk.AllocateCommandBuffers(xp_vk_device, &cbai, &cmd);
    if (r != 0) { xp_vk_fail("Vulkan command buffer allocation failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; uint32_t flags;
             const void* inheritance; } cbbi = { 42, NULL, 0, NULL };
    r = xp_vk.BeginCommandBuffer(cmd, &cbbi);
    if (r != 0) { xp_vk_fail("Vulkan command begin failed", r); goto done; }
    struct { float rgba[4]; } clear;
    memcpy(clear.rgba, xp_vk_targets[s].clear_rgba, sizeof clear.rgba);
    struct { uint32_t sType; const void* pNext; XpVkHandle renderPass;
             XpVkHandle framebuffer; int32_t ox, oy; uint32_t ew, eh;
             uint32_t clearCount; const void* clears; } rpbi =
        { 43, NULL, render_pass, framebuffer, 0, 0, W, H, 1, &clear };
    xp_vk.CmdBeginRenderPass(cmd, &rpbi, 0 /*INLINE*/);
    xp_vk.CmdBindPipeline(cmd, 0 /*GRAPHICS*/, pipeline);
    struct { float x, y, w, h, minDepth, maxDepth; } viewport =
        { 0, 0, (float)W, (float)H, 0, 1 };
    xp_vk.CmdSetViewport(cmd, 0, 1, &viewport);
    struct { int32_t ox, oy; uint32_t ew, eh; } scissor = { 0, 0, W, H };
    xp_vk.CmdSetScissor(cmd, 0, 1, &scissor);
    if (vbuf) {
        uint64_t offset = 0;
        xp_vk.CmdBindVertexBuffers(cmd, 0, 1, &vbuf, &offset);
        xp_vk.CmdDraw(cmd, (uint32_t)xp_vk_targets[s].vert_count, 1, 0, 0);
    }
    xp_vk.CmdEndRenderPass(cmd);
    struct { uint64_t bufferOffset; uint32_t rowLength, imageHeight;
             uint32_t aspect, mip, baseLayer, layerCount;
             int32_t ox, oy, oz; uint32_t ew, eh, ed; } copy_region =
        { 0, 0, 0, 0x1 /*COLOR*/, 0, 0, 1, 0, 0, 0, W, H, 1 };
    xp_vk.CmdCopyImageToBuffer(cmd, image, 6 /*TRANSFER_SRC_OPTIMAL*/,
                               staging, 1, &copy_region);
    r = xp_vk.EndCommandBuffer(cmd);
    if (r != 0) { xp_vk_fail("Vulkan command end failed", r); goto done; }
    struct { uint32_t sType; const void* pNext; uint32_t waitCount;
             const XpVkHandle* waits; const uint32_t* waitStages;
             uint32_t cmdCount; const XpVkHandle* cmds;
             uint32_t signalCount; const XpVkHandle* signals; } submit =
        { 4, NULL, 0, NULL, NULL, 1, &cmd, 0, NULL };
    r = xp_vk.QueueSubmit(xp_vk_queue, 1, &submit, NULL);
    if (r != 0) { xp_vk_fail("Vulkan queue submit failed", r); goto done; }
    r = xp_vk.QueueWaitIdle(xp_vk_queue);
    if (r != 0) { xp_vk_fail("Vulkan queue wait failed", r); goto done; }
    {
        void* mapped = NULL;
        r = xp_vk.MapMemory(xp_vk_device, staging_mem, 0,
                            (uint64_t)W * H * 4, 0, &mapped);
        if (r != 0) { xp_vk_fail("Vulkan memory map failed", r); goto done; }
        free(xp_vk_targets[s].pixels);
        xp_vk_targets[s].pixels = (uint8_t*)malloc((size_t)W * H * 4);
        if (xp_vk_targets[s].pixels)
            memcpy(xp_vk_targets[s].pixels, mapped, (size_t)W * H * 4);
        xp_vk.UnmapMemory(xp_vk_device, staging_mem);
        if (!xp_vk_targets[s].pixels) {
            snprintf(xp_vk_err, sizeof xp_vk_err, "vk target: out of memory");
            goto done;
        }
    }
    xp_vk_err[0] = '\0';
    ok = 1;
done:
    free(frag_words);
    if (cmd_pool) xp_vk.DestroyCommandPool(xp_vk_device, cmd_pool, NULL);
    if (pipeline) xp_vk.DestroyPipeline(xp_vk_device, pipeline, NULL);
    if (layout) xp_vk.DestroyPipelineLayout(xp_vk_device, layout, NULL);
    if (vert_mod) xp_vk.DestroyShaderModule(xp_vk_device, vert_mod, NULL);
    if (frag_mod) xp_vk.DestroyShaderModule(xp_vk_device, frag_mod, NULL);
    if (framebuffer) xp_vk.DestroyFramebuffer(xp_vk_device, framebuffer, NULL);
    if (render_pass) xp_vk.DestroyRenderPass(xp_vk_device, render_pass, NULL);
    if (view) xp_vk.DestroyImageView(xp_vk_device, view, NULL);
    if (image) xp_vk.DestroyImage(xp_vk_device, image, NULL);
    if (image_mem) xp_vk.FreeMemory(xp_vk_device, image_mem, NULL);
    if (vbuf) xp_vk.DestroyBuffer(xp_vk_device, vbuf, NULL);
    if (vbuf_mem) xp_vk.FreeMemory(xp_vk_device, vbuf_mem, NULL);
    if (staging) xp_vk.DestroyBuffer(xp_vk_device, staging, NULL);
    if (staging_mem) xp_vk.FreeMemory(xp_vk_device, staging_mem, NULL);
    return ok;
}
