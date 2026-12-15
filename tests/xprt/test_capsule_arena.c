/* Capsule arena runtime test (Lysogen Phase 2): bump allocation,
   nesting, bulk exit, growth of arena blocks, free no-op, and
   heap behaviour outside a capsule. Run under ASan/UBSan/LSan
   by run_sanitizer_golden.sh-style flags; leaks are failures. */
#include "xprt.h"
#include <stdio.h>
#include <string.h>
#include <assert.h>

int main(void) {
    /* Outside a capsule: plain heap, depth/bytes are zero. */
    assert(xprt_capsule_depth() == 0);
    assert(xprt_capsule_bytes() == 0);
    XpStr* heap = xprt_str_new("heap");
    xprt_str_free(heap);

    xprt_capsule_enter();
    assert(xprt_capsule_depth() == 1);
    /* Many strings + a growing Vec + a growing Map, none freed
       individually: bulk exit reclaims everything. */
    int64_t total = 0;
    for (int i = 0; i < 10000; i++) {
        XpStr* s = xprt_str_from_int(i);
        total += xprt_str_len(s);
        if (i % 3 == 0) xprt_str_free(s); /* arena free: no-op */
    }
    XpVec* v = xprt_vec_new();
    for (int i = 0; i < 5000; i++) xprt_vec_push_word(v, (uint64_t)i);
    assert(xprt_vec_len(v) == 5000);
    assert(xprt_vec_get_word(v, 4999) == 4999);
    XpHMap* m = xprt_hmap_new(0);
    for (int i = 0; i < 2000; i++)
        xprt_hmap_set(m, (uint64_t)i, (uint64_t)(i * 2));
    assert(xprt_hmap_len(m) == 2000);
    assert(xprt_hmap_get(m, 1999) == 3998);
    /* String append growth reallocs an arena block by copying. */
    XpStr* big = xprt_str_new("x");
    for (int i = 0; i < 20; i++) big = xprt_str_append_assign(big, big);
    assert(xprt_str_len(big) == (1 << 20));
    assert(xprt_capsule_bytes() > 0);

    /* Nested capsule: inner exit must not disturb outer data. */
    XpStr* outer = xprt_str_new("outer-value");
    xprt_capsule_enter();
    assert(xprt_capsule_depth() == 2);
    for (int i = 0; i < 1000; i++) (void)xprt_str_from_int(i);
    xprt_capsule_exit();
    assert(xprt_capsule_depth() == 1);
    assert(strcmp(xprt_str_cstr(outer), "outer-value") == 0);
    assert(xprt_vec_get_word(v, 42) == 42);

    /* Large single allocation gets a dedicated chunk. */
    void* large = xprt_capsule_alloc(4 * 1024 * 1024);
    memset(large, 0xAB, 4 * 1024 * 1024);
    xprt_capsule_exit();
    assert(xprt_capsule_depth() == 0);
    assert(xprt_capsule_bytes() == 0);

    /* A second capsule reuses the mechanism cleanly. */
    xprt_capsule_enter();
    XpStr* again = xprt_str_new("again");
    assert(strcmp(xprt_str_cstr(again), "again") == 0);
    xprt_capsule_exit();

    printf("capsule arena ok total=%lld\n", (long long)total);
    return 0;
}
