/* C-level test for xprt_agg_free (the inverse of xprt_agg_clone).
   Built with ASan/UBSan + LeakSanitizer by run_agg_free.sh where
   available: any leak, double free, or use-after-free in the
   descriptor-recursive free fails the process. Values are built
   with the same copy-in rules the native backend uses (str /
   closure slots retained, aggregates cloned in), so freeing one
   copy must leave the other fully usable. */
#include "xprt.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int failures = 0;
#define CHECK(cond) do { \
    if (!(cond)) { fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); failures++; } \
} while (0)

static XpStr* owned_str(const char* s) {
    XpStr* r = xprt_str_new(s);
    xprt_str_retain(r); /* copy-in retain: the container owns one ref */
    return r;
}

/* Vec<Map<str, Vec<str>>> with two entries. */
static void* build_nested(void) {
    XpVec* outer = xprt_vec_new();
    for (int i = 0; i < 2; i++) {
        XpHMap* m = xprt_hmap_new(1);
        XpVec* inner = xprt_vec_new();
        xprt_vec_push(inner, owned_str(i ? "beta" : "alpha"));
        xprt_vec_push(inner, owned_str("gamma"));
        xprt_hmap_set(m, (uint64_t)(uintptr_t)owned_str(i ? "k2" : "k1"),
                      (uint64_t)(uintptr_t)inner);
        xprt_vec_push(outer, m);
    }
    return outer;
}

static int dummy_fn(void* env) { (void)env; return 7; }

int main(void) {
    const char* nested = "V<M<s,V<s>>>";
    for (int iter = 0; iter < 20000; iter++) {
        void* a = build_nested();
        void* b = xprt_agg_clone(a, nested);
        xprt_agg_free(a, nested);          /* original dies first */
        void* c = xprt_agg_clone(b, nested);
        CHECK(xprt_agg_eq(b, c, nested));   /* clone unaffected */
        xprt_agg_free(b, nested);
        xprt_agg_free(c, nested);
        if (failures) return 1;
    }

    /* Forge block F<V<s>,E<i;s>,k>: Vec<str> field, enum field
       (variant 1 = str payload), closure field. */
    const char* forge = "F<V<s>,E<i;s>,k>";
    uint64_t* block = (uint64_t*)xprt_env_alloc(3 * 8);
    XpVec* v = xprt_vec_new();
    xprt_vec_push(v, owned_str("field"));
    block[0] = (uint64_t)(uintptr_t)v;
    uint64_t* en = (uint64_t*)xprt_env_alloc(2 * 8);
    en[0] = 1;
    en[1] = (uint64_t)(uintptr_t)owned_str("payload");
    block[1] = (uint64_t)(uintptr_t)en;
    uint64_t* box = (uint64_t*)xprt_env_alloc(16);
    box[0] = (uint64_t)(uintptr_t)dummy_fn;
    box[1] = (uint64_t)(uintptr_t)xprt_env_alloc(8);
    xprt_closure_retain(box); /* copy-in retain */
    block[2] = (uint64_t)(uintptr_t)box;
    void* copy = xprt_agg_clone(block, forge);
    xprt_agg_free(block, forge);
    CHECK(xprt_agg_eq(copy, copy, forge));
    xprt_agg_free(copy, forge);

    /* Map with a composite (forge) key + Set<str>: M<F<i,i>,s>, S<s>. */
    XpHMap* m = xprt_hmap_new_blob(2);
    uint64_t* key = (uint64_t*)xprt_env_alloc(2 * 8);
    key[0] = 3; key[1] = 4;
    xprt_hmap_set(m, (uint64_t)(uintptr_t)key,
                  (uint64_t)(uintptr_t)owned_str("v"));
    void* mcopy = xprt_agg_clone(m, "M<F<i,i>,s>");
    xprt_agg_free(m, "M<F<i,i>,s>");
    CHECK(xprt_agg_eq(mcopy, mcopy, "M<F<i,i>,s>"));
    xprt_agg_free(mcopy, "M<F<i,i>,s>");

    XpHSet* s = xprt_hset_new(1);
    xprt_hset_add(s, (uint64_t)(uintptr_t)owned_str("one"));
    xprt_hset_add(s, (uint64_t)(uintptr_t)owned_str("two"));
    void* scopy = xprt_agg_clone(s, "S<s>");
    xprt_agg_free(s, "S<s>");
    CHECK(xprt_hset_len((XpHSet*)scopy) == 2);
    xprt_agg_free(scopy, "S<s>");

    /* NULL / scalar / pointer descriptors are no-ops. */
    xprt_agg_free(NULL, nested);
    xprt_agg_free((void*)(uintptr_t)42, "i");
    xprt_agg_free((void*)(uintptr_t)42, "p");
    xprt_agg_free(NULL, NULL);

    if (failures) return 1;
    puts("agg_free: ok");
    return 0;
}
