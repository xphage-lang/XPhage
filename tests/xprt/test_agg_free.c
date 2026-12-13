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

    /* Displaced-element freeing: set/clear/remove/duplicate
       operations free the word the container stops owning.
       Under ASan/LSan any leak or double free here fails. */
    for (int iter = 0; iter < 5000; iter++) {
        XpVec* dv = xprt_vec_new();
        xprt_vec_push(dv, (void*)(uintptr_t)owned_str("a"));
        xprt_vec_set_free(dv, 0, (void*)(uintptr_t)owned_str("b"), "s");
        xprt_vec_push(dv, (void*)(uintptr_t)owned_str("c"));
        xprt_vec_clear_free(dv, "s");
        CHECK(xprt_vec_len(dv) == 0);
        xprt_vec_free(dv);

        XpHMap* dm = xprt_hmap_new(1);
        XpVec* inner1 = xprt_vec_new();
        xprt_vec_push(inner1, owned_str("x"));
        xprt_hmap_set_free(dm, (uint64_t)(uintptr_t)owned_str("k"),
                           (uint64_t)(uintptr_t)inner1, "s", "V<s>");
        XpVec* inner2 = xprt_vec_new();
        xprt_vec_push(inner2, owned_str("y"));
        /* overwrite: old value + duplicate incoming key freed */
        xprt_hmap_set_free(dm, (uint64_t)(uintptr_t)owned_str("k"),
                           (uint64_t)(uintptr_t)inner2, "s", "V<s>");
        CHECK(xprt_hmap_len(dm) == 1);
        XpStr* lookup_k = xprt_str_new("k");
        CHECK(xprt_hmap_remove_free(dm,
                  (uint64_t)(uintptr_t)lookup_k, "s", "V<s>") == 1);
        xprt_str_release(lookup_k);
        xprt_hmap_set_free(dm, (uint64_t)(uintptr_t)owned_str("z"),
                           (uint64_t)(uintptr_t)owned_str("w"), "s", "s");
        xprt_hmap_clear_free(dm, "s", "s");
        CHECK(xprt_hmap_len(dm) == 0);
        xprt_hmap_free(dm);

        XpHSet* ds = xprt_hset_new(1);
        CHECK(xprt_hset_add_free(ds,
                  (uint64_t)(uintptr_t)owned_str("one"), "s") == 1);
        /* duplicate: incoming copy freed, set unchanged */
        CHECK(xprt_hset_add_free(ds,
                  (uint64_t)(uintptr_t)owned_str("one"), "s") == 0);
        CHECK(xprt_hset_len(ds) == 1);
        XpStr* lookup_one = xprt_str_new("one");
        CHECK(xprt_hset_remove_free(ds,
                  (uint64_t)(uintptr_t)lookup_one, "s") == 1);
        xprt_str_release(lookup_one);
        xprt_hset_add_free(ds, (uint64_t)(uintptr_t)owned_str("two"), "s");
        xprt_hset_clear_free(ds, "s");
        CHECK(xprt_hset_len(ds) == 0);
        xprt_hset_free(ds);
        if (failures) return 1;
    }

    /* Descriptor-aware blob keys: forge block F<s,i> keyed by str
       CONTENT (a different string object with equal text finds
       the entry), nested B<F<s,i>> and enum E<s;> layouts, plus
       aggregate/key ordering. */
    for (int iter = 0; iter < 2000; iter++) {
        XpHMap* km = xprt_hmap_new_blob_desc("F<s,i>");
        uint64_t* k1 = (uint64_t*)xprt_env_alloc(2 * 8);
        k1[0] = (uint64_t)(uintptr_t)owned_str("alpha");
        k1[1] = 1;
        xprt_hmap_set(km, (uint64_t)(uintptr_t)k1, 10);
        uint64_t* k2 = (uint64_t*)xprt_env_alloc(2 * 8);
        k2[0] = (uint64_t)(uintptr_t)owned_str("alpha");
        k2[1] = 1;
        CHECK(xprt_hmap_has(km, (uint64_t)(uintptr_t)k2));
        CHECK(xprt_hmap_get(km, (uint64_t)(uintptr_t)k2) == 10);
        uint64_t* k3 = (uint64_t*)xprt_env_alloc(2 * 8);
        k3[0] = (uint64_t)(uintptr_t)owned_str("beta");
        k3[1] = 1;
        CHECK(!xprt_hmap_has(km, (uint64_t)(uintptr_t)k3));
        CHECK(xprt_key_cmp(k1, k3, "F<s,i>") < 0);
        CHECK(xprt_key_cmp(k3, k1, "F<s,i>") > 0);
        CHECK(xprt_key_cmp(k1, k2, "F<s,i>") == 0);
        CHECK(xprt_agg_cmp(k1, k3, "F<s,i>") < 0);
        /* clone keeps descriptor mode */
        XpHMap* kc = xprt_hmap_clone(km);
        CHECK(xprt_hmap_get(kc, (uint64_t)(uintptr_t)k2) == 10);
        xprt_hmap_free(kc);
        xprt_hmap_free(km);
        xprt_agg_free(k1, "F<s,i>");
        xprt_agg_free(k2, "F<s,i>");
        xprt_agg_free(k3, "F<s,i>");

        XpHSet* ks = xprt_hset_new_blob_desc("E<s;>");
        uint64_t* e1 = (uint64_t*)xprt_env_alloc(2 * 8);
        e1[0] = 0;
        e1[1] = (uint64_t)(uintptr_t)owned_str("named");
        CHECK(xprt_hset_add(ks, (uint64_t)(uintptr_t)e1) == 1);
        uint64_t* e2 = (uint64_t*)xprt_env_alloc(2 * 8);
        e2[0] = 0;
        e2[1] = (uint64_t)(uintptr_t)owned_str("named");
        CHECK(xprt_hset_has(ks, (uint64_t)(uintptr_t)e2));
        CHECK(xprt_hset_add(ks, (uint64_t)(uintptr_t)e2) == 0);
        xprt_hset_free(ks);
        xprt_agg_free(e1, "E<s;>");
        xprt_agg_free(e2, "E<s;>");
        if (failures) return 1;
    }

    /* NULL / scalar / pointer descriptors are no-ops. */
    xprt_agg_free(NULL, nested);
    xprt_agg_free((void*)(uintptr_t)42, "i");
    xprt_agg_free((void*)(uintptr_t)42, "p");
    xprt_agg_free(NULL, NULL);

    if (failures) return 1;
    puts("agg_free: ok");
    return 0;
}
