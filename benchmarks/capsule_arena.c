/* Capsule arena vs malloc/free micro-benchmark (Lysogen Phase 2).
   Same work both sides: N rounds of M small string allocations
   with content writes and length reads. The malloc side frees
   every allocation; the capsule side bulk-releases per round.
   Build: cc -O2 -Ixprt benchmarks/capsule_arena.c xprt/xprt.c -lm -lpthread */
#include "xprt.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000.0 + ts.tv_nsec / 1e6;
}

int main(void) {
    const int rounds = 2000, per = 1000;
    int64_t total = 0;
    double t0 = now_ms();
    for (int r = 0; r < rounds; r++) {
        for (int i = 0; i < per; i++) {
            XpStr* s = xprt_str_from_int(i);
            total += xprt_str_len(s);
            xprt_str_free(s);
        }
    }
    double malloc_ms = now_ms() - t0;
    t0 = now_ms();
    for (int r = 0; r < rounds; r++) {
        xprt_capsule_enter();
        for (int i = 0; i < per; i++) {
            XpStr* s = xprt_str_from_int(i);
            total += xprt_str_len(s);
        }
        xprt_capsule_exit();
    }
    double capsule_ms = now_ms() - t0;
    printf("allocations=%d total=%lld\n", rounds * per, (long long)total);
    printf("malloc/free: %.1f ms\n", malloc_ms);
    printf("capsule arena: %.1f ms\n", capsule_ms);
    printf("speedup: %.2fx\n", malloc_ms / capsule_ms);
    return 0;
}
