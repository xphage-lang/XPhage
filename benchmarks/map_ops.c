#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
/* Open-addressing int64->int64 map, linear probing, load < 0.5:
   the honest C baseline (no std hash map in C). */
typedef struct { int64_t key, val; int used; } Entry;
static uint64_t hash64(int64_t x){ uint64_t h=(uint64_t)x*0x9E3779B97F4A7C15ULL; return h^(h>>32); }
int main(void){
    int64_t total=0;
    for(int round=0;round<10;round++){
        size_t cap=262144; Entry* t=calloc(cap,sizeof(Entry));
        for(int64_t i=0;i<100000;i++){
            size_t p=hash64(i)&(cap-1);
            while(t[p].used && t[p].key!=i) p=(p+1)&(cap-1);
            t[p].used=1; t[p].key=i; t[p].val=i*3;
        }
        for(int64_t j=0;j<100000;j++){
            size_t p=hash64(j)&(cap-1);
            while(t[p].used && t[p].key!=j) p=(p+1)&(cap-1);
            total+=t[p].val%11;
        }
        free(t);
    }
    printf("%lld\n",(long long)total); return 0;
}
