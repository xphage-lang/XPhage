#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
int main(void){
    int64_t total=0;
    for(int round=0;round<20;round++){
        size_t cap=16,len=0; int64_t* v=malloc(cap*sizeof(int64_t));
        for(int64_t i=0;i<1000000;i++){ if(len==cap){cap*=2;v=realloc(v,cap*sizeof(int64_t));} v[len++]=i; }
        for(size_t j=0;j<len;j++) total+=v[j]%13;
        free(v);
    }
    printf("%lld\n",(long long)total); return 0;
}
