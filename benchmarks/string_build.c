#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
/* Naive append with realloc+memcpy per char (the direct
   equivalent of s = s + "x" without a builder type). */
int main(void){
    int64_t total=0;
    for(int round=0;round<200;round++){
        size_t len=0,cap=16; char* s=malloc(cap);
        for(int i=0;i<10000;i++){
            if(len+2>cap){cap*=2;s=realloc(s,cap);}
            s[len++]='x'; s[len]='\0';
        }
        total+=(int64_t)len;
        free(s);
    }
    printf("%lld\n",(long long)total); return 0;
}
