/* Independent materializing implementation for the discount pipeline. */
#include <stddef.h>
#include <stdint.h>
typedef struct { int ok; int64_t state; size_t count; } Result;
Result process(const int64_t *xs,size_t n,int64_t s,const int64_t *cfg,size_t m,int64_t *log,size_t cap){
    if(s<0 || m!=1 || cfg[0]<0 || n>4096) return (Result){-2,s,0};
    int64_t a[4096],b[4096],c[4096];
    size_t an=0,cn=0,k=0;
    for(size_t i=0;i<n;i++){
        if(xs[i]<0) return (Result){-2,s,0};
        if(xs[i]>=cfg[0]) a[an++]=xs[i];
    }
    for(size_t i=0;i<an;i++) b[i]=a[i]-cfg[0];
    for(size_t i=0;i<an;i++) if(b[i]>=0) c[cn++]=b[i];
    for(size_t i=0;i<cn;i++){
        if(c[i]>INT64_MAX-s) return (Result){0,s,k};
        if(k==cap) return (Result){-1,s,k};
        log[k++]=c[i];
        if(k==cap) return (Result){-1,s,k};
        log[k++]=s;
        s+=c[i];
    }
    return (Result){1,s,k};
}
