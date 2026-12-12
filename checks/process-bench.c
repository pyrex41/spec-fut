#ifdef __APPLE__
#define _DARWIN_C_SOURCE 1
#endif
#include <assert.h>
#include <stdio.h>
#include <time.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef __APPLE__
#include <libproc.h>
#include <unistd.h>
static uint64_t instructions(void) {
    struct rusage_info_v4 r;
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&r)) return 0;
    return r.ri_instructions;
}
#else
static uint64_t instructions(void) { return 0; }
#endif
#include "process.c"
enum { N=4096, rounds=2000 };
static int64_t input[N], trace[2*N];
static volatile uint64_t sink;
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC,&t);
    return (double)t.tv_sec + t.tv_nsec*1e-9;
}
int main(void) {
    int64_t cfg[]={5};
    for (int i=0;i<N;i++) input[i]=i%97;
    int64_t batch[]={4,5,6,7,INT64_MAX,100};
    Result test=process(batch,6,0,cfg,1,trace,2*N);
    assert(test.ok==0 && test.state==INT64_MAX-2 && test.count==8);
    assert(trace[4]==2 && trace[5]==1);
    assert(process(batch,3,0,cfg,0,trace,2*N).ok==-2);
    double start=now();
    uint64_t before=instructions();
    for(int i=0;i<rounds;i++){
        input[0]=i%97;
        Result r=process(input,N,0,cfg,1,trace,2*N);
        assert(r.ok==1);
        sink+=r.state+trace[i%r.count]+r.count;
    }
    uint64_t after=instructions();
    double elapsed=now()-start;
    printf("checksum=%llu us/batch=%.3f items/s=%.0f instructions/batch=%llu\n",
        (unsigned long long)sink,elapsed*1e6/rounds,rounds*N/elapsed,
        (unsigned long long)((after-before)/rounds));
    return 0;
}
