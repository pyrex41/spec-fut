#include <inttypes.h>
#include <stdio.h>
#include "kernel.c"

/* Trusted supervisor port. Each frame is four signed 64-bit integers. */
int main(void) {
    int64_t b, f, e, a;
    while (scanf("%" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNd64, &b, &f, &e, &a) == 4) {
        if (b < 0 || (f != 0 && f != 1)) return 2;
        Result r = step(b, f, e, a);
        printf("%" PRId64 " %" PRId64 " %" PRId64 "\n", r.balance, r.frozen, r.tag);
        fflush(stdout);
    }
    return 0;
}
