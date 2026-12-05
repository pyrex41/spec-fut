#define _POSIX_C_SOURCE 200809L
#include "platform.h"
#include <inttypes.h>
#include <stdio.h>
#include <time.h>

struct PlatCtx {
    FILE *in, *out;
};
int plat_recv_frame(PlatCtx *ctx, int64_t *b, int64_t *f, int64_t *e, int64_t *a) {
    int n = fscanf(ctx->in, "%" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNd64, b, f, e, a);
    return n == 4 ? 1 : n == EOF && feof(ctx->in) ? 0 : -1;
}
int plat_send_frame(PlatCtx *ctx, int64_t b, int64_t f, int64_t tag) {
    return fprintf(ctx->out, "%" PRId64 " %" PRId64 " %" PRId64 "\n", b, f, tag) < 0 ||
           fflush(ctx->out);
}
uint64_t plat_clock_monotonic_ns(PlatCtx *ctx) {
    (void)ctx;
    struct timespec t;
    return clock_gettime(CLOCK_MONOTONIC, &t) ? 0 : UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}
uint64_t plat_rand_u64(PlatCtx *ctx) {
    (void)ctx;
    uint64_t x;
    FILE *in = fopen("/dev/urandom", "rb");
    if (!in)
        return 0;
    if (fread(&x, sizeof x, 1, in) != 1)
        x = 0;
    fclose(in);
    return x;
}
/* The OTP host owns the durable journal; the native worker has no write grant. */
int plat_wal_append(PlatCtx *ctx, const void *buf, size_t len) {
    (void)ctx;
    (void)buf;
    (void)len;
    return -1;
}
int plat_wal_sync(PlatCtx *ctx) {
    (void)ctx;
    return -1;
}
void plat_yield(PlatCtx *ctx) { (void)ctx; }
int main(void) {
    PlatCtx ctx = {stdin, stdout};
    return worker_app(&ctx);
}
