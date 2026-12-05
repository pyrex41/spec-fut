#define _POSIX_C_SOURCE 200809L
#include "platform.h"
#include <inttypes.h>
#include <ctype.h>
#include <errno.h>
#include <stdlib.h>
#include <stdio.h>
#include <time.h>

struct PlatCtx {
    FILE *in, *out;
};
/* Parse bounded signed decimal tokens without scanf's out-of-range UB. */
static int read_int(FILE *in, int64_t *value) {
    char token[32];
    int ch;
    size_t n=0;
    do { ch=fgetc(in); } while (ch!=EOF && isspace((unsigned char)ch));
    if (ch==EOF) return feof(in) ? 0 : -1;
    do {
        if (n+1>=sizeof token) return -1;
        token[n++]=(char)ch;
        ch=fgetc(in);
    } while (ch!=EOF && !isspace((unsigned char)ch));
    token[n]='\0';
    errno=0;
    char *end;
    intmax_t parsed=strtoimax(token,&end,10);
    if (errno==ERANGE || end!=token+n || end==token ||
        parsed<INT64_MIN || parsed>INT64_MAX) return -1;
    *value=(int64_t)parsed;
    return 1;
}
#ifdef LEDGER_MULTI
int plat_recv_multi(PlatCtx *ctx, InputFrame *frame) {
    int n = read_int(ctx->in, &frame->b[0]);
    if (n != 1) return n;
    for (size_t j = 1; j < NUM_ACCOUNTS; j++)
        if (read_int(ctx->in, &frame->b[j]) != 1) return -1;
    for (size_t j = 0; j < NUM_ACCOUNTS; j++)
        if (read_int(ctx->in, &frame->f[j]) != 1) return -1;
    return read_int(ctx->in,&frame->e)==1 && read_int(ctx->in,&frame->from)==1 &&
           read_int(ctx->in,&frame->to)==1 && read_int(ctx->in,&frame->a)==1 ? 1 : -1;
}
int plat_send_multi(PlatCtx *ctx, const OutputFrame *frame) {
    for (size_t j = 0; j < NUM_ACCOUNTS; j++)
        if (fprintf(ctx->out, "%" PRId64 " ", frame->b[j]) < 0) return 1;
    for (size_t j = 0; j < NUM_ACCOUNTS; j++)
        if (fprintf(ctx->out, "%" PRId64 " ", frame->f[j]) < 0) return 1;
    return fprintf(ctx->out, "%" PRId64 "\n", frame->tag) < 0 || fflush(ctx->out);
}
#else
int plat_recv_frame(PlatCtx *ctx, int64_t *b, int64_t *f, int64_t *e, int64_t *a) {
    int n=read_int(ctx->in,b);
    if (n!=1) return n;
    return read_int(ctx->in,f)==1 && read_int(ctx->in,e)==1 && read_int(ctx->in,a)==1 ? 1 : -1;
}
int plat_send_frame(PlatCtx *ctx, int64_t b, int64_t f, int64_t tag) {
    return fprintf(ctx->out, "%" PRId64 " %" PRId64 " %" PRId64 "\n", b, f, tag) < 0 ||
           fflush(ctx->out);
}
#endif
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
