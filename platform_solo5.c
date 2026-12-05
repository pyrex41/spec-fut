#include "platform.h"
#include "solo5_abi.h"

struct PlatCtx {
    solo5_handle_t net;
    struct solo5_net_info info;
    uint8_t peer[SOLO5_NET_ALEN];
    uint8_t packet[LEDGER_PACKET_MAX];
    uint64_t rng;
#ifdef LEDGER_SOLO5_BLOCK
    solo5_handle_t block;
    struct solo5_block_info block_info;
    uint8_t pending[4096];
    size_t pending_size;
    uint64_t block_offset;
#endif
};

static uint64_t read_u64(const uint8_t *p) {
    uint64_t x = 0;
    for (size_t i = 0; i < 8; ++i) x = (x << 8) | p[i];
    return x;
}
static int64_t read_i64(const uint8_t *p) {
    uint64_t bits = read_u64(p);
    if (bits <= INT64_MAX) return (int64_t)bits;
    return -1 - (int64_t)(UINT64_MAX - bits);
}
static void write_i64(uint8_t *p, int64_t x) {
    uint64_t bits = (uint64_t)x;
    for (size_t i = 0; i < 8; ++i) p[7-i] = (uint8_t)(bits >> (8*i));
}
static int address_equal(const uint8_t *a, const uint8_t *b) {
    for (size_t i = 0; i < SOLO5_NET_ALEN; ++i)
        if (a[i] != b[i]) return 0;
    return 1;
}
static int receive(PlatCtx *ctx, size_t count) {
    for (;;) {
        size_t n = 0;
        solo5_result_t rc = solo5_net_read(ctx->net,ctx->packet,sizeof ctx->packet,&n);
        if (rc == SOLO5_R_AGAIN) {
            solo5_handle_set_t ready;
            solo5_yield(solo5_clock_monotonic() + UINT64_C(1000000), &ready);
            continue;
        }
        if (rc != SOLO5_R_OK) return -1;
        uint8_t *p = ctx->packet;
        if (n < 15 || !address_equal(p,ctx->info.mac_address) ||
            p[12] != (LEDGER_ETHERTYPE >> 8) || p[13] != (LEDGER_ETHERTYPE & 255)) continue;
        if (p[14] == LEDGER_STOP) return 0;
        if (p[14] != LEDGER_REQUEST || n < 15 + count*8) return -1;
        for (size_t i = 0; i < SOLO5_NET_ALEN; ++i) ctx->peer[i] = p[6+i];
        return 1;
    }
}
static int send(PlatCtx *ctx, const int64_t *values, size_t count) {
    uint8_t *p = ctx->packet;
    size_t n = 15 + 8*count;
    for (size_t i = 0; i < SOLO5_NET_ALEN; ++i) {
        p[i] = ctx->peer[i];
        p[6+i] = ctx->info.mac_address[i];
    }
    p[12] = LEDGER_ETHERTYPE >> 8;
    p[13] = LEDGER_ETHERTYPE & 255;
    p[14] = LEDGER_RESPONSE;
    for (size_t i = 0; i < count; ++i) write_i64(p+15+8*i,values[i]);
    return solo5_net_write(ctx->net,p,n) == SOLO5_R_OK ? 0 : -1;
}
#ifdef LEDGER_MULTI
int plat_recv_multi(PlatCtx *ctx, InputFrame *f) {
    int rc = receive(ctx, 2*NUM_ACCOUNTS+4);
    if (rc != 1) return rc;
    const uint8_t *p = ctx->packet+15;
    for (size_t i=0;i<NUM_ACCOUNTS;++i) { f->b[i]=read_i64(p); p+=8; }
    for (size_t i=0;i<NUM_ACCOUNTS;++i) { f->f[i]=read_i64(p); p+=8; }
    f->e=read_i64(p); f->from=read_i64(p+8); f->to=read_i64(p+16); f->a=read_i64(p+24);
    return 1;
}
int plat_send_multi(PlatCtx *ctx, const OutputFrame *f) {
    int64_t values[2*NUM_ACCOUNTS+1];
    for (size_t i=0;i<NUM_ACCOUNTS;++i) {
        values[i]=f->b[i]; values[NUM_ACCOUNTS+i]=f->f[i];
    }
    values[2*NUM_ACCOUNTS]=f->tag;
    return send(ctx,values,2*NUM_ACCOUNTS+1);
}
#else
int plat_recv_frame(PlatCtx *ctx,int64_t *b,int64_t *f,int64_t *e,int64_t *a) {
    int rc=receive(ctx,4);
    if (rc!=1) return rc;
    const uint8_t *p=ctx->packet+15;
    *b=read_i64(p); *f=read_i64(p+8); *e=read_i64(p+16); *a=read_i64(p+24);
    return 1;
}
int plat_send_frame(PlatCtx *ctx,int64_t b,int64_t f,int64_t tag) {
    const int64_t values[]={b,f,tag};
    return send(ctx,values,3);
}
#endif
uint64_t plat_clock_monotonic_ns(PlatCtx *ctx) {
    (void)ctx; return solo5_clock_monotonic();
}
uint64_t plat_rand_u64(PlatCtx *ctx) {
    uint64_t z=(ctx->rng+=UINT64_C(0x9e3779b97f4a7c15));
    z=(z^(z>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    z=(z^(z>>27))*UINT64_C(0x94d049bb133111eb);
    return z^(z>>31);
}
/* Optional block I/O is separate from the host journal. Solo5 provides
 * whole-block read/write but no flush call promising power-loss durability.
 * A failed durability acknowledgement must never be reported as success. */
int solo5_block_roundtrip(solo5_handle_t handle, solo5_off_t offset,
                          const uint8_t *data, uint8_t *readback, size_t size) {
    if (solo5_block_write(handle,offset,data,size)!=SOLO5_R_OK ||
        solo5_block_read(handle,offset,readback,size)!=SOLO5_R_OK) return -1;
    for (size_t i=0;i<size;++i) if (data[i]!=readback[i]) return -1;
    return 0;
}
int plat_wal_append(PlatCtx *ctx,const void *buf,size_t len) {
#ifdef LEDGER_SOLO5_BLOCK
    if (!len || ctx->pending_size || len!=ctx->block_info.block_size ||
        len>sizeof ctx->pending || ctx->block_offset>ctx->block_info.capacity ||
        len>ctx->block_info.capacity-ctx->block_offset) return -1;
    const uint8_t *data=buf;
    for(size_t i=0;i<len;++i) ctx->pending[i]=data[i];
    ctx->pending_size=len;
    return 0;
#else
    (void)ctx;(void)buf;(void)len;return -1;
#endif
}
int plat_wal_sync(PlatCtx *ctx) {
#ifdef LEDGER_SOLO5_BLOCK
    uint8_t readback[4096];
    if (ctx->pending_size &&
        solo5_block_roundtrip(ctx->block,ctx->block_offset,ctx->pending,readback,ctx->pending_size)==0) {
        ctx->pending_size=0;
    }
#else
    (void)ctx;
#endif
    return -1; /* Readback is not a durable flush. */
}
void plat_yield(PlatCtx *ctx) { (void)ctx;solo5_yield(solo5_clock_monotonic(),0); }
int solo5_app_main(const struct solo5_start_info *info) {
    (void)info;
    PlatCtx ctx = {0};
    if (solo5_net_acquire("service",&ctx.net,&ctx.info)!=SOLO5_R_OK ||
        ctx.info.mtu > LEDGER_PACKET_MAX-SOLO5_NET_HLEN) return 2;
#ifdef LEDGER_MULTI
    if (ctx.info.mtu < 1+8*(2*NUM_ACCOUNTS+4)) return 2;
#else
    if (ctx.info.mtu < 33) return 2;
#endif
#ifdef LEDGER_SOLO5_BLOCK
    if (solo5_block_acquire("journal",&ctx.block,&ctx.block_info)!=SOLO5_R_OK) return 2;
#endif
    ctx.rng=solo5_clock_monotonic();
    return worker_app(&ctx);
}
