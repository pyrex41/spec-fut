#ifndef LEDGER_PLATFORM_H
#define LEDGER_PLATFORM_H
#include <stddef.h>
#include <stdint.h>
typedef struct PlatCtx PlatCtx;
int plat_recv_frame(PlatCtx *, int64_t *, int64_t *, int64_t *, int64_t *);
int plat_send_frame(PlatCtx *, int64_t, int64_t, int64_t);
uint64_t plat_clock_monotonic_ns(PlatCtx *);
uint64_t plat_rand_u64(PlatCtx *);
int plat_wal_append(PlatCtx *, const void *, size_t);
int plat_wal_sync(PlatCtx *);
void plat_yield(PlatCtx *);
int worker_app(PlatCtx *);
#endif
