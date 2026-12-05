#ifndef LEDGER_PLATFORM_H
#define LEDGER_PLATFORM_H
#include <stddef.h>
#include <stdint.h>
typedef struct PlatCtx PlatCtx;
#ifdef LEDGER_MULTI
#include "account_capacity.h"
typedef struct { int64_t b[NUM_ACCOUNTS], f[NUM_ACCOUNTS], e, from, to, a; } InputFrame;
typedef struct { int64_t b[NUM_ACCOUNTS], f[NUM_ACCOUNTS], tag; } OutputFrame;
int plat_recv_multi(PlatCtx *, InputFrame *);
int plat_send_multi(PlatCtx *, const OutputFrame *);
#else
int plat_recv_frame(PlatCtx *, int64_t *, int64_t *, int64_t *, int64_t *);
int plat_send_frame(PlatCtx *, int64_t, int64_t, int64_t);
#endif
uint64_t plat_clock_monotonic_ns(PlatCtx *);
uint64_t plat_rand_u64(PlatCtx *);
int plat_wal_append(PlatCtx *, const void *, size_t);
int plat_wal_sync(PlatCtx *);
void plat_yield(PlatCtx *);
int worker_app(PlatCtx *);
#endif
