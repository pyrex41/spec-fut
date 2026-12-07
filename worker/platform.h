#ifndef LEDGER_PLATFORM_H
#define LEDGER_PLATFORM_H
#include <stddef.h>
#include <stdint.h>
/* The frames are generated from the spec signature (compiler/abi.rkt, G1-14):
   InputFrame is int64_t w[ABI_IN_WORDS], OutputFrame is int64_t w[ABI_OUT_WORDS],
   in the signature's word order. A platform moves words; it knows nothing else
   of the spec. */
#include "account_capacity.h"
typedef struct PlatCtx PlatCtx;
int plat_recv_frame(PlatCtx *, InputFrame *);
int plat_send_frame(PlatCtx *, const OutputFrame *);
uint64_t plat_clock_monotonic_ns(PlatCtx *);
uint64_t plat_rand_u64(PlatCtx *);
int plat_wal_append(PlatCtx *, const void *, size_t);
int plat_wal_sync(PlatCtx *);
void plat_yield(PlatCtx *);
int worker_app(PlatCtx *);
#endif
