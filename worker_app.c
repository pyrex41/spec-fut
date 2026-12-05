#include "platform.h"
#include "kernel.c"

int worker_app(PlatCtx *ctx) {
#ifdef LEDGER_MULTI
    InputFrame i;
    int status;
    while ((status = plat_recv_multi(ctx, &i)) == 1) {
        AccountArray b, f;
        for (size_t j = 0; j < NUM_ACCOUNTS; j++) {
            if (i.b[j] < 0 || i.f[j] < 0 || i.f[j] > 1) return 2;
            b.cells[j] = i.b[j];
            f.cells[j] = i.f[j];
        }
        LedgerState r = step(b, f, i.e, i.from, i.to, i.a);
        OutputFrame o;
        for (size_t j = 0; j < NUM_ACCOUNTS; j++) {
            o.b[j] = r.balances.cells[j];
            o.f[j] = r.frozen.cells[j];
        }
        o.tag = r.tag;
        if (plat_send_multi(ctx, &o)) return 1;
        plat_yield(ctx);
    }
    return status == 0 ? 0 : 2;
#else
    int64_t b, f, e, a;
    int status;
    while ((status = plat_recv_frame(ctx, &b, &f, &e, &a)) == 1) {
        if (b < 0 || (f != 0 && f != 1))
            return 2;
        Result r = step(b, f, e, a);
        if (plat_send_frame(ctx, r.balance, r.frozen, r.tag))
            return 1;
        plat_yield(ctx);
    }
    return status == 0 ? 0 : 2;
#endif
}
