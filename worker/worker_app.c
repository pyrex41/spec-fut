#include "platform.h"
#include "kernel.c"

int worker_app(PlatCtx *ctx) {
    InputFrame i;
    int status;
    while ((status = plat_recv_frame(ctx, &i)) == 1) {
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
        if (plat_send_frame(ctx, &o)) return 1;
        plat_yield(ctx);
    }
    return status == 0 ? 0 : 2;
}
