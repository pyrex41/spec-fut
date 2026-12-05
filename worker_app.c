#include "platform.h"
#include "kernel.c"

int worker_app(PlatCtx *ctx) {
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
}
