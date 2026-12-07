#include "platform.h"
#include "kernel.c"

/* kernel.c (compiler.rkt) is the C lowering of the translation-validated
   residuals plus the flat-word ABI adapter: abi_valid checks the frame's state
   words against the signature bounds, abi_step runs the transition on the word
   arrays. Every symbol in it is static, so worker_app is this translation unit's
   only global. */
int worker_app(PlatCtx *ctx) {
    InputFrame i;
    int status;
    while ((status = plat_recv_frame(ctx, &i)) == 1) {
        OutputFrame o;
        if (!abi_valid(&i)) return 2;
        abi_step(&i, &o);
        if (plat_send_frame(ctx, &o)) return 1;
        plat_yield(ctx);
    }
    return status == 0 ? 0 : 2;
}
