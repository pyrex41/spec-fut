#ifndef LEDGER_SOLO5_ABI_H
#define LEDGER_SOLO5_ABI_H
#include "vendor/solo5/solo5.h"
#define LEDGER_ETHERTYPE 0x88b5
#define LEDGER_PACKET_MAX 2048
#define LEDGER_REQUEST 1
#define LEDGER_RESPONSE 2
#define LEDGER_STOP 3
int solo5_block_roundtrip(solo5_handle_t,solo5_off_t,const uint8_t *,uint8_t *,size_t);
#endif
