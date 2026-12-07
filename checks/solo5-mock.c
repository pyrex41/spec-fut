#include "solo5_abi.h"
#include "account_capacity.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
static uint8_t mac[6]={2,1,2,3,4,5}, peer[6]={2,9,8,7,6,5};
static unsigned requests, replies;
static uint64_t clock_ns;
solo5_result_t solo5_net_acquire(const char *name,solo5_handle_t *h,struct solo5_net_info *i) {
    assert(!strcmp(name,"service")); *h=1; memcpy(i->mac_address,mac,6); i->mtu=1500;return SOLO5_R_OK;
}
static void encode(uint8_t *p,int64_t v) {
    uint64_t bits=(uint64_t)v;
    for (unsigned i=0;i<8;i++) p[7-i]=(uint8_t)(bits>>(i*8));
}
solo5_result_t solo5_net_read(solo5_handle_t h,uint8_t *p,size_t n,size_t *read) {
    assert(h==1&&n>=1514);
    if (requests++==0) return SOLO5_R_AGAIN;
    memset(p,0,n);
    memcpy(p,mac,6);memcpy(p+6,peer,6);p[12]=0x88;p[13]=0xb5;
    if(requests==3) {p[14]=LEDGER_STOP;*read=15;return SOLO5_R_OK;}
    assert(requests==2);
    /* Deposit 7 into cell 1: every word 0 but `to` = 1 and `amount` = 7
       (offsets from the generated ABI header). */
    p[14]=LEDGER_REQUEST;*read=15+8*ABI_IN_WORDS;
    encode(p+15+8*ABI_to_OFF,1);
    encode(p+15+8*ABI_amount_OFF,7);
    return SOLO5_R_OK;
}
solo5_result_t solo5_net_write(solo5_handle_t h,const uint8_t *p,size_t n) {
    assert(h==1 && n==15+8*ABI_OUT_WORDS && p[14]==LEDGER_RESPONSE);
    assert(!memcmp(p,peer,6)&&!memcmp(p+6,mac,6));
    /* Reply: balance of cell 1 is 7, every other word (and the tag) 0. */
    size_t at=15+8*(ABI_balances_OFF+1);
    uint8_t expected[8]={0,0,0,0,0,0,0,7};
    assert(!memcmp(p+at,expected,8));
    for(size_t i=15;i<n;i++) if(i<at||i>=at+8) assert(p[i]==0);
    replies++;return SOLO5_R_OK;
}
solo5_time_t solo5_clock_monotonic(void) {return ++clock_ns;}
void solo5_yield(solo5_time_t t,solo5_handle_set_t *r) {clock_ns=t;if(r)*r=0;}
static uint8_t disk[512];
solo5_result_t solo5_block_acquire(const char *name,solo5_handle_t *h,struct solo5_block_info *i) {
    assert(!strcmp(name,"journal")); *h=2;i->capacity=sizeof disk;i->block_size=sizeof disk;return SOLO5_R_OK;
}
solo5_result_t solo5_block_write(solo5_handle_t h,solo5_off_t off,const uint8_t *p,size_t n) {
    assert(h==2&&off==0&&n==sizeof disk);memcpy(disk,p,n);return SOLO5_R_OK;
}
solo5_result_t solo5_block_read(solo5_handle_t h,solo5_off_t off,uint8_t *p,size_t n) {
    assert(h==2&&off==0&&n==sizeof disk);memcpy(p,disk,n);return SOLO5_R_OK;
}
int main(void) {
    uint8_t data[512]={42},copy[512]={0};
    assert(solo5_block_roundtrip(2,0,data,copy,sizeof data)==0 && copy[0]==42);
    struct solo5_start_info info={0};
    assert(solo5_app_main(&info)==0 && replies==1);
    puts("PASS Solo5 ABI frame, retry, guest entry point, block readback and shutdown");
    return 0;
}
