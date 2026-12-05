#include "platform.h"
#include "rollout.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { STEPS = 64 };
#ifdef LEDGER_MULTI
typedef OutputFrame Reply;
#else
typedef struct { int64_t b, f, tag; } Reply;
#endif
typedef struct { int64_t e, a, from, to; } Event;
typedef struct {
    int id;
    Event event;
    Reply reply;
    int selected, evidence, version;
} Record;
typedef struct {
    Record records[STEPS];
    size_t count;
} Log;
struct PlatCtx {
    uint64_t seed, rng, clock;
    unsigned step;
    const char *fault;
    unsigned char disk[STEPS * sizeof(Record) + 1], pending[sizeof(Record)];
    size_t disk_bytes, pending_bytes;
    Log index;
    int disable_sync, ready;
#ifdef LEDGER_MULTI
    InputFrame frame;
#else
    int64_t frame[4];
#endif
    Reply result;
};
static void require(PlatCtx *c, int ok, const char *property) {
    if (!ok) {
        printf("{\"seed\":%" PRIu64
               ",\"step\":%u,\"fault_injected\":\"%s\",\"invariant_violated\":\"%s\"}\n",
               c->seed, c->step, c->fault, property);
        exit(1);
    }
}
uint64_t plat_rand_u64(PlatCtx *c) {
    uint64_t z = (c->rng += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}
uint64_t plat_clock_monotonic_ns(PlatCtx *c) { return c->clock; }
void plat_yield(PlatCtx *c) { c->clock += 1 + plat_rand_u64(c) % 100; }
#ifdef LEDGER_MULTI
int plat_recv_multi(PlatCtx *c, InputFrame *frame) {
    if (!c->ready) return 0;
    c->ready = 0;
    *frame = c->frame;
    return 1;
}
int plat_send_multi(PlatCtx *c, const OutputFrame *frame) {
    c->result = *frame;
    return 0;
}
#else
int plat_recv_frame(PlatCtx *c, int64_t *b, int64_t *f, int64_t *e, int64_t *a) {
    if (!c->ready)
        return 0;
    c->ready = 0;
    *b = c->frame[0];
    *f = c->frame[1];
    *e = c->frame[2];
    *a = c->frame[3];
    return 1;
}
int plat_send_frame(PlatCtx *c, int64_t b, int64_t f, int64_t tag) {
    c->result = (Reply){b, f, tag};
    return 0;
}
#endif
int plat_wal_append(PlatCtx *c, const void *buf, size_t n) {
    if (c->pending_bytes || n != sizeof(Record) || c->disk_bytes + n > sizeof c->disk)
        return -1;
    memcpy(c->pending, buf, n);
    c->pending_bytes = n;
    return 0;
}
int plat_wal_sync(PlatCtx *c) {
    if (!c->pending_bytes)
        return -1;
    if (!c->disable_sync) {
        memcpy(c->disk + c->disk_bytes, c->pending, c->pending_bytes);
        c->disk_bytes += c->pending_bytes;
    }
    c->pending_bytes = 0;
    return 0;
}
static int same(Reply a, Reply b) {
#ifdef LEDGER_MULTI
    for (size_t i = 0; i < NUM_ACCOUNTS; i++)
        if (a.b[i] != b.b[i] || a.f[i] != b.f[i]) return 0;
    return a.tag == b.tag;
#else
    return a.b == b.b && a.f == b.f && a.tag == b.tag;
#endif
}
static int valid(Reply a) {
#ifdef LEDGER_MULTI
    for (size_t i = 0; i < NUM_ACCOUNTS; i++)
        if (a.b[i] < 0 || a.f[i] < 0 || a.f[i] > 1) return 0;
    return 1;
#else
    return a.b >= 0 && (a.f == 0 || a.f == 1);
#endif
}
static int same_event(Event a, Event b) {
    return a.e == b.e && a.a == b.a && a.from == b.from && a.to == b.to;
}
static int lookup(const Log *l, int id, Event event, Reply *out) {
    for (size_t i = 0; i < l->count; i++) {
        Record r = l->records[i];
        if (r.id == id) {
            if (!same_event(r.event, event))
                return -1;
            *out = r.reply;
            return 1;
        }
    }
    return 0;
}
static int recover(PlatCtx *c, Reply *state, Rollout *policy) {
    c->pending_bytes = 0;
    if (c->disk_bytes % sizeof(Record))
        return -1;
    c->index.count = c->disk_bytes / sizeof(Record);
    memcpy(c->index.records, c->disk, c->disk_bytes);
    Record last = {0};
    if (c->index.count)
        last = c->index.records[c->index.count - 1];
    *state = last.reply;
    policy->persisted = last.selected;
    policy->evidence = policy->threshold = last.evidence;
    policy->version = last.version;
    return rollout_step(policy, active_crash_restart, 0) == stop_active ? 0 : -1;
}
#ifdef LEDGER_MULTI
int worker_app_v2(PlatCtx *);
#endif
static Reply compute(PlatCtx *c, Reply state, Event event, int version) {
    uint64_t start = plat_clock_monotonic_ns(c);
#ifdef LEDGER_MULTI
    for (size_t i = 0; i < NUM_ACCOUNTS; i++) {
        c->frame.b[i] = state.b[i];
        c->frame.f[i] = state.f[i];
    }
    c->frame.e = event.e;
    c->frame.a = event.a;
    c->frame.from = event.from;
    c->frame.to = event.to;
#else
    c->frame[0] = state.b;
    c->frame[1] = state.f;
    c->frame[2] = event.e;
    c->frame[3] = event.a;
#endif
    c->ready = 1;
#ifdef LEDGER_MULTI
    int status = version == V2 ? worker_app_v2(c) : worker_app(c);
#else
    (void)version;
    int status = worker_app(c);
#endif
    require(c, status == 0 && plat_clock_monotonic_ns(c) > start, "worker_frame");
    return c->result;
}
static void simulate(uint64_t seed, int broken) {
    PlatCtx ctx = {.seed = seed, .rng = seed, .disable_sync = broken};
    PlatCtx *c = &ctx;
    Rollout policy = {0};
    Reply state = {0};
    Log acknowledged = {0};
    int matches = 0, threshold = 1, selected = OLD, durable_version = V1;
    for (c->step = 0; c->step < STEPS; c->step++) {
        unsigned fault = (unsigned)(plat_rand_u64(c) % 12);
        c->fault = "none";
        if (policy.phase == IDLE && fault % 2 == 0) {
            threshold = 1 + (int)(plat_rand_u64(c) % 6);
            matches = 0;
            enum signal upgrade_signal = upgrade;
#ifdef LEDGER_MULTI
            if (policy.version == V1 && fault % 4 == 0) upgrade_signal = upgrade_migrate;
#endif
            require(c, rollout_step(&policy, upgrade_signal, threshold) == start_shadow, "upgrade");
        }
        int64_t e = plat_rand_u64(c) % 3, a = (int64_t)(plat_rand_u64(c) % 1000) - 10;
        Event event = {e, a, 0, 0};
#ifdef LEDGER_MULTI
        event.e = (int64_t)(plat_rand_u64(c) % 4);
        event.from = (int64_t)(plat_rand_u64(c) % NUM_ACCOUNTS);
        event.to = (int64_t)(plat_rand_u64(c) % NUM_ACCOUNTS);
#endif
        Reply result = compute(c, state, event, policy.version);
        Rollout next = policy;
        if (policy.phase == SHADOW) {
            int candidate_version = policy.mode == MIGRATE ? V2 : policy.version;
            Reply candidate_result = compute(c, state, event, candidate_version);
            Reply expected = result;
#ifdef LEDGER_MULTI
            if (policy.mode == MIGRATE && event.e == 2 && event.a > 100) {
                expected = state;
                expected.tag = -1;
            }
#endif
            enum signal sig = shadow_match;
            if (fault == 1) {
                c->fault = "shadow_exit";
                sig = shadow_exit;
            }
            uint64_t deadline = plat_clock_monotonic_ns(c) + 1000;
            if (fault == 2) {
                c->fault = "timeout";
                c->clock = deadline + 1;
            }
            if (plat_clock_monotonic_ns(c) > deadline)
                sig = shadow_mismatch;
            if (fault == 3) {
                c->fault = "divergence";
                candidate_result.tag = -7;
            }
            if (!same(expected, candidate_result))
                sig = shadow_mismatch;
            enum command cmd = rollout_step(&next, sig, 0);
            if (sig == shadow_match) {
                matches++;
                require(c,
                        cmd == (matches == threshold ? commit_promote_and_close_old : commit_event),
                        "promotion_threshold");
                if (matches == threshold)
                    require(c, next.persisted == CANDIDATE && next.evidence == threshold,
                            "promotion_evidence");
            } else
                require(c, cmd == close_shadow, "shadow_abort");
        }
        Record r = {(int)c->step, event, result, next.persisted, next.evidence, next.version};
        require(c, plat_wal_append(c, &r, sizeof r) == 0, "append");
        if (fault == 4 && !broken) {
            c->fault = "power_loss_before_sync";
            require(c, recover(c, &state, &policy) == 0, "reopen");
        } else {
            require(c, plat_wal_sync(c) == 0, "sync");
            c->index.records[c->index.count++] = r;
            acknowledged.records[acknowledged.count++] = r;
            state = result;
            policy = next;
            selected = next.active;
            durable_version = next.version;
            if (fault % 4 == 0 || broken) {
                c->fault = broken ? "disabled_sync" : "crash_after_ack";
                require(c, recover(c, &state, &policy) == 0, "restart");
            }
        }
        require(c, c->index.count == acknowledged.count, "acknowledged_record_count");
        require(c, policy.active == selected && policy.persisted == selected, "persisted_worker");
        require(c, policy.version == durable_version, "persisted_version");
        Reply expected = {0};
        for (size_t i = 0; i < acknowledged.count; i++) {
            Record actual = c->index.records[i], wanted = acknowledged.records[i];
            require(c,
                    actual.id == wanted.id && same_event(actual.event, wanted.event) &&
                        actual.selected == wanted.selected && actual.evidence == wanted.evidence && actual.version == wanted.version &&
                        same(actual.reply, wanted.reply),
                    "acknowledged_history");
        }
        if (acknowledged.count)
            expected = acknowledged.records[acknowledged.count - 1].reply;
        require(c, same(state, expected) && valid(state),
                "recovered_state");
        if (acknowledged.count) {
            Record old = acknowledged.records[plat_rand_u64(c) % acknowledged.count];
            Reply receipt;
            require(c,
                    lookup(&c->index, old.id, old.event, &receipt) == 1 &&
                        same(receipt, old.reply),
                    "retry_receipt");
            old.event.a++;
            require(c, lookup(&c->index, old.id, old.event, &receipt) == -1,
                    "command_id_conflict");
        }
        if (fault == 5) {
            c->fault = "torn_tail";
            c->disk[c->disk_bytes++] = 0xab;
            unsigned char before[sizeof c->disk];
            size_t damaged_bytes = c->disk_bytes;
            memcpy(before, c->disk, damaged_bytes);
            require(c, recover(c, &state, &policy) == -1 && c->disk_bytes == damaged_bytes && !memcmp(before, c->disk, damaged_bytes),
                    "torn_tail_refusal");
            c->disk_bytes--; /* fork the next step from the undamaged test image */
        }
    }
}
static uint64_t number(const char *s) {
    char *end;
    errno = 0;
    unsigned long long n = strtoull(s, &end, 10);
    if (errno || *end || *s < '0' || *s > '9')
        exit(2);
    return (uint64_t)n;
}
int main(int argc, char **argv) {
    uint64_t seed = 1, runs = 2000;
    int broken = 0, replay = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--selftest-fault"))
            broken = 1;
        else if (!strcmp(argv[i], "--runs") && i + 1 < argc)
            runs = number(argv[++i]);
        else if (!strcmp(argv[i], "--seed") && i + 1 < argc)
            seed = number(argv[++i]);
        else if (!strcmp(argv[i], "--replay-seed") && i + 1 < argc) {
            seed = number(argv[++i]);
            replay = 1;
        } else
            return 2;
    }
    if (replay)
        runs = 1;
    if (!runs)
        return 2;
    for (uint64_t i = 0; i < runs; i++)
        simulate(seed + i, broken);
    printf("PASS %" PRIu64 " deterministic schedules\n", runs);
    return 0;
}
