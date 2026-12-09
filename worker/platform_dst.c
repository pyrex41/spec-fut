#include "platform.h"
#include "rollout.h"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* The spec's DST data (compiler/harness-gen.rkt over the harness sidecar,
   e.g. specs/ledger.harness.json): kir_dst_draw draws one event's words and
   kir_dst_reject is the migration-reject predicate. This file knows no field,
   event or input name. */
#include "kir_dst.h"
#if KIR_DST_IN_WORDS != ABI_IN_WORDS || KIR_DST_EVENT_WORDS != ABI_IN_WORDS - ABI_STATE_WORDS
#error "kir_dst.h was generated for a different frame than kir_abi.h"
#endif

enum { STEPS = 64 };
typedef OutputFrame Reply;
/* An event: the input frame's words after the state words, in ABI order. */
typedef struct { int64_t w[KIR_DST_EVENT_WORDS]; } Event;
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
    InputFrame frame;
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
int plat_recv_frame(PlatCtx *c, InputFrame *frame) {
    if (!c->ready) return 0;
    c->ready = 0;
    *frame = c->frame;
    return 1;
}
int plat_send_frame(PlatCtx *c, const OutputFrame *frame) {
    c->result = *frame;
    return 0;
}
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
/* --digest: FNV-1a 64 over every acknowledged active reply and every candidate
 * reply (before fault injection), in run order across the pinned seeds. Each
 * int64 is hashed as 8 little-endian bytes. Observation only: it draws no
 * random numbers and does not change control flow or default output. */
static uint64_t digest = UINT64_C(0xcbf29ce484222325), shadow_disagreements;
static void digest_i64(int64_t v) {
    uint64_t u = (uint64_t)v;
    for (unsigned k = 0; k < 8; k++) {
        digest ^= (u >> (8 * k)) & 0xff;
        digest *= UINT64_C(0x100000001b3);
    }
}
/* A Reply is the generated OutputFrame: ABI_OUT_WORDS words, the state words
 * (ABI_STATE_WORDS, at the same offsets as in the InputFrame) then the tag at
 * ABI_TAG_OFF (kir_abi.h, compiler/abi.rkt). The words are hashed in
 * frame order, which is the 4fa3461 order b[N], f[N], tag. */
static void digest_reply(Reply r) {
    for (size_t i = 0; i < ABI_OUT_WORDS; i++) digest_i64(r.w[i]);
}
static int same(Reply a, Reply b) {
    for (size_t i = 0; i < ABI_OUT_WORDS; i++)
        if (a.w[i] != b.w[i]) return 0;
    return 1;
}
/* Every state word lies within its field's signature bounds. (A function, so
 * a bound equal to a type limit is not a constant comparison for -Wtype-limits.) */
static int in_bounds(int64_t v, int64_t lo, int64_t hi) { return lo <= v && v <= hi; }
static int valid(Reply a) {
#define ABI_FIELD_IN_BOUNDS(field)                                                     \
    for (size_t i = ABI_##field##_OFF; i < ABI_##field##_OFF + ABI_##field##_LEN; i++) \
        if (!in_bounds(a.w[i], ABI_##field##_MIN, ABI_##field##_MAX)) return 0;
    ABI_STATE(ABI_FIELD_IN_BOUNDS)
#undef ABI_FIELD_IN_BOUNDS
    return 1;
}
static int same_event(Event a, Event b) {
    return !memcmp(a.w, b.w, sizeof a.w);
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
int worker_app_v2(PlatCtx *);
static Reply compute(PlatCtx *c, Reply state, Event event, int version) {
    uint64_t start = plat_clock_monotonic_ns(c);
    for (size_t i = 0; i < ABI_STATE_WORDS; i++) c->frame.w[i] = state.w[i];
    for (size_t i = 0; i < KIR_DST_EVENT_WORDS; i++) c->frame.w[ABI_STATE_WORDS + i] = event.w[i];
    c->ready = 1;
    int status = version == V2 ? worker_app_v2(c) : worker_app(c);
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
            if (policy.version == V1 && fault % 4 == 0) upgrade_signal = upgrade_migrate;
            require(c, rollout_step(&policy, upgrade_signal, threshold) == start_shadow, "upgrade");
        }
        Event event = {{0}};
        kir_dst_draw(c, event.w);
        Reply result = compute(c, state, event, policy.version);
        Rollout next = policy;
        if (policy.phase == SHADOW) {
            int candidate_version = policy.mode == MIGRATE ? V2 : policy.version;
            Reply candidate_result = compute(c, state, event, candidate_version);
            Reply expected = result;
            if (policy.mode == MIGRATE && kir_dst_reject(event.w)) {
                expected = state;
                expected.w[ABI_TAG_OFF] = ABI_TAG_REJECT;
            }
            digest_reply(candidate_result);
            if (!same(expected, candidate_result))
                shadow_disagreements++;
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
                candidate_result.w[ABI_TAG_OFF] = -7;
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
            digest_reply(result);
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
            old.event.w[0] ^= 1; /* a different event under the same id */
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
    int broken = 0, replay = 0, want_digest = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--selftest-fault"))
            broken = 1;
        else if (!strcmp(argv[i], "--digest"))
            want_digest = 1;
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
    if (want_digest)
        printf("DIGEST fnv1a64 %016" PRIx64 " seed %" PRIu64 " runs %" PRIu64
               " shadow_disagreements %" PRIu64 "\n",
               digest, seed, runs, shadow_disagreements);
    return 0;
}
