# Workers, DST & Solo5

One C99 worker loop (`worker/worker_app.c`) plus the compiled transition kernel (`kernel.c`) runs unmodified on three completely different execution backends: a stripped POSIX binary, a deterministic simulation harness with seeded fault injection, and a freestanding Solo5 unikernel (`hvt` / `spt`).

## The 7-function platform ABI (`worker/platform.h`)

`worker_app.c` never calls POSIX, libc I/O, or OS timers directly. All host interaction crosses seven functions declared in `worker/platform.h`:

| Function | Signature | Role |
| --- | --- | --- |
| `plat_recv_frame` | `int plat_recv_frame(PlatCtx *, InputFrame *)` | Receive next `InputFrame` (`1` = frame, `0` = clean stop, `<0` = error) |
| `plat_send_frame` | `int plat_send_frame(PlatCtx *, const OutputFrame *)` | Emit resulting `OutputFrame` (`0` = ok, `<0` = error) |
| `plat_clock_monotonic_ns` | `uint64_t plat_clock_monotonic_ns(PlatCtx *)` | Monotonic timestamp (real clock in POSIX/Solo5, deterministic counter in DST) |
| `plat_rand_u64` | `uint64_t plat_rand_u64(PlatCtx *)` | Pseudo-random 64-bit word (seeded SplitMix64 in DST/Solo5) |
| `plat_wal_append` | `int plat_wal_append(PlatCtx *, const void *, size_t)` | Stage one WAL record (used by DST; returns `-1` when host owns WAL) |
| `plat_wal_sync` | `int plat_wal_sync(PlatCtx *)` | Flush staged WAL record durably |
| `plat_yield` | `void plat_yield(PlatCtx *)` | Cooperative yield (advances virtual clock in DST; `solo5_yield` on Solo5) |

The frames are flat word arrays generated from the spec signature into `account_capacity.h` (`compiler/abi.rkt:8-16`, `worker/platform.h:5-9`):

```c
typedef struct { int64_t w[ABI_IN_WORDS]; } InputFrame;
typedef struct { int64_t w[ABI_OUT_WORDS]; } OutputFrame;
```

A platform moves `ABI_IN_WORDS` words in and `ABI_OUT_WORDS` words out, in the signature's word order: state cells, then the selector and the inputs; out, the state cells and then the tag. It knows nothing else about the spec. For `specs/ledger.json` that is `2*4 + 4 = 12` words in and `2*4 + 1 = 9` words out. `worker_app.c` calls the generated `abi_valid` and exits with status `2` on a frame whose state words are outside the signature bounds. Otherwise it calls `abi_step` (`worker/worker_app.c:9-20`).

## Comparing the three backends

| Backend | Source file | Transport & clock | Durability model |
| --- | --- | --- | --- |
| POSIX | `worker/platform_posix.c` | `stdin`/`stdout` decimal lines; `CLOCK_MONOTONIC` | Host OTP controller owns WAL (`plat_wal_*` unused) |
| DST | `worker/platform_dst.c` | In-memory frame handoff; virtual monotonic clock | In-memory disk buffer + pending buffer with crash/torn-tail injection |
| Solo5 | `worker/platform_solo5.c` | Raw Ethernet frames (`0x88b5`) via `solo5_net_*` | Host owns WAL; `plat_wal_sync` returns `-1` (Solo5 block has no flush guarantee) |

## Deterministic Simulation Testing (`worker/platform_dst.c`)

`checks/check-dst.sh` compiles `worker/platform_dst.c` together with the real v1 worker (`worker_app.c` + `kernel.c`), v2 worker (`worker_app_v2`), and generated `rollout.h`, then executes **2,000 deterministic schedules × 64 steps** (`128,000` simulated operations).

```sh
sh checks/check-dst.sh
```

Supported CLI flags on the compiled `dst` binary:

| Flag | Default | Behavior |
| --- | --- | --- |
| `--seed N` | `1` | Starting 64-bit SplitMix64 seed |
| `--runs N` | `2000` | Number of consecutive seeds (`seed .. seed + runs - 1`) |
| `--replay-seed N` | off | Run exactly 1 schedule with seed `N` to reproduce a failure |
| `--selftest-fault` | off | Disables WAL sync to prove the harness catches durability loss |
| `--digest` | off | Also print an FNV-1a digest of the active and candidate replies (`worker/platform_dst.c:294-295`). `checks/check-dst.sh:21-26` compares it with the pinned `checks/golden/dst.digest` |

Every step injects seeded faults (`shadow_exit`, `timeout`, `divergence`, `power_loss_before_sync`, `crash_after_ack`, `torn_tail`) and asserts eleven invariants (`worker/platform_dst.c:213-275`): `promotion_threshold`, `promotion_evidence`, `shadow_abort`, `acknowledged_record_count`, `persisted_worker`, `persisted_version`, `acknowledged_history`, `recovered_state`, `retry_receipt`, `command_id_conflict`, and `torn_tail_refusal`.

Running the fault self-test proves the detector fires immediately with a replayable JSON witness:

```sh
./dst --replay-seed 19 --selftest-fault
```

```json
{"seed":19,"step":0,"fault_injected":"disabled_sync","invariant_violated":"acknowledged_record_count"}
```

## Freestanding Solo5 unikernel (`worker/platform_solo5.c`)

The Solo5 backend links the identical `worker_app.c` and `kernel.c` with zero libc against the Solo5 hypercall ABI (`worker/vendor/solo5/solo5.h`). Network frames use experimental EtherType `0x88b5` with big-endian signed 64-bit fields:

| Byte offset | Length | Meaning |
| --- | --- | --- |
| `0..5` | 6 bytes | Destination MAC (must match acquired `service` interface MAC) |
| `6..11` | 6 bytes | Source MAC (saved as reply peer) |
| `12..13` | 2 bytes | EtherType `0x88b5` |
| `14` | 1 byte | Frame kind: `1 = LEDGER_REQUEST`, `2 = LEDGER_RESPONSE`, `3 = LEDGER_STOP` |
| `15..` | `8 * F` bytes | Big-endian signed 64-bit payload (`F = ABI_IN_WORDS` request, `ABI_OUT_WORDS` response; `worker/platform_solo5.c:70-80`) |

> Notice the honest durability stance in `worker/platform_solo5.c`: Solo5's block ABI exposes whole-block read/write without a power-loss flush primitive. Even when built with `-DLEDGER_SOLO5_BLOCK`, `plat_wal_sync` performs readback verification and still returns `-1` so a worker never lies about crash durability.

Cross-platform verification splits cleanly:

* **Every platform (`aarch64-darwin`, `x86_64-linux`, `aarch64-linux`):** `checks/check-solo5.sh` compiles `worker_app.c` and `platform_solo5.c` with `-std=c99 -Wall -Wextra -Werror` against `checks/solo5-mock.c`, driving request, response, stop, and block-readback paths in user space.
* **Linux with `solo5` in nixpkgs:** `nix build --offline .#ledger-solo5` cross-compiles freestanding `result/share/ledger.hvt` (hardware virtualization tender) and `result/share/ledger.spt` (sandboxed process tender) with `worker/solo5-manifest.json` and launcher `result/bin/solo5-run`.
