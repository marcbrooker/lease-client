# Simulation testing with turmoil

Source: [`crates/lock-sim`](../crates/lock-sim). Run:

```sh
cargo test -p lock-sim --release                          # 16 seeds per scenario, ~5 s
LOCK_SIM_SEEDS=200 cargo test -p lock-sim --release       # ~45 s
LOCK_SIM_SEED=1 cargo test -p lock-sim --release nominal  # replay one seed
```

A seed replays exactly, in any process. A single-seed replay checks the
safety properties for that seed and prints the counters, but does not
require the coverage events (an acquisition resolved by writer nonce, a P1
violation in a broken scenario) that only a campaign of seeds must show.

These commands run the property oracles only. The model monitor, which
replays runs through the Veil model, is a separate, opt-in test suite with
its own setup ("The model monitor", below):

```sh
scripts/build-veil-oracle.sh                                     # after any change to Protocol.lean
cargo test -p lock-sim --release --test monitor -- --ignored     # 16 seeds per scenario, ~90 s
```

## Why

The proofs stop at the sans-IO core. Everything around it is unverified: the
async driver, timeouts, the mapping of network failures to `Unknown`, the
heartbeat task, and the computation of the hold window. The simulation runs
that real code, unchanged, against a simulated network, and checks it two
ways:

- **Property oracles** check P1, P2, P3 and P9 on each run, on runs much
  longer and wider than the model checker can explore.
- **The model monitor** checks that each run is one the Veil model allows,
  step by step, with the refinement relation checked around every core
  step. That tests the hypotheses the refinement theorem makes about the
  driver and the store, on real driver code.

## Setup

[turmoil](https://github.com/tokio-rs/turmoil) runs every host in one
process on simulated time, with a simulated TCP network.

- **The store host** serves a linearizable in-memory store over TCP. It
  applies each request when it arrives, then replies. If the link fails
  after a request arrives but before the reply does, the write has landed
  but the client sees a timeout. The driver reports that as `Unknown`, which
  is the ambiguity the protocol exists to handle.
- **Three client hosts** each run a real `LockClient` with its own clock rate
  error within the configured 1% bound ρ: a third run at −ρ, a third at +ρ,
  and a third at a random rate inside it. Each client repeatedly:
  - acquires the lock with a 3 s deadline;
  - holds it for a random time up to 3 s, checking `is_valid` every 20 ms;
  - acts after a successful check, on 30% of acts after a pause of up to the
    bound δ (half of those exactly δ), which A3 allows;
  - sends a fenced write on 20% of its acts;
  - then releases the lock (70%) or abandons it (30%).
- **Faults** come from turmoil and from a seeded schedule:
  - message latency between 1 and 30 ms;
  - random link failures, at rate 0.002 per message;
  - every 250 ms, a chance that a client is partitioned from the store,
    repaired, or crashed and restarted (turmoil's `bounce` restarts it with a
    fresh core);
  - a holder sometimes loses its own link for 0.3–2 s while it keeps running
    and acting on its lease;
  - the store holds 3% of conditional and fenced writes for 150 ms to 3 s,
    longer than the client's timeout, and only then applies them. The client
    has already reported the write `Unknown` and may have sent others, been
    taken over, or crashed: the late-landing write the protocol is built
    around (spec 3.4, P5 to P7).

Each run lasts 60 s of simulated time. The long-pause and fast-clock
scenarios, and every fourth seed of the others, use one configuration:
lease 1 s, heartbeat every 200 ms, request timeout 100 ms, pause bound
100 ms, clock bound 1%, latency up to 30 ms. The other seeds draw their
own (`lock_sim::timing`): lease 0.3–3 s, clock bound 0, 0.1, 1 or 5%, pause
bound up to a fifth of the lease, request timeout 20–200 ms, and a
heartbeat period between an eighth and a half of the hold window. All
clients share the lease (A2), but one heartbeats, and so polls as a
waiter, up to fifty times as often as the others. Half of these runs have
at most 2 ms of latency. `print_timing` in `tests/replay.rs` shows a seed's
configuration.

## The oracle

- **P2.** Every applied conditional write is checked at the store. The fence
  never decreases, and every acquisition gets a fence above all earlier
  ones.
- **P3.** Every fenced write the store applies has a fence no smaller than
  the last one applied. The store applies it only if the lock record names
  that session.
- **P1, by validity interval.** Every lease reports each state change
  through a test-hook observer, with the real (simulated) time until which
  its `is_valid` is true. The oracle turns those reports into intervals per
  session. Each interval counts until its actions can no longer take effect:
  its end plus the pause bound δ (A3), or the moment the client releases if
  that is sooner. A violation is any overlap between two sessions'
  intervals. This checks P1 as the spec states it, at every instant, not
  only when a client happens to act.
- **P1, by sampled acts.** Every act is logged with the simulated real time
  and the session's fence. A violation is an act by an older session after
  a newer session has acted. This is the oracle that sees a broken A3: a
  pause between check and act does not change any validity interval.
- **Liveness** (`Liveness` in `src/lib.rs`; issues #14, #20). Every step of
  each client is checked on its own clock. A failed read is retried within
  one answer and one heartbeat period of being sent (`retry_delay_spec`).
  A session ended `Expired` or `NotReleased` by a failed read after its hold
  window sent that read no more than two answers before the window ended:
  a failure seen earlier is retried in time to be answered before the end
  (`retry_at_spec`, `store_back_seen`). The nominal scenario must check both
  (about 200,000 retries and 1,000 such sessions over 200 seeds), and
  `scripts/sim_mutants.py` brings back each of the two bugs to show the
  checks catch them.
- **Transition coverage (non-vacuity).** Every step of the core is reported
  through a test-hook observer and counted by transition
  (`State + Event -> State / Command`). A campaign of 100 seeds or more must
  exercise 15 listed transitions (`REQUIRED` in `tests/sim.rs`): the
  resolution of an `Unknown` write by a read or a late poll, a heartbeat
  conflicting with its own late write, unresolved heartbeats ending in
  `Expired`, release during a heartbeat (including `NotReleased`), and a
  release with an unknown outcome. `LOCK_SIM_TRANSITIONS=1` prints the
  counts. A change that stops the simulation reaching one of these paths
  fails the test, instead of letting it pass vacuously.
- **Ambiguity really happened (non-vacuity).** The store records the writer
  nonce of every write it applies. The client records a nonce only when the
  write's `OK` actually arrives. A write the store applied but the client
  never heard back about is the case the protocol exists for. The nominal
  scenario requires at least one such write. It also requires at least one
  acquisition the client completed from an unacknowledged write: a later
  read or conflict showed the record, and the core recognised its own writer
  nonce (spec 3.4). The broader count of `Unknown` outcomes is kept as a
  separate metric. It also includes requests that never reached the store,
  so on its own it would not show the late-write path was exercised.

## Scenarios and results (200 seeds each)

| Scenario | Breaks | Expected | Result |
|---|---|---|---|
| Nominal | nothing | P1, P2, P3 hold | 5,490 acquisitions and 19,725 fenced writes, with no violation. Ambiguity was exercised: 1,471 writes were applied by the store but never acknowledged, and 53 acquisitions completed by recognising such a write by its writer nonce |
| Long pauses | A3: a client stalls 1–3 s between its check and its act, with heartbeats stopped | P1 fails, P2 and P3 hold | 1,029 P1 violations by acts, none by validity interval; 286 stale fenced writes rejected; no P2 or P3 violation |
| Fast clock | A1: one client's clock runs 90% fast | P1 fails, P2 and P3 hold | 759 P1 violations by acts and 758 overlapping validity intervals; no P2 or P3 violation |
| Crashes | nothing: holders crash or abandon, no other faults, waiters keep trying | P9 | someone acquires within the seed's P9 bound (1.42 s for the fixed configuration) after each of 1,299 holder crashes; P1 to P3 hold |

These totals are the same on every run of the same commit.

The two broken scenarios are the simulation's non-vacuity check, and they
reproduce the main point of the design. Mutual exclusion by timing fails
when its timing assumptions fail. Fenced writes stay ordered regardless.

A fourth test runs one seed twice in one process and requires the same acts
at the same simulated times. `tests/replay.rs` runs sixteen seeds across the
three scenarios, each in two fresh processes, and requires identical
complete reports.

Two things used to make runs differ between processes, though not within
one. The clients drew nonces from the thread RNG; they now come from the
run's seed (`LockClient::with_nonce_seed`, behind the simulation-only
test hooks, `cfg(distributed_lock_test_hooks)`), with a fresh seed for each client restart so a
restarted client never reuses its old nonces. And tokio's `select!` picks
among ready branches at random from a per-process seed; the holder task's
two `select!`s are now `biased`. Before these changes the replay test
failed on every run.

### Mutation checks

`python3 scripts/sim_mutants.py` runs the standing mutants (about 10
minutes). Each is a one-line change that a particular oracle must catch: a
hold window 20 ms too large (P1 by interval), the resolving read dating a
lease from its response (P1, P7), `own_write` never matching (transition
coverage), waiters not polling (P9), and the store applying every write on
time (transition coverage). Two more must be caught by the model monitor
(below), which needs its oracle built first. The script fails if any
mutant survives. It
applies the mutants in a git worktree under `target/mutants` (HEAD plus
local changes, or HEAD alone with `--committed`), with its own build
directory, so it never edits the checkout, a killed run leaves nothing
behind, and it does not contend with other builds. One run at a time may
use it. The two tables below come from one-off runs of more mutants on
2026-11-24 and 25, before the driver began pacing its read retries. That
change shifted every run's timing, so the seed numbers in them would differ
now; the standing mutants above are rerun against the current code.

The non-vacuity check is itself tested. With own-write recognition disabled
in the core (`own_write` always returning `None`), the nominal scenario
fails because no acquisition is resolved by writer nonce. P1 to P3 still
hold in that case, because the client becomes more conservative, not less
safe.

Late-landing writes matter. Over 200 seeds, 141 held-back conditional writes
still applied and 2,718 found the record moved on; 496 late fenced writes
applied and 81 were rejected. The nominal test requires each of the four to
happen. Three core mutations that misdate a lease after an `Unknown` write
were run with late writes on and off:

| Mutation | Late writes on | Late writes off |
|---|---|---|
| A poll that finds the pending write dates the lease from the response | caught at seed 474 of 1,000 (missed in 200) | missed |
| The resolving read dates the lease from the response | caught at seed 88 | caught at seed 76 |
| A landed pending write dates the lease from the newest request | missed | missed |

The first is the path fixed for unveil acquire-unknown-resolution-bug1; only
late writes reach it, and with randomised timing it takes 1,000 seeds to
catch. (With the fixed configuration on every seed it was caught at seed
138.) The third is caught by neither: it misdates the lease
only if the earlier write lands between the resolving read and the arrival
of the next request, a window of tens of milliseconds. The lease then
starts at the newer request's send time, which is at most one network
latency after the earlier write actually landed, and waiters time their
wait from when they read that write. So it is not unsafe in the simulation,
though it breaks P7 as specified; the Aeneas proof of P7 rules it out, and
the model monitor catches it (`pending-from-latest`, below).

The P9 oracle catches the bug fixed for unveil acquire-unknown-resolution-bug5:
with waiters polling only once per lease, a takeover after a holder crash
takes 1.92 s at seed 153, over that seed's bound (`no-poll` in
`sim_mutants.py`). This is now also proved: `step_sleep_polls` and
`waiting_wake_polls` for the core's steps, and `config_spec` for the poll
interval the core is configured with. `no-poll` sets that interval to the
lease in `lock_core::config`, and it fails `config_spec` as well as the
simulation (`config-poll` in `scripts/proof_mutants.py`). What is left to
the simulation is the driver: converting the heartbeat period to
milliseconds, and delivering wake-ups on time.

The proofs are also checked against the opposite mutant, a core whose
`wake_at` returns the lease's end (`wake-at-lease-end`): `wake_at_spec`
fails. Checked once by hand, with that lemma cut back to the deadline bound
alone, `decide_sleep_spec` (on which `step_sleep_polls` rests) is left with
the goal `w ≤ now + poll`.

A driver bug the proofs cannot see is caught. With the hold window set too
large, the nominal scenario (200 seeds) reports P1 violations. Each oracle
was run on its own:

| Hold window | Validity intervals | Sampled acts |
|---|---|---|
| lease + 300 ms | caught at seed 0 | caught at seed 0 |
| formula + 50 ms | caught at seed 1 | caught at seed 151 |
| formula + 20 ms | caught at seed 1 | missed |
| formula + 10 ms | caught at seed 7 | missed |
| formula + 5, 2 or 1 ms | missed | missed |

The interval oracle is the more sensitive one. Clients pause for up to δ
(often exactly δ) and many run at the clock-rate bound, so neither margin
is spare. In the randomised configurations one client polls every few
milliseconds, so it sees a holder's last heartbeat almost as soon as it
lands, and half of them have at most 2 ms of latency. What is left is a few
one-way message latencies (the heartbeat landing, the waiter's read, the
waiter's write and its reply), about 5 ms at the least. Errors smaller
than that are for the proof of the hold-window arithmetic to rule out.

## The model monitor

Source: [`crates/lock-sim/src/monitor.rs`](../crates/lock-sim/src/monitor.rs),
[`verification/monitor/Oracle.lean`](../verification/monitor/Oracle.lean).
Run:

```sh
scripts/build-veil-oracle.sh                                     # ~4 min and 2.5 GB the first time
cargo test -p lock-sim --release --test monitor -- --ignored     # 16 seeds per scenario, ~90 s
LOCK_SIM_SEEDS=200 cargo test -p lock-sim --release --test monitor -- --ignored   # ~2.5 min on 3 threads
LOCK_SIM_SEED=12 LOCK_SIM_MONITOR_VERBOSE=1 cargo test -p lock-sim --release --test monitor -- --ignored --nocapture nominal
scripts/check-monitor-relation.sh                                # R, E, CmdR against Relation.lean, ~40 s
```

The oracles above check properties. The monitor checks that a run is one
the Veil model allows, step by step: the core, the driver and the simulated
store together do only what the model's client and environment can do.

**Running it.** The tests in `tests/monitor.rs` are `#[ignore]`d, so a plain
`cargo test` (or `cargo test --workspace`) never runs them; pass
`--ignored`. They need the oracle binary, `target/veil-oracle/ModelCheckerMain`
(or the path in `LOCK_SIM_VEIL_ORACLE`), and fail with a message naming
`scripts/build-veil-oracle.sh` when it is missing, rather than skipping.
Rebuild the oracle after any change to `verification/veil/LockClient/Protocol.lean`
or `verification/monitor/Oracle.lean`. Nothing checks that the binary is
current: a stale one replays runs against the old model. The script
rebuilds the model module only when `Protocol.lean` changed, so a rerun
with nothing changed takes well under a minute.

**Where the model's transitions come from.** `scripts/build-veil-oracle.sh`
takes `Protocol.lean` up to `#gen_spec`, unchanged, and adds
`#gen_executable`, Veil's extraction of each action into executable code.
That is the code `#model_check compiled` runs. `Oracle.lean` wraps it in a
program that reads action labels on stdin, executes them on its current
state, and prints the state or says which action was not enabled. It is
linked the way `#model_check compiled` links its checker, at three clients
(`Fin 3`), with the theory the refinement assumes (`LockRefinement.Good`):
every design flag on, `waitMin` the lease and `holdMax` the hold window. It
builds in its own copy of the Veil workspace, `target/veil-monitor`.

**Tracing.** `run_with(..., RunOptions { trace: true, true_clocks: true })`
records every core step (with the local time the core was given), every
read, conditional write and fenced write as the store executes it, every
read reply that arrives, and every crash: a host bounce, a `Lease` dropped
without release, or an `acquire` that returned an error. turmoil runs on one
thread and each event is recorded under the oracle's lock when it takes
effect, so the trace is a total order consistent with causality. With
`true_clocks`, every client's clock runs at the true rate. The clients
still assume the configured bound ρ, so A1 holds with room to spare; what
changes is that every local clock is real time plus a fixed offset, which
is what the model's one clock describes. The rest of the run is the same
seeded run as without tracing.

**The replay.** One model state for the whole run, with one model client
per simulated client:

- Simulated time is the model's `tick`, one per millisecond.
- A core step of client `c` is matched by zero, one or two of `c`'s model
  actions, as in `step_sim`. The monitor checks the refinement relation
  around it: `R` between the core state and `c`'s model fields before the
  step, `E` (the event is what the model's response slots hold), and after
  the step `R` again and `CmdR` (the model sent what the command asks for, at
  the same time). It tries the action sequences the proof uses for that
  state and event (docs/refinement.md, "How the steps correspond"), and the
  step's result must match one of them. A step must also start from the
  state the client's previous step ended in.
- The store executing client `c`'s write is `storeApply c` if the model has
  that write in flight, or `applyZombie c` if the model holds it as a write
  that may still land. A read whose reply arrives is `storeRead c` at the
  moment the store executed it. Before and after each, the model's lock
  record must equal the store's.
- A crash is the model's `crash`. A new session that starts from a core that
  was not idle (a holder task that stopped on a store error) is a crash too,
  inferred late and counted.
- A fenced write the store applied is `fencedBegin` (atomic, A6), whose
  commit must carry the write's fence. That includes writes that land after
  their session ended, through an abandoned lease or a crash, while the
  record still names the session: the model allows a fenced write to arrive
  at any time (docs/veil-model.md, "Late fenced writes"). Before that change
  the monitor had to skip them. A fenced write the store rejected changed
  nothing and is skipped.
- After every event, `R` must still hold for every client: environment
  actions change none of the fields it reads (the frame lemma `env_same`).
  The model's own safety properties are evaluated on every state: P1 by its
  `valid` predicate, and P2, P3 and P5 by the ghost flags they are stated
  over (`fenceDecreased`, `resBad`, `lostWrongly`). The model checks and
  invariants establish these on the model's reachable states; here they are
  checked on runs far longer than the model checker explores, and against
  the driver, which no proof covers.

Two translations connect the run to the model. Model time is simulated time
in milliseconds; a client's local time is that minus a fixed offset per
host incarnation, checked at every step. Nonces are renamed: the model
numbers writes 1, 2, 3, ... in the order they are sent, and each random
nonce takes the model's next number when the step that sends it runs. Two
writes with the same nonce are a divergence.

The replay stops at the first event it cannot match. A *divergence* is a
step the model does not allow: a bug in the core, the driver or the
simulated store, or a broken hypothesis of the refinement. An
*outside-model* stop is environment behaviour the model's environment
cannot produce; the model state is then no longer the run's, so the replay
ends there.

**Results (200 seeds per scenario).** No divergence, and no step where more
than one model action sequence matched.

| Scenario | Runs replayed to the end | Events replayed | Core steps | Fenced writes replayed (after their session) |
|---|---|---|---|---|
| Nominal | 191 of 200 | 1,149,271 of 1,181,845 | 686,121 | 19,001 (109) |
| Crashes | 200 of 200 | 1,600,338 of 1,600,338 | 890,948 | 34,157 (22) |
| Long pauses | 187 of 200 | 537,315 of 556,380 | 312,782 | 16,972 (151) |

Every fenced write the store applied is replayed, 282 of them after their
session ended; before the model allowed late fenced writes, those had to
be skipped. The core-step counts fell by 29% (nominal) and 52% (long
pauses) when the driver began pacing its read retries (README, "Retries
and load"). In nominal seed 0, for example, the retried reads fell from
1,230 to 209 and the core steps from 2,797 to 1,781.

In no state of any replay are two leases valid by the model's `valid`
predicate, and no ghost flag of P2, P3 or P5 is ever set. Long pauses break
A3 and so P1 in the simulation's oracles, but not the client's
transitions, and the monitor accepts those runs.

The 22 early stops are one finding about the model. Each is a client
whose write timed out, then sent a second write that also timed out, after
which the first one landed. The model keeps one timed-out write per client
(a newer timeout overwrites the older zombie, as its header says), so it
cannot produce the late landing of the older one. The run is legal and the
core handles it (an acquiring client does not recognise the forgotten write
and waits a lease; a holder keeps the lock). But the model's environment is smaller than the simulation's, so
the model checks, and the refinement's run theorem, do not cover these
runs. The monitor stops there rather than guess.

**Evidence that it constrains behaviour.**

- `the_monitor_sees_a_corrupted_trace` changes one field of one event in a
  real trace and requires a divergence, for each of: a lease that starts
  1 ms late, a waiter's timer that starts 1 ms early, a read reply with a
  version the store did not return, a store that applies a write whose
  condition failed, a step from a stale copy of the core's state, and two
  writes with the same nonce. Each is caught at the event changed.
- Two code mutants in `scripts/sim_mutants.py` must be caught by the
  monitor. `read-timeout-as-absent` has the driver report a failed read as
  an absent record. P1 to P3 still hold (the waiter's write conflicts); the
  simulation notices only because the `ReadFailed` transitions it must
  cover stop happening, while the monitor sees `E` fail in seed 0.
  `pending-from-latest` dates a lease from the newest request when a
  pending write landed: the third row of the table above. The simulation
  passes with it over 200 seeds. The monitor caught it at seed 108 when
  it was added, and at seed 0 since the driver's retry pacing changed the
  runs' timing; the mutant runs 120 seeds because few seeds take that path
  (13 of 200 when it was added).

**The relations against the proof's.** `scripts/check-monitor-relation.sh`
compares the monitor's `R`, `E` and `CmdR` with the Lean definitions the
refinement proof uses. Monitored runs (8 seeds of each scenario) write
samples: evaluations of a relation in the model's terms, with the
monitor's verdict, at most 40 per relation, constructor and verdict. Beside
each, the model view is changed in one field at a time, for all 31 fields
of `View`, and each variant is a sample too.
`verification/monitor/RelationCheck.lean` evaluates `R`, `E` and `CmdR` from
`Relation.lean` on every sample in Lean's interpreter (the relations are
decidable; the file gives the instances) and fails on any disagreement. All
50,496 samples agree: 23,040 for `R` (8,460 hold), 11,520 for `E` and 15,936
for `CmdR`. The check is not vacuous: with the observation-time clause
dropped from the monitor's `R`, the `released` comparison dropped from its
record check, or the `holds` clause dropped from its `Releasing` case, 74,
78 and 40 samples disagree. The core-side values are not changed the same
way. A clause about them that the monitor lacks shows only if the runs
reach it.

**What it does not cover.**

- `R`, `E` and `CmdR` in the monitor are a transcription of the Lean
  definitions in `LockRefinement/Relation.lean`, not the proved definitions:
  the oracle is linked without the Aeneas library, which needs Mathlib. The
  transcription is tested against them, not proved equal (below). The
  transitions are Veil's own code for the model.
- Runs with clock rate error and the fast-clock scenario are not
  monitored: their clocks drift against each other, which the model's one
  clock does not describe.
- The oracle is built for three clients, the simulation's number.
- A replay that stops at an outside-model event checks only the prefix
  before it.

## Limits

- **The store is an in-memory model.** The simulation covers neither the
  DynamoDB and DSQL backends nor their error classification; the opt-in
  conformance tests cover those against the real services. A `Fatal` from
  the simulated store would show up as a client error, and the nominal test
  requires there to be none.
- **Slack hides small margin errors.** See the mutation table above: an
  error in the hold window below about 50 ms is not caught, because a
  waiter's poll rarely lands right after the holder's last heartbeat.
- **The model monitor needs true clocks.** The model has one clock, so the
  monitored runs give every client a clock at the true rate (below). The
  runs with clock rate error are checked by the oracles only.
- **Clock rate error is applied in the driver** (`with_clock_rate_error`,
  a test hook absent from published builds). turmoil gives every host the same clock.

## Cancellation

`RunOptions { cancels: true, .. }` makes clients drop `acquire` and
`release` futures at random points, as a caller's timeout does, and then
acquire again with the same owner id. Each drop is logged as a `Crash` with
`restart: false`, so the model monitor treats it as the model's `crash`
(restart with no memory, in-flight write still able to land).
`cancelling_clients_keep_p1_p2_p3` (`tests/sim.rs`) checks P1 to P3 on these
runs; `cancelling_runs_follow_the_model` (`tests/monitor.rs`, needs the Veil
oracle) replays them through the model. The cancel decisions use their own
random stream, so seeds run without `cancels` replay as before.

`scripts/audit-awaits.py` is the static side of the same question
(futurelock). It lists every wait on a lock, semaphore, channel or task
handle in the client crate and fails unless each one says why it cannot wait
forever: a timeout bounds it (`bounded`), it waits only on a spawned task
(`task`), or nothing else can hold the resource (`local`).
