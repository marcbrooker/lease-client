# Veil protocol model

Source: [`verification/veil/LockClient/Protocol.lean`](../verification/veil/LockClient/Protocol.lean).
Run: `./scripts/check-veil.sh` (about 7 minutes, 13.4 GiB peak). For other
instance sizes, see `scripts/check-veil-deep.py` and the README.
The script fails unless every check gives the result in its `-- expect:`
comment (`scripts/veil_expect.py`).

## What it covers

The model follows `docs/spec.md` section 3. It has two clients, one lock
record in a linearizable store, real time as a counter, and these faults:

- writes that time out on the client but land later ("zombies");
- unique request nonces: the record stores the nonce of the write that
  produced it, and a client recognises a write as its own only if it still
  tracks that nonce (its current request, or one earlier request whose
  outcome was Unknown), as the Rust core does;
- SDK retries of a write that already landed;
- client crashes at any point;
- fenced writes, either atomic (DynamoDB `TransactWriteItems`, or DSQL with the
  lock row in the write set) or split into snapshot and commit with no
  conflict on the lock row (DSQL write skew).

Clock-rate error and pauses are folded into two real-time constants:
`holdMax` (how long a holder may act after its lease start) and `waitMin`
(how long a waiter waits). The spec's `H` formula is what makes
`holdMax < waitMin` true in a real deployment. The integer arithmetic is
proved (`hold_window_spec`, `holdSafe_lt_lease` in the Aeneas proofs), and
so is spec 3.2's real-time argument that the inequality keeps a holder's
actions before a waiter's takeover on drifting clocks
(`holder_acts_before_takeover`). That the model's discrete time describes
those clocks is argued, not mechanised.

## Properties

| Spec | Model property |
|---|---|
| P1 mutual exclusion | `mutual_exclusion`: no two clients hold a lease they judge valid |
| P2 fence monotonicity | `fence_monotonic`: the store's fence never decreases |
| P3 fenced effects ordered | `fenced_ordered`: committed fenced writes have non-decreasing fences |
| P4 only the owner renews or releases | `owner_only`: a heartbeat or release write the store would apply is by the client the store names, at its fence |
| P5 no spurious loss | `no_spurious_loss`: a client never concludes from a `Conflict` that it lost a lock held by a write it still tracks (narrowed on 2026-11-24, see below) |

P4 (`owner_only`) says that a heartbeat or release write the store would
apply is by the client the store names, at its fence: those writes are
conditional on the version the holder last wrote. P6 and P7 appear as design flags (below). P8 belongs to
the Rust core: the Aeneas proofs show it per step (README, "What is
proved"). P9 and P10 are not modelled. The simulation tests P9, and the
Aeneas proofs show the core's part of it for one waiter
(`LockCore/Takeover.lean`).

## Results

Instance: 2 clients, time ≤ 3, version ≤ 2, at most 3 writes sent (nonces
1 to 3). That is enough for one
acquisition, an expiry and a steal, with every fault enabled. Each mutation
flips one design flag from the correct protocol. Every mutation must fail; a
mutation that passed would mean the model cannot see that mistake.

| # | Configuration | Expected | Result |
|---|---|---|---|
| 1 | Correct protocol, all faults on | no violation | no violation, 10,198,126 states (exhaustive) |
| 2 | Non-vacuity: a second session acquires | violation of `witness_no_second_session` | violated, 13 steps |
| 3 | `holdMax = waitMin` | `mutual_exclusion` | violated, 14 steps |
| 4 | Lease from response time | `mutual_exclusion` | violated, 14 steps |
| 5 | Waiter timer from read send time | `mutual_exclusion` | violated, 14 steps |
| 6 | After `Unknown`, lease from the latest request, not the writer nonce | `mutual_exclusion` | violated, 19 steps |
| 7 | SDK retries, conflict taken at face value | `no_spurious_loss` | violated, 7 steps |
| 8 | DSQL fenced transaction only reads the lock row | `fenced_ordered` | violated, 16 steps |
| 9 | Waiters steal at once (`waitMin = 0`), P1 off | no violation of P2 to P5 | no violation, 17,895,192 states (exhaustive) |

These are the results after fenced writes were allowed to arrive late
(below, 2026-11-25). Before that, runs 1 and 9 explored 7,699,926 and
13,076,382 states and run 8 failed in 18 steps; before `recvAcquireRead`
learned to recognise the attempt's own pending write (unveil
acquire-unknown-resolution-bug1), 8,258,662 and 14,965,454; before the
2026-11-24 model changes (below), 10,781,936 and 35,802,940. The other
mutations failed with the same trace lengths each time.

Run 9 shows that fencing, and P4, need no timing assumption. In run 1, fenced writes
already ignore lease validity, so a holder that pauses past its lease is
covered. Run 9 goes further and drops waiting entirely.

### The counterexamples

- **Run 6** is the subtle one. Client 0's acquire times out. A read shows it
  has not landed, so client 0 sends a second acquire. Meanwhile the first
  acquire lands, client 1 observes it and starts waiting. The second acquire
  fails against client 0's own record, and a client that dates its lease from
  that second request believes its lease started later than it did. Client 1
  steals on schedule while client 0 still judges its lease valid. The fix is
  the `writer` nonce: date the lease from the request that actually wrote the
  record.
- **Run 7** is the SDK retry from the first brainstorm. The acquire lands, the
  response is lost, the SDK retries, and the retry's condition fails against
  the client's own write. It takes 7 steps.
- **Run 8** is snapshot-isolation write skew. Client 1 snapshots the lock row
  for a fenced write, client 0 steals and commits a fenced write with fence 2,
  then client 1 commits with fence 1.

The full traces, with every state, are in
`target/veil/.unveil/logs/Models.LockClient.Protocol.traces.json` after a run.

## Late fenced writes (2026-11-25)

The simulation's model monitor (`docs/simulation.md`) found fenced writes
the model could not produce: 263 of the 70,511 the store applied over 600
monitored runs landed after their session had ended, through an abandoned
lease or a crash, with the record still naming that session. The model used
to commit a fenced write at once, and only while its client held the lock,
so P3's proof did not cover these.

`fencedBegin` is now the write arriving at the store, at any time. It no
longer requires the client to hold the lock, and it commits at the store's
fence when the record names the client and is not released. That is the
store's own check: a real fenced write passes only if the fence it carries
is the store's, and a write that fails changes nothing. The action allows
more than reality, since it does not track which fenced writes were sent,
but a larger model only makes the safety results stronger. P2 and P3 are
proved with the same invariant clauses, and P1's 95 clauses still hold;
none of them mentions fenced state. The model checks' state counts grew by
about a third, and the standard run's peak memory went from 11.6 to
13.4 GiB.

## Changes found by the refinement proof (2026-11-24)

Proving that the Rust core refines this model (`docs/refinement.md`) showed
that the model differed from anything a real client can do:

1. A client recognised any conflicting record that named it with the
   expected fence as its own write, and read that write's send time straight
   off the record. A real client knows send times only for requests it still
   tracks. The record now holds the writer's nonce, and recognition needs a
   tracked nonce.
2. A waiter kept its observation across a failed write; the core restarts the
   wait timer from the conflict response. The model now clears it on send.
3. The model had no read retry; it now has `retryRead`.

The P5 property narrowed with change 1: a write the client has forgotten can
land and name it, and an acquiring client will wait out one lease before
taking the lock back from itself. That is safe, and the model does not flag
it. A holder keeps the lock when a heartbeat conflicts with a record of its
own session that it no longer tracks (`recvHeartbeat`), as it already did
when a resolving read showed one (`recvHeartbeatResolve`).

## Limits

- Explicit-state checking of a small instance is a test, not a proof. The
  instance is small: two clients, versions up to 2, so it does not cover a
  heartbeat followed by a steal (that needs version 3). The run-6 bug also has
  a heartbeat form, which this bound excludes; the acquire form is the one
  found.
- P2, P3 and P4 are proved for every size by an inductive invariant. The
  module the refinement imports, `Models/LockClient/Spec.lean`, is derived
  from this file up to `#gen_spec` by `scripts/veil_spec.py`. It drops the
  `state_constraint`s (search pruning, not part of the transition system)
  and the safety properties other than `fence_monotonic`, `fenced_ordered`
  and `owner_only`, and adds `assumption fencedLocksRow` and 22 invariant
  clauses, listed with comments in the script. `#check_invariants` proves
  the conjunction is initial and preserved by all 23 actions, with cvc5,
  and Veil reconstructs each proof for the Lean kernel. The refinement then
  shows the invariant holds in every reachable state and along every run of
  the Rust core (`docs/refinement.md`). Without the assumption, `fencedBegin`
  breaks `no_open_snapshot`, which matches check 8.
- P1 is proved for every size by a larger inductive invariant (95 more
  clauses, `INVARIANTS_P1`), proved in Lean about the transition system the
  refinement uses (`verification/refinement`, `LockRefinement/P1/`,
  `reachable_p1`). `check-veil-invariants.py --p1` checks the same clauses
  with cvc5, trusting its answers, as a faster check while editing them. Its
  clauses are guarded by `holdMax < waitMin`,
  `stampAtSend`, `waitFromReceive` and `resolveByWriter`, the settings the
  Rust core uses. The same invariant proves P5 with five more clauses,
  guarded by `checkWriterOnConflict`: once a response shows the store no
  longer holds the client's session or a write it tracks, the store does
  not come to hold it again before the client acts on that response.
- Time is discrete and `holdMax < waitMin` is strict for that reason.
- The model's client is hand-written. `docs/refinement.md` proves the Rust
  core refines it, one step at a time and over whole runs, with a process
  restart as `crash`.
- The nonce bound means at most three writes per run, and only one earlier
  Unknown write is tracked, as in the core.
- Each client has one zombie slot: a write that times out replaces any
  older timed-out write, which then can never land. A real network can
  still deliver the older one. The simulation's model monitor sees this in
  22 of 600 monitored runs (`docs/simulation.md`). The core handles it
  safely (an acquiring client does not recognise the write and waits a
  lease; a holder keeps the lock), but no result here, model-checked or
  proved, covers those runs. Covering them needs a set of in-flight writes
  per client, which reopens about 29 of the invariant clauses.

## Toolchain

Veil commit `7277d7f05700`, Lean 4.35.0, run inside a copy-on-write clone of
the Unveil skill's Veil workspace (`target/veil`). The shared cache is never
modified.
