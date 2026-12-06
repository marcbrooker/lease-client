# Refinement: the Rust core implements the Veil client

Status: 2026-11-27. Covers the whole core: acquisition, heartbeat and
release. Builds against the current model, including late fenced writes
(`docs/veil-model.md`).

## What is proved

`LockRefinement.step_sim`
([`verification/refinement/LockRefinement/Simulation.lean`](../verification/refinement/LockRefinement/Simulation.lean))
is stated for every state, event, time and nonce of the Rust core:

```lean
theorem step_sim (hg : Good th cfg) (hR : R rs (view s c)) (hE : E c ev (view s c))
    (hnow : s.now = now.val) (hn : s.nonceCtr = nonce.val) (hn1 : 1 ≤ nonce.val) :
    LockCore.step cfg c rs ev now nonce ⦃ res => Sim th c s res ⦄
```

Both sides are generated, not transcribed:

- `LockCore.step` is the Aeneas translation of `crates/lock-core/src/lib.rs`.
- The Veil side is the transition relation Veil generates for each action
  (`A.ext.tr`) of `verification/veil/LockClient/Protocol.lean`, the same
  model the model checker runs.

`step_sim` says that the core step returns without panicking, and that its
result is matched by zero, one or two actions of client `c` in the model. The
model state afterwards is related to the new core state by `R`, and the
model client has sent what the core's command asks for (`CmdR`): for a
write, its expected version, fence, nonce and send time, and whether it
releases the record (the `released` flag is set exactly for the model's
release writes; issue #4).

`is_valid_sim` links the core's lease check to the model's `valid` predicate,
which the `mutual_exclusion` property (P1) is stated over.

The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`, and
no `sorry`.

### How the steps correspond

| Core state | Event | Model actions |
|---|---|---|
| Idle | Acquire | startAcquire (or nothing, past the deadline) |
| Reading | ReadDone, the attempt's pending write | recvAcquireRead (becomes holder) |
| Reading | ReadDone, other | recvAcquireRead, then sendAcquire, giveUp or nothing |
| Reading / Resolving | ReadFailed | retryRead, or giveUp |
| Waiting | Wake | sendAcquire, giveUp or poll |
| Writing | CasOk | recvAcquire |
| Writing | CasConflict, own write | recvAcquire |
| Writing | CasConflict, other | recvAcquire, then sendAcquire, giveUp or nothing |
| Writing | CasUnknown | acquireTimeout, or giveUp |
| Resolving | ReadDone, own write | recvAcquireResolve |
| Resolving | ReadDone, other | recvAcquireResolve, then sendAcquire, giveUp or nothing |
| Holding | Renew | sendHeartbeat |
| Holding | Release | sendRelease |
| Renewing | CasOk, or CasConflict with own write | recvHeartbeat, then sendRelease if a release is pending |
| Renewing | CasConflict, a record of this session that no tracked write produced | recvHeartbeat (untracked: keep the lease start), then sendRelease if a release is pending |
| Renewing | CasConflict, other (Lost) | recvHeartbeat |
| Renewing | CasUnknown | heartbeatTimeout, or crash (lease run out: `Expired`, or `NotReleased` with a release pending) |
| Renewing / RenewResolving | Release | nothing (the request is remembered) |
| RenewResolving | ReadDone | recvHeartbeatResolve (landed, not landed, untracked, or lost), then sendRelease if a release is pending |
| RenewResolving | ReadFailed | retryRead, or crash (lease run out, as above) |
| Releasing | any write outcome | finishRelease |
| any | ignored event | nothing |

"Then sendAcquire, giveUp or nothing" is the waiter's decision, proved once
as `decide_sim`.

### Mutation checks

Two one-line Rust mutations each make a proof fail:

- **Forgetting a timed-out write.** In `Resolving`, the mutant forgets the
  timed-out request instead of tracking it as `pending`. The core-only
  Aeneas proofs still pass, because they constrain each step's shape but not
  what the core remembers. `step_sim` fails at the `Resolving` case.
- **Dating a renewed lease from the response.** After a successful heartbeat
  the mutant starts the lease at `now`. The core-only proof (P7) fails, and
  so does the refinement build that depends on it.

### Whole runs

`LockRefinement/Runs.lean` lifts `step_sim` to runs. `Run th cfg c` is a
joint system whose states pair a core state with a Veil state. Client `c`
is the Rust core, and the Veil model plays everything else. It has four
moves:

- `init`: a fresh `Idle` core with an initial model state.
- `env`: any model action that is not one of client `c`'s own. That covers
  the store answering or applying a late write, the SDK's retry, `tick`,
  fenced writes (the application issues those, not the core), and every
  action of every other client.
- `core`: `step` on an event the model's response slots agree with (`E`),
  at the model's time and with its next nonce. The model follows with
  client `c`'s actions.
- `restart`: the process dies and starts again with a fresh core, and the
  model takes `crash`, which parks any in-flight write as one that can
  still land.

The theorems:

- `env_same` is the frame lemma: no environment action changes any field
  of `c` that `R` reads. Store responses change only response contents,
  and move a slot from in flight to answered.
- `next_split`: every action of the model Veil assembles
  (`relationalTransitionSystem`, all 23 labels) is one of `c`'s or an
  environment action, so `env` leaves nothing out.
- `run_core`: from any point of a run, a core step on such an event
  succeeds, and the model can follow it, so the run continues.
  `run_restart`: a restart is always possible.
- `run_R` and `run_reachable`: every state of every run is related by `R`,
  and its model state is reachable in Veil's assembled transition system.
- `run_is_valid`: on a run, the core's `is_valid` implies the model's
  `valid` in a reachable state, the predicate P1 is stated over.

Together these say that every run of the core, in any environment the
model allows, is matched step by step by a run of the model. A check that
the frame lemma's proof constrains something: adding the response bit
`rsOk` to what the environment must preserve makes it fail, at exactly
`storeApply` and `sdkRetry`.

### Several cores in one run

`LockRefinement/MultiRuns.lean` puts a Rust core at every client in a set
`Cores`, each with its own configuration (`MultiRun`). A core's step is
followed by its client's own model actions, and the model may take any
action that is no core's own. To any other core, a core's model actions are
actions of another client, which `Run` already allows as environment steps.
So every core of a `MultiRun` is on a `Run` of its own (`multiRun_run`),
and every run theorem applies to all of them at once: each core stays
related to its client, its lease check implies the model's `valid`
(`multiRun_is_valid`), every model state is reachable
(`multiRun_reachable`), and P2, P3 and P4 hold throughout
(`multiRun_fencing`, `multiRun_owner_only`).

### P1 and P5 along every run, trusting cvc5

P1 and P5 are proved at every size on a separate module, `LockP1`, with
cvc5's answers trusted (`docs/veil-model.md`). Lean cannot import that
result as a theorem about `LockProtocol`'s transition system, which the
refinement uses, so `LockRefinement/Trusted.lean` states it as an axiom:
`p1_p5_invariant` says the two invariant clauses, `mutex` (guarded by the
settings the core uses) and `spurious_loss` (guarded by
`checkWriterOnConflict`), hold in every reachable state of `Sys`. It trusts
cvc5, and that the two modules, elaborated from the same text by
`scripts/veil_spec.py`, have the same transition system.

- `run_mutex`: if the core judges its lease valid at the model's time, no
  other client of the model holds a lease it judges valid.
- `multiRun_mutex`: two cores of a multi-core run that both judge their
  leases valid at the same time are the same core.
- `run_no_spurious_loss` and `multiRun_no_spurious_loss`: P5 along runs.
- `drun_mutex` and `drun_no_spurious_loss`: P1 and P5 with cancellation
  (`Cancel.lean`).

The axiom audit shows `p1_p5_invariant` in these six theorems and no
others, and `scripts/check-refinement.sh` fails if any other theorem comes
to depend on it.

### Fencing along every run

`LockRefinement/Invariants.lean` adds the fencing properties to those runs.
`Models.LockClient.Spec`, the module the refinement imports, carries an
inductive invariant for P2, P3 and P4 (`scripts/veil_spec.py`). Veil proves
each of its verification conditions with cvc5, reconstructs the proof as a
Lean term (`veil.smt.trust false`), and adds it as a theorem named after
the action and clause.

- `reachable_inv`: the invariant holds in every reachable state of Veil's
  assembled transition system. It is proved by induction on reachability.
  Each step case is closed by the generated theorems for that action, read
  as statements about its transition relation (`vc_tr`). The initial case
  evaluates each clause on the one initial state.
- `reachable_fencing`: so in every reachable state the store's fence has
  never gone down (P2) and no fenced write has committed with a smaller
  fence than an earlier one (P3).
- `run_fencing`: so every model state along every run of the Rust core
  satisfies P2 and P3, given `fencedLocksRow` (A6, a fenced write's
  transaction writes the lock row).
- `reachable_owner_only` and `run_owner_only`: the same for P4, that a
  heartbeat or release write the store would apply is by the client the
  store names, at its fence.

All of this is kernel-checked with Lean's standard axioms only.

## What refinement found in the model

Lining the two up showed three places where the Veil model did something the
Rust core cannot do, or did not model something it does. The model is now
changed to match, and all nine model checks were rerun (`docs/veil-model.md`).

1. **The model recognised writes the client could not know about.** The old
   model counted a conflicting record as the client's own write whenever it
   named the client with the expected fence. It then dated the lease from that
   write's send time, read straight from the record. A real client only knows
   the send times of requests it still tracks (`cur` and one `pending`). A
   write from an attempt it gave up on, or from before a crash, is not one of
   them. The model now stores the writer's nonce, as the record does. A client
   recognises a write only if the nonce is one it tracks, exactly as the
   core's `own_write` does.
2. **The model kept the wait timer across a failed write.** The core restarts
   it from the conflict response. Restarting is conservative, and the model now
   does the same.
3. **The model had no read retry.** The core re-sends a failed read. The model
   now has `retryRead`.

Change 1 has a consequence for the protocol, recorded as a narrower P5 in
`docs/spec.md`. A write the client no longer tracks can still land and name
the client. An acquiring client then sees a record it does not recognise,
waits out one lease, and takes the lock from itself. That is safe but costs
one lease. The model's `no_spurious_loss` property covers writes an acquiring
client still tracks. A holder recognises any record that names its session,
whether a heartbeat's conflict or a resolving read shows it, so its side of
the property is not narrowed.

## What is assumed, not proved

These are the hypotheses of `step_sim`. Each is an obligation on something
outside the core.

- **`E`: the event is what the store returned.** For a read or a conflict,
  the model's response slot holds the record the core receives, with absent
  records as version 0, released. This is the adapter's obligation (the
  DynamoDB and DSQL adapters, P10 encoding). Records the protocol writes have
  version at least 1. A conflict also needs the model's write to have
  failed its condition. The DSQL adapter decides between `Conflict` and
  `Unknown`, after a write that did not apply, with
  `lock_core::condition_holds`, which is proved to be false exactly when the
  re-read record is not at the expected version (`condition_holds_spec`).
  The DynamoDB adapter applies the same test to the record DynamoDB returns
  with a failed condition, and reports `Unknown` if that record satisfies
  the condition after all. Reading the record and classifying the error are
  tested, not proved.
- **Clock.** The core's `now` equals the model's real time. The hold window
  is proved to satisfy spec 3.2's inequality, millisecond rounding included
  (`hold_window_spec`), and to be below the lease (`holdSafe_lt_lease`), the
  model's `holdMax < waitMin`. The real-time argument behind it is proved
  for drifting clocks read in whole milliseconds
  (`holder_acts_before_takeover`, spec 3.2). That the model's single
  discrete clock is a sound abstraction of those clocks is argued, not
  proved.
- **Nonces.** The driver passes the model's next nonce, which is fresh and
  non-zero. In a real deployment, nonces are random and unique (A9), and that
  maps injectively onto the model's counter.
- **`Good`.** Every design flag on, `waitMin = lease`, `holdMax = hold` (for
  `is_valid_sim`), and the model's version bound above any `u64`.

The simulation's model monitor (`docs/simulation.md`, "The model monitor")
tests the first three on real driver code: it replays simulated runs
through the model's executable transitions and checks `E` before, and `R`
and `CmdR` after, every core step, with nonces renamed onto the model's
counter. That is a test of the hypotheses, not a proof of them.

## What is not covered yet

- **Which instance the properties were checked on.** The runs are runs of
  the model with clients as `u64` and any theory meeting `Good`. Time is
  bounded by the theory's `maxTime`, which is arbitrary. P2, P3 and P4
  carry over to these runs as theorems (`run_fencing`, `run_owner_only`).
  P1 and P5 are proved at every size (`docs/veil-model.md`), but on a
  separate module and trusting cvc5, so they carry over only through the
  axiom `p1_p5_invariant` (`LockRefinement/Trusted.lean`): `run_mutex`,
  `multiRun_mutex`, `run_no_spurious_loss`, `multiRun_no_spurious_loss`.
- **Environments the model cannot produce.** A run's environment is the
  model's, which keeps one timed-out write per client. A real network can
  deliver an older timed-out write after a newer one also timed out; the
  model monitor sees this in 22 of 600 simulated runs. The run theorems say
  nothing about such runs (`docs/veil-model.md`, "Limits").
- **The protocol properties.** P2, P3 and P4 are proved for all sizes and along
  every run of the core. P1 and P5 are proved for all sizes, trusting
  cvc5, on a separate module (`docs/veil-model.md`). The chain to the Rust
  code is therefore: proved refinement, fencing and P4; an SMT-checked
  invariant for mutual exclusion and P5, joined to the run theorems by an
  audited axiom; and the assumptions above.

## Running it

```sh
./scripts/setup-joint-workspace.sh   # once; needs verification/aeneas built
./scripts/check-refinement.sh        # ~7 min cold (Spec elaboration and the invariant's proofs), ~1 min warm
```

The joint workspace is `target/veil`. It is the copy-on-write Veil workspace
plus Aeneas 5a392f4 and its dependencies, which pin the same batteries, aesop,
ProofWidgets and Qq commits as Veil. The Veil model is imported as
`Models.LockClient.Spec`, which `scripts/veil_spec.py` derives from
`Protocol.lean`: everything up to `#gen_spec`, without the model checks,
the state constraints (which prune the model checker's search and are not
part of the transition system) and the safety properties not yet proved,
and with the assumption `fencedLocksRow` and the P2/P3 invariant.

## Files

- `LockRefinement/Veil.lean`: one lemma per Veil client action (`*_sim`).
  Each says the action is enabled and gives the client's fields afterwards,
  proved against Veil's generated transition at its canonical field
  representation.
- `LockRefinement/Relation.lean`: `R`, `E`, `CmdR`, `Good`, `Sim`, and exact
  versions of the core's `observe` and `own_write`.
- `LockRefinement/Simulation.lean`: `decide_sim`, the own-write
  correspondence (`own_case`, `lost_case`), `held_sim` for a heartbeat that
  resolves with a release pending, one lemma per core state, `step_sim`, and
  `is_valid_sim`.
- `LockRefinement/Runs.lean`: the joint system `Run`, the frame lemma
  `env_same`, `next_split`, and the run theorems (`run_core`, `run_restart`,
  `run_R`, `run_reachable`, `run_is_valid`).
- `LockRefinement/Invariants.lean`: `vc_tr`, `reachable_inv`,
  `reachable_fencing`, `run_fencing`, `reachable_owner_only` and
  `run_owner_only`.
- `LockRefinement/Trusted.lean`: the axiom `p1_p5_invariant` and `run_mutex`,
  `multiRun_mutex`, `run_no_spurious_loss`, `multiRun_no_spurious_loss`.
- `LockRefinement/MultiRuns.lean`: `MultiRun`, a run with a core at every
  client in a set, and `multiRun_run`, `multiRun_R`, `multiRun_reachable`,
  `multiRun_fencing`, `multiRun_owner_only`, `multiRun_is_valid`.
- `LockRefinement/Audit.lean`: axiom audit.

### From the adapters' `cas` to `E`

`LockRefinement/Adapter.lean` connects the store adapters to the event
hypothesis the run theorems assume. Both adapters decide a `cas` outcome
with `lock_core::cas_outcome` (docs/spec.md 1.4). `casEvent` is the event
the driver hands the core for each verdict: `CasOk`, `CasConflict` with the
record read back, `CasUnknown`, or none for `Fatal`, since the driver then
ends the session, which `Run.restart` already covers.

`cas_outcome_E` shows that this event satisfies `E c ev v`, given `Honest c
v write back`:

- the model's write has been answered;
- an "applied" answer means the model's write applied (`rsOk = true`);
- a "not applied" answer, certain or not, means it did not (`rsOk = false`).
  For an uncertain one whose write landed anyway (a DSQL error after commit,
  a retried DynamoDB request), that is the model's `sdkRetry` response;
- a record read back is the response slot's record (`RecR`).

`Honest` is not proved: it is the statement, in the model's terms, of A5
and of each adapter's error mapping, which the answer-sequence tests check.
`E` itself does not mention the write's condition, so the condition check in
`cas_outcome` is not what this lemma needs. That check keeps `Honest`
satisfiable. The two model actions that answer a write with `rsOk = false`,
`storeApply` and `sdkRetry`, take the response's record from the store at
that moment, when its version is not the expected one. So an adapter that
reported `Conflict` with a record satisfying the condition could not be
honest. (This is read off the two actions, not proved as an invariant.)

### Cancellation

`LockRefinement/Cancel.lean` makes the driver's await points explicit.
`DRun` is `Run` with a driver that is either `ready` (between awaits) or
`awaiting` (a store call or timer outstanding), and that can be cancelled in
either: the caller drops `acquire`, the `Lease` is dropped, or the future is
never polled again. A cancel is the model's `crash`, which parks a request in
flight as one that may land later or never.

- `drun_run`: every driver run is a `Run`, with each cancel a restart.
- `drun_cancel`: a cancel is possible at every point.
- `drun_R`, `drun_reachable`, and (trusting cvc5) `drun_mutex` and
  `drun_no_spurious_loss`: the relation, reachability, P1 and P5 hold with
  cancels at any await, after any number of cancelled sessions.

A future that is never polled again is a driver left `awaiting` while the
environment moves on, which `env` allows, so starvation is covered too.

What the lemma rests on, and is argued rather than proved, since the driver
is not translated: the driver keeps no protocol state outside the core state
across an await; dropping its future sends nothing new; and `acquire`
discarding a lease that ran out before the caller polled it (to return
`None`, or to acquire again while `wait` remains, issue #1) is a cancel of a
`Holding` core. Futurelock (a wait on a resource an unpolled
future holds) is outside the model; `scripts/audit-awaits.py` checks that
every such wait in the client is bounded or waits only on a spawned task.
