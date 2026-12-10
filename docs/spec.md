# Lock client: properties and assumptions

Status: 2026-11-27, matches the implementation.

This document states what the lock client promises, what it assumes about
the world, and which layer of the verification story carries each claim. It
was written before the implementation, as a fixed target for the models and
proofs, and is kept in step with them. The README's "What is proved", "What
is model-checked" and "What is tested" sections give the current results.

The design follows
[amazon-dynamodb-lock-client](https://github.com/awslabs/amazon-dynamodb-lock-client)
in spirit: leases, heartbeats, and expiry judged only by elapsed local time,
never by comparing clocks. It differs where the Java client leaves a property
unprovable or a known bug class open. Each difference is marked **(change)**.

## 1. System model

### 1.1 Participants

- **Clients.** Each client is a sequential state machine. It can crash at any
  point and restart with no memory. It can pause for an unbounded time
  (garbage collection, VM preemption, a blocked thread) unless an assumption
  below bounds the pause.
- **Lock sessions.** Each successful acquisition starts a new session. A
  session is identified by `(client_id, fence)`, which is unique because
  `fence` is unique per acquisition (see 2.2). Client ids are unique among
  the clients of a lock (A10); a client is one object in one process.
- **The store.** One table in one DynamoDB region, or one Aurora DSQL
  cluster. It holds one record per lock key.
- **The network.** Requests and responses may be delayed arbitrarily, lost, or
  duplicated by retries. A request whose response never arrives may still be
  applied later, after the client has moved on.

### 1.2 The lock record

| Field | Type | Meaning |
|---|---|---|
| `key` | string | Lock name (partition key / primary key). |
| `owner` | integer | Client id of the session that last acquired the lock: random, 1 to `i64::MAX`. |
| `fence` | integer | Version at which the current session acquired the lock. The fencing token. |
| `version` | integer | Incremented by every write. Waiters watch it to detect a live holder. **(change)** The Java client uses a random UUID. |
| `lease_ms` | integer | Lease duration the holder promises to heartbeat within. |
| `released` | bool | The holder released the lock. |
| `writer` | integer | Random nonce of the request that produced this version. **(change)** Used to resolve ambiguous outcomes (3.4). |

Integers are non-negative and at most `i64::MAX`, so they fit DSQL's
`bigint`; the codec rejects anything else (P10). There is no user payload
field.

Invariant of the encoding: `fence <= version`, and `fence == version` right
after an acquisition.

The protocol never deletes a record. **(change)** Deleting a record on
release, as the Java client can, resets `version` and breaks fence
monotonicity. A table TTL that deletes records also breaks it, so TTL
cleanup must be limited to records whose `released` flag is set and whose
last write is older than any fenced resource's retention; this is an
operational assumption (A7), not something the client can check.

### 1.3 The abstract store interface

Both backends implement one interface. Everything above it is shared.

```text
read(key)                          -> Record | Absent | Transient | Fatal
cas(key, expect: Version|Absent, new: Record)
                                   -> Ok
                                    | Conflict(current: Record | Absent)
                                    | Unknown
                                    | Fatal
fenced(guard: (key, owner, fence), ops)
                                   -> Applied | Rejected | Retry | Unknown | Fatal
```

`read` and `cas` are the `Store` trait (`crates/lock-client/src/store.rs`),
which the core's driver uses. `fenced` is called by the application, with
the `FenceGuard` a `Lease` gives it, on the backend directly
(`DynamoStore::fenced`, `DsqlStore::fenced`), since its `ops` are
backend-specific. `Transient` and `Retry` mean nothing was applied and a
retry may succeed; `Fatal` means a retry will not help (a missing table,
denied access, a record that does not decode).

- `read` is linearizable.
- `cas` applies `new` atomically if and only if the record's current version
  equals `expect` (or the record is absent and `expect` is `Absent`). It is
  linearizable. `Conflict` means the condition failed and carries the record
  as it was then; an earlier attempt of the same call may have applied the
  write, and then that record is the write itself or a later one (1.4).
  `Unknown` means the write may or may not have been applied, now or at any
  later time.
- `fenced` applies `ops` to other rows in the same store atomically with a
  check that the lock record still names the guard's owner and fence and is
  not released (`Rejected` otherwise). It is serializable with respect to
  every `cas` on the lock record.

Backend mapping:

| Interface | DynamoDB | DSQL |
|---|---|---|
| `read` | `GetItem` with `ConsistentRead=true` | `SELECT` in its own transaction |
| `cas` | `PutItem` with `ConditionExpression` on `version` (or `attribute_not_exists(key)`), `ReturnValuesOnConditionCheckFailure=ALL_OLD` | `UPDATE ... WHERE key=$1 AND version=$2` (or `INSERT ... ON CONFLICT DO NOTHING`), autocommit; 0 rows -> `Conflict` after a re-read |
| `fenced` | `TransactWriteItems` with a `ConditionCheck` on the lock item | One transaction that first **writes** the lock row (a no-op `UPDATE ... SET writer = writer` matching owner, fence and not released) and then runs the resource writes |
| `Unknown` | Any error other than a failed condition, unless the request certainly did not reach DynamoDB or certainly cannot succeed; this includes timeouts, dropped connections, server errors and throttling after the SDK's retries | A connection lost during the statement or `COMMIT`, a request the driver timed out, and the server errors described below |

DSQL serialization failures (`40001`) and DynamoDB
`TransactionCanceledException` with a `ConditionalCheckFailed` reason are
definite failures, not `Unknown`. A definite failure is reported as `Conflict`
only if the condition itself failed. If a DSQL `cas` statement fails (with
`40001` or another server error) while the re-read record still matches the
expected version, `cas` reports `Unknown`. So does a DynamoDB `PutItem`
rejected for its condition whose `ALL_OLD` record satisfies the condition.
A `Conflict` must mean the condition failed: the refinement assumes it of
every `CasConflict` (its hypothesis `E`). Both adapters make the choice
with `lock_core::condition_holds`, proved in Lean (`condition_holds_spec`).

### 1.4 What each outcome promises (the adapter contract)

One call of `cas` or `fenced` can reach the store more than once: the AWS
SDK retries a DynamoDB request on its own, and a DSQL statement can fail
after its commit. Say the call's write was **applied** if any of those
attempts took effect. Each outcome then promises:

| Call | Outcome | Promise |
|---|---|---|
| `cas` | `Ok` | applied |
| `cas` | `Conflict(r)` | the condition fails against `r`, which was the record when the call last saw it; if the write was applied, it was applied before that, so `r` is the write itself or a later record (the core recognises its own write by the writer nonce, 3.4) |
| `cas` | `Fatal` | not applied |
| `cas` | `Unknown` | nothing |
| `fenced` | `Applied` | applied |
| `fenced` | `Rejected`, `Retry`, `Fatal` | not applied |
| `fenced` | `Unknown` | nothing |

In every case a call's write is applied at most once: a `cas` retry fails
its version condition against its own write, and a DynamoDB transaction
retry carries the first attempt's `ClientRequestToken`. That token lasts 10
minutes; a retry after that is checked as a new request, which applies at
most once more only if its lock check still passes, and then the session
still holds the lock (P3). A retry whose lock check fails then is why
`Rejected` is settled like `Fatal` and `Retry` below (issue #7).

The table above is what each outcome promises; it is sound to answer
`Unknown` whenever in doubt. But `Unknown` costs the caller (below), so an
adapter must not answer it when it knows more (issue #38). `fenced` is
`Unknown` only when its writes may have been committed: on DSQL, only for a
failure of the `COMMIT` itself. Before `COMMIT` is sent nothing can have
applied, so a dropped connection there is `Retry`; a lock check that matched
no row is `Rejected`, whatever its `ROLLBACK` answers; and a statement the
client cannot send as written (the wrong number of parameters, or a
parameter of the wrong type) is `Fatal`. The DSQL contract test
(`dsql_contract.rs`, `fenced_label`) checks the one label expected for every
combination of answers, not only that the label is sound.

That is per call. A caller that calls `fenced` again after `Unknown` makes a
new call with a new token and the same fence, and the first call's request
may still be applied after the second. Both then apply, unless the writes
carry a condition of their own that the first one's effect makes fail
(issue #36).

So a definite "not applied" (`Fatal`, `Retry`, `Rejected`) needs every
attempt to be known not to have applied. On DynamoDB that holds only when the
SDK sent the request once: after a retry, an error on the last attempt says
nothing about the attempts before it, and the outcome is `Unknown` (issue
#2). The adapter settles each outcome with `lock_core::settle`, proved in
Lean (`settle_spec`; `settle_sound` shows that over any list of attempts in
which only the last answer is trusted, "not applied" means no attempt took
effect). On DSQL, a server error on an autocommit `cas` statement other than an
OCC abort (`40001`) can come after the commit, so `cas` reads the record
back; if that read fails, the outcome is `Unknown`, not the read's error.

Both adapters decide a `cas` outcome with `lock_core::cas_outcome`, from
what the write answered and what reading the record back gave, proved in
Lean (`cas_outcome_spec`, `cas_outcome_sound`): `Ok` only for an applied
write, `Conflict` only with a record that fails the condition, `Fatal` only
for a write that certainly did not apply. Each adapter still classifies its
own errors into those answers; the tests below check that part.

The tests check this contract for every combination of answers the
adapters can get, against a fake store that knows the truth:
`every_cas_outcome_keeps_its_promise` and
`every_fenced_outcome_keeps_its_promise`, in
`crates/lock-client/tests/dynamodb_faults.rs` (every sequence of one, two
and three SDK attempts, each answered normally, applied then 500, applied
then a dropped connection, throttled, 500, denied, dropped, for `cas` a
`TransactionConflictException`, or for `fenced` cancelled; each client has
its own retry quota, and each test checks that every sequence got the
attempts it lists, issue #37) and
in `crates/lock-client/src/dsql_contract.rs` (every answer to each statement:
the write and its re-read, or `BEGIN`, the lock row, the caller's statement,
`COMMIT` and `ROLLBACK`). Both reach every outcome, including `Unknown` and
`Conflict` for a write that was applied. They found issue #2, and a DSQL
`cas` that reported `Fatal` for an applied write when its re-read was
denied.

## 2. Properties

Each property names the layer that establishes it: **V** is the Veil
protocol model (`verification/veil/`: model checks, and inductive
invariants for P1, P2 and P3), **A** is the Aeneas proof of the Rust core
(`verification/aeneas/`), **K** is a proptest harness, **T** is
deterministic simulation and conformance testing against real services. The
refinement proof (`docs/refinement.md`) connects V to the Rust core.

### P1. Mutual exclusion (timing-dependent) — V, T

At any real time, at most one client believes it holds a given lock *and*
judges its lease valid. Proved at every size by an inductive invariant
whose verification conditions cvc5 checks without Lean proofs, and
model-checked on a small instance. It reaches every run of the Rust core,
one core or several, through an audited axiom stating that invariant
(`run_mutex`, `multiRun_mutex`, `docs/refinement.md`).

This holds only under assumptions A1–A4. It is the property most users think
they are getting, and the one most likely to fail in production, because A3
(bounded pauses) is routinely violated.

### P2. Fence monotonicity (unconditional) — V, T

If session S2 acquires the lock after session S1 did, then
`S2.fence > S1.fence`. The store's `fence` never decreases.

Both parts are in the model's `fence_monotonic`: no applied write lowers the
store's fence, and an applied acquisition writes a fence larger than the
store's. The store's fence after an acquisition is that session's fence, so
a later session's fence is larger than every earlier one's.

This holds with no timing assumptions, for any interleaving, crash, pause or
duplicate delivery. It needs only A5 (linearizable `cas`) and A7 (no
deletes). Proved at every size with kernel-checked proofs, and along every
run of the Rust core (`run_fencing`), as is P3.

### P3. Fenced effects are totally ordered (unconditional) — V, T

Every `fenced` operation that succeeds was issued by the session the store
named as owner when the operation took effect. The fences of successful
`fenced` operations, in commit order, are non-decreasing. Once a later session
has acquired the lock, no `fenced` operation from an earlier session
succeeds.

This is the property that gives real mutual exclusion for
resources in the same store, independent of clocks. 

### P4. Only the owner releases or renews — V

A `cas` that sets `released` or bumps `version` without changing `fence`
succeeds only when issued by the session that owns the record.

The model states it as `owner_only`: a heartbeat or release write, in
flight or delayed, that the store would apply (the store is at the version
it expects) is by the client the store names, at the store's fence. Proved
at every size with kernel-checked proofs, and along every run of the Rust
core (`run_owner_only`). Like P2 and P3, it needs no timing assumption.

### P5. No spurious loss — V, T

If a client concludes it has lost (or failed to acquire) a lock because of a
`Conflict`, the store does not, at that moment, hold a write by a request the
client still tracks. In particular a client must not discard a lock it holds
because a retried write failed its condition against the client's own earlier
write (see 3.4).

Proved at every size by an inductive invariant whose verification
conditions cvc5 checks without Lean proofs, on the same module as P1, for
clients that check the record's writer on a conflict (as the Rust core
does); model-checked on a small instance; carried to every run of the Rust
core by the same axiom as P1 (`run_no_spurious_loss`).

Narrowed on 2026-11-24 (`docs/refinement.md`). The client knows the send time
only of requests it still tracks: the current one and one earlier request
whose outcome was `Unknown`. A write from an attempt it gave up on, from
before a crash, or older than the tracked one can land and name the client.
While acquiring, the client does not recognise it, waits out one lease, and
takes the lock back from itself. That is safe but costs one lease.

A holder does recognise it. A record that names the holder's session (its
owner and fence, unreleased) can only have been written by that session, so
a heartbeat whose condition fails against such a record keeps the lock at the
record's version. The lease keeps its old start, the send time of the write
that produced the version the holder knew: the untracked write was sent after
that write, so the old start is conservative.

### P6. Ambiguous outcomes converge — V, A

After `Unknown`, the client either learns the true outcome by reading the
record (comparing `owner`, `fence` and `writer`) or keeps treating the lock
as possibly held by itself until the lease could have expired. It never
assumes an `Unknown` write failed and acts on that assumption in a way that
could violate P1–P5.

### P7. Conservative lease timing — V, A

- The holder's lease runs from the local time it **sent** the write that
  produced the current version, not from when the response arrived.
- A waiter's timer runs from the local time it **received** the read that
  showed the version, not from when it sent the read.
- When a write's outcome was resolved by a read (3.4), the lease runs from the
  send time of the request whose nonce appears in `writer`, not from the most
  recent request.

The Veil model checks that each rule is necessary: flipping any one of them
produces a P1 counterexample.

### P8. Acquire returns by its deadline — A (per step), T

`acquire(deadline)` returns `Acquired`, `NotAcquired` or `Error` no later than
`deadline + rpc_timeout` on the local clock. It never issues a request whose
timeout would end after that bound. This is a property of the sequential
core alone and does not depend on the store.

The core reads time in whole milliseconds and gives up once `now > deadline`,
so after a request fails at the deadline the client may wait until
`deadline + 1 ms` to see it pass. `rpc_timeout` must therefore be at least
1 ms; the client rejects a shorter one. Timer resolution and scheduling delay
come on top of the bound, as they do for any timeout.

The local clock is CLOCK_MONOTONIC_RAW, but the request timeout is a tokio
timer on CLOCK_MONOTONIC, which NTP slews. While the slewed clock runs slow by
a fraction ρ, a request that times out after `rpc_timeout` on the timer has
taken up to `rpc_timeout / (1 - ρ)` on the local clock, so acquire can return
up to `rpc_timeout · ρ / (1 - ρ)` after the bound. With ntpd's 500 ppm slew
limit that is 1 ms for a 2 s timeout; with chrony's default `maxslewrate` of
83,333 ppm it is 182 ms. `max_clock_rate_error_ppm` is the configured bound
on ρ (`Config`).

### P9. Holder-crash progress (bounded liveness) — A (one waiter, local time), T

If the holder crashes and a single waiter keeps trying, the waiter acquires
the lock within `lease * (1+ρ)/(1-ρ) + poll_interval + 2 * rpc_timeout` of
real time after the crash, assuming the store answers within `rpc_timeout`.
The simulation checks it in real time; the proof below is in the waiter's
local time. This is stated as
a bounded-time property so that it is a safety property and can be checked
without fairness. The client polls once per `heartbeat_period`, so that is its
`poll_interval`; `a_waiter_takes_over_within_p9_after_a_holder_crash` tests
the bound for a holder that heartbeats and then crashes.

The bound depends on the waiter polling at least once per `poll_interval`:
without the poll, a waiter that read the record before the holder's last
heartbeat writes at that lease's end with a stale expected version,
conflicts, and waits out a second lease. The core's part of this is proved
per step. `step_sleep_polls` shows that every timer the core sets fires no
more than `poll` after `now`, and `waiting_wake_polls` shows that a waiter
woken before its deadline, whose lock is neither released nor past its
lease, issues a read. `config_spec` shows that the core's `poll` is the
heartbeat period in whole milliseconds (at least 1).

The takeover itself is proved for one waiter, in the core's local
milliseconds (`verification/aeneas/LockCore/Takeover.lean`). Suppose the
record stops changing (its holder crashed), every read is answered with it
within `rpc` of being sent, a write expecting its version succeeds within
`rpc`, and timers fire on time. Then a waiter that observed the record at
`t` acquires the lock by `t + lease + 2 * rpc`, within a bounded number of
events (`takeover_path`), and the first read after the crash that returns
the record gets it there (`takeover_entry`). The `2 * rpc` covers a read
sent just before the lease ends and answered after it, then the write.

That is measured from the waiter's observation, not from the crash. The
first read that returns the final record is sent up to `poll` after the
crash (up to `poll + rpc` if a read was in flight then, answered with the
record from before the holder's last heartbeat) and answered up to `rpc`
later. Composing gives up to `lease + poll + 3 * rpc` of the waiter's local
time after the crash (`lease + poll + 4 * rpc` with a read in flight). By
A1 that is at most `(lease + poll + 3 * rpc) / (1-ρ)` of real time. Unless
`ρ * lease` is larger than about one `rpc`, this is one or two
`rpc_timeout`s more than the real-time bound stated above. The simulation's crash
scenario has every answer well inside `rpc_timeout`, so it does not reach
that case. The stated bound has not been revised.

**With faults.** The bound above assumes every write succeeds. Two
theorems cover the faults the store can add:

- *An `Unknown` takeover write that did not land costs one more lease*
  (`takeover_cas_unknown`, `takeover_unknown`). The core resolves it with a
  read; if that read finds the crashed holder's record unchanged, the waiter
  starts the takeover again from an observation made at the read's answer,
  and so acquires within `lease + 2 * rpc` of it. The write stays pending,
  so it is recognised if it lands later. With `k` such writes the takeover
  takes up to `(k + 1) * (lease + 3 * rpc)` after the first observation:
  each one waits out a lease again (issue #6; keeping the observation
  across the write would remove that cost).
- *A store that comes back in time is seen* (`store_back_seen`,
  `LockCore/Liveness.lean`). While reads fail, the driver retries them at the
  times `retry_at` gives (`retry_at_spec`). If the store answers every read
  sent from time `b` on, and `b + 2 * rpc` is at most the deadline (the end
  of the hold window while a heartbeat is resolved, or an acquisition's
  deadline), a read is sent at or after `b` that is answered by the
  deadline. So a holder whose store comes back two answers before its hold
  window ends resolves its heartbeat in time (issue #20), and a waiter's
  acquisition sees a store that comes back before its deadline.

The driver's conversion of its `Duration`s to milliseconds, the driver
answering within `rpc_timeout` and waking the core on time, and the step
from local to real time are tested, not proved.

### P10. Encoding round-trips and fails closed — K, T

`decode(encode(r)) == r` for every record. `decode` rejects a record with a
missing, mistyped or out-of-range field instead of substituting a default. A
waiter that reads an undecodable record reports an error and does not steal
the lock.

This is the class of the dynamodb-lock-rs bug confirmed on real DynamoDB on
2026-11-22: `leaseDuration` came back as a Number, the crate read only the
String form, and a waiter blocked far past its deadline. No protocol proof
catches this; a round-trip proof plus a conformance test does.

### Liveness bounds and their fault budgets

Every promise that something happens in time, as a formula with the faults
it allows, and what checks it. Times are on the client's local clock unless
the row says otherwise. `L` is the lease, `H` the hold window, `p` the
heartbeat period (the core's `poll`), `r` the `rpc_timeout`, `ρ` the clock
rate bound. A promise with no proof or test does not belong in this table,
or anywhere else in the documentation.

| Promise | Bound | Faults allowed | Checked by |
|---|---|---|---|
| `acquire` returns (P8) | `deadline + r` (plus `r·ρ/(1-ρ)` of timer slew) | any | A: `step_spec` (`DeadlineOk`), `retry_at_spec`; T: `p8_holds_*` |
| A failed read is retried | at most `r + p` after it was sent | any | A: `retry_delay_spec`, `retry_at_spec`; T: simulation liveness check |
| A store that is back is seen | a read answered by the deadline `d`, if every read from `b` on is answered and `b + 2r ≤ d` | reads fail before `b` | A: `store_back_seen`; T: simulation liveness check |
| A holder keeps its lease through an outage | the heartbeat is resolved before the hold window ends, if the store answers from `b` with `b + 2r ≤ lease start + H` | reads and writes fail before `b` | A: `store_back_seen`, `give_up_at_spec`; T: `a_store_back_before_the_lease_runs_out_keeps_the_lease` |
| Heartbeats keep their period | the next is at most `p` after the last was sent, a period after an overdue one, never in a burst | any | A: `first_heartbeat_spec`, `next_heartbeat_spec`; T: `heartbeat_schedule.rs` |
| Takeover after a crash (P9) | `obs + L + 2r` of the waiter's local time from its first observation of the final record (proved); `L(1+ρ)/(1-ρ) + p + 2r` of real time from the crash (as stated in P9, simulated) | none: every read and write answered within `r` | A: `takeover_path`, `takeover_entry`; T: crash scenario |
| Takeover with `Unknown` writes | `(k + 1)(L + 3r)` after the first observation, for `k` takeover writes answered `Unknown` that did not land | `k` lost write replies | A: `takeover_unknown`, `takeover_cas_unknown` |
| A heartbeat stops being resolved | at the end of the hold window (`Expired` or `NotReleased`) | any | A: `step_release_spec`, `give_up_at_spec` |
| `release` returns | within `r` if no heartbeat is out, else by the end of the hold window plus `r` | any | A: `step_release_spec`; T: `release_hang.rs`, `black_hole_release_returns` |
| A DSQL connect ends | within 10 s, credentials fetch included; 3 s per address | any | T: `dsql_connect_stall.rs`, `a_connect_whose_credentials_stall_is_given_up` |
| `DsqlStore::fenced` returns | `fenced_wait` + one connect + `fenced_timeout` | any | T: `black_hole_fenced_*`, `a_fenced_call_the_server_stops_answering_*` |
| `DynamoStore::fenced` returns | `fenced_timeout` | any | T: `black_hole_fenced_returns_unknown` |
| A store future the caller stops polling holds nothing | the connection is free within its request's limit | any | T: `an_unpolled_acquire_does_not_cost_another_keys_lease`, `a_queued_fenced_left_unpolled_*` |

Not covered: a takeover bound for faults other than `k` lost write replies
(a read that fails during the takeover only delays it by the retry bound
above, but no theorem composes the two), and real time for every row but
P9 (`LockCore.Clocks` relates the clocks; the composition is argued, spec
3.2).

## 3. The protocol, in enough detail to model

Constants shared by every client using a lock: lease `L`, maximum clock rate
error `ρ`, maximum check-to-effect delay `δ`.

### 3.1 Acquire

1. Read the record. Record the local time `t_obs` **after** the response
   arrives.
2. If absent or `released`: `cas(expect = observed version or Absent,
   new = {owner: me, fence: v+1, version: v+1, released: false, writer: n})`,
   recording send time `t_send(n)`.
3. If a read shows the record written by one of this attempt's outstanding
   nonces (a write that returned `Unknown` and landed later), the client
   holds the lock with lease start `t_send` of that write, as in 3.4.
   Otherwise, if held by someone else at version `v`: wait, re-reading every poll
   interval (the heartbeat period). If the version changes, restart the timer
   from the new read. Without the polls, a holder that heartbeats and then
   crashes costs a second lease: the write at the end of the first one
   expects the old version and conflicts. Once
   local time `t_obs + L` has passed with the version unchanged, `cas(expect =
   v, new = {owner: me, fence: v+1, ...})`.
4. On `Ok`, the client holds the lock with lease start `t_send(n)`.
5. On `Conflict(current)`: if `current.writer` is one of this session's
   outstanding nonces, treat as `Ok` with lease start `t_send(current.writer)`
   (P5). Otherwise go to step 1 with `current` as the observation.
6. On `Unknown`: read and resolve as in 3.4.
7. Give up when the next step could not complete before the deadline (P8).

### 3.2 Holding and heartbeats

The holder judges its lease valid while local elapsed time since lease start
is at most `H`, the largest whole number of milliseconds with

```text
(H + 1) / (1 - ρ) + δ  <=  (L - 1) / (1 + ρ)
```

for the lease `L` rounded down and the pause bound `δ` rounded up to whole
milliseconds. Roughly, `H = (1 - ρ) * (L / (1 + ρ) - δ)`, less about 2 ms.

Derivation. The holder sends the write at real time `r_s`. Any waiter that
observes the resulting version starts its timer at real time `r_0 >= r_s`. A
waiter's wait of `L` local time lasts at least `L / (1+ρ)` real time. A
holder's check at local elapsed `e <= H` happens at most `H / (1-ρ)` real time
after `r_s`, and its effect lands at most `δ` later. Requiring
`H / (1-ρ) + δ <= L / (1+ρ)` gives the bound in continuous time. The client's
clocks count whole milliseconds, which costs one millisecond on each side:
`is_valid` still holds until local elapsed `H + 1` (exclusive), and a waiter's
reading of its start time can be up to 1 ms late, so its wait can be as short
as `(L - 1) / (1+ρ)`. The inequality above includes both.

`lock_core::hold_window` computes `H` in integers, and `hold_window_spec`
(Aeneas) proves it is exactly the largest `H` satisfying the inequality, with
no overflow. `holdSafe_lt_lease` proves such an `H` is below `L`, the Veil
model's `holdMax < waitMin` for the identifications the refinement makes
(`holdMax` = `H`, `waitMin` = `L`).

The real-time argument above is proved too, over real-valued time with
clocks whose rate error is at most ρ and which the core reads in whole
milliseconds (`holder_acts_before_takeover`,
`verification/aeneas/LockCore/Clocks.lean`). If `H` satisfies the
inequality, a holder's action that `is_valid` allowed, taking effect within
`δ` of the check, lands before any waiter takes over: one that started
timing the holder's version after its write was sent, and waits until its
own clock shows `L` more whole milliseconds. An `example` there shows the
rounding terms are needed: with `L = 10`, exact clocks and no pause, the
inequality allows `H = 8`, and `H = 9` lets a waiter whose clock reads
0.999 ms ahead take over while the holder can still act. What remains
argued, not mechanised, is that the Veil model's single discrete clock,
with `holdMax = H` and `waitMin = L`, describes every such real-time run.

The formula before this proof, `floor((1 - ρ) * (floor(L / (1 + ρ)) - δ))`,
allowed `H` one or two milliseconds too large once millisecond rounding is
counted: with no network latency at all, a holder's last valid instant could
fall after a fast waiter took over.

A heartbeat is `cas(expect = my version, new = same owner and fence, version
+ 1, writer: n)`. Its lease start is `t_send(n)` on `Ok`. While a heartbeat is
outstanding the holder keeps its previous lease start.

### 3.3 Release

The holder stops treating the lock as held **before** sending the release.
Then `cas(expect = my version, new = released: true, version + 1)`. Any
outcome ends the session.

A release sent while a heartbeat is still unresolved (3.4) would have no
version to expect, so the client waits for the resolution first, but only
while the lease is valid. If the heartbeat's write is answered `Unknown`,
or the read resolving it fails, after the lease has run out, the client
abandons it and sends no release; the lock expires on its own. (A resolution
that shows the lock still held, even after the lease ran out, is followed
by the release write.)
Release only shortens the wait of the next acquirer, so giving it up costs
liveness, never safety. The core makes this decision (`NotReleased`), and
`step_release_spec` proves that a pending release sends no heartbeat and
reads only while the lease is valid.

Without a release pending the same bound applies: a heartbeat answered
`Unknown`, or whose resolving read fails, after the lease has run out ends
the session (`Expired`, reported as `LeaseStatus::Expired`), so a holder is
told its lease is gone instead of reading forever. A read after the lease
ran out that shows the heartbeat did not land puts the holder back in
`Holding` with the old lease start: not valid, but the next heartbeat, if
it lands, makes the lease valid again from its own send time. The cost of
giving up is small: if the heartbeat did land, its lease would date from
its own send time, which is at most about one heartbeat period after the
old lease start when the heartbeat before it was confirmed (unconfirmed
heartbeats leave the lease start where it was), so giving up at the old
lease's end forfeits at most that much lease to a store that comes back
just in time.

### 3.4 Resolving `Unknown`

Read the record.

- If `owner/fence` name this session and `writer` is one of this session's
  outstanding nonces: the write (or an earlier duplicate) landed. The lease
  starts at `t_send(writer)`.
- If `owner/fence` name this session but `version` is still the expected one:
  the write has not landed yet and may land later. Keep the old lease start,
  keep tracking the write as the one pending write, and send the next write
  (the next heartbeat) with a fresh nonce. For an acquire that has not
  landed, the client decides again as in 3.1 steps 2 and 3, from what the
  read showed, with the write still tracked as pending: a free lock is
  written again at once with a fresh nonce, a held one is waited out.
- For a heartbeat, if `owner/fence` name this session at another version
  and `writer` is not one of its outstanding nonces: a write it no longer
  tracks landed. Keep the lock at that version with the old lease start
  (P5).
- Otherwise the session is lost (for heartbeats) or the acquire did not
  succeed (for acquires). An old request may still land later. That is safe:
  it can only succeed if nobody else has written since, and the resulting
  orphaned lease expires on its own.

### 3.5 Fenced writes

`fenced(key, session, ops)` as defined in 1.3. A fenced write does not depend
on the holder's lease being valid: if the store still names the session, the
write is correct even after the lease has expired, because no other session
can have acquired the lock.

For resources outside the store, the client passes `fence` to the resource,
which must reject any write with a fence lower than the highest it has seen.
That check is the resource's responsibility and is outside this library.

## 4. Assumptions

| # | Assumption | Needed by | How it could fail |
|---|---|---|---|
| A1 | Each client's monotonic clock runs at a rate within `[1-ρ, 1+ρ]` of real time. | P1, P9 | Suspended VMs whose monotonic clock jumps; misconfigured NTP slewing. |
| A2 | `L`, `ρ` and `δ` are the same for every client of a lock. `L` is read from the record; `ρ` and `δ` are configuration. | P1 | Clients deployed with different configs. |
| A3 | Between a holder's validity check and the effect of the action it guards, at most `δ` real time passes. | P1 only | GC pauses, preemption, slow I/O. This is the assumption real systems violate. P2 and P3 do not need it. |
| A4 | The holder measures from send time and waiters from receive time (P7). | P1 | Implementation bug; checked by A and V. |
| A5 | `read` and `cas` are linearizable on a single record. | all | DynamoDB global tables with multi-region eventual consistency (last writer wins); reads without `ConsistentRead`. |
| A6 | `fenced` is serializable with every `cas` on the lock record. | P3 | DSQL fenced transaction that only reads the lock row (snapshot isolation write skew, see 5). |
| A7 | Lock records are never deleted while any session or fenced resource might still use their fence. | P2, P3 | Table TTL, manual cleanup, `deleteOnRelease`. |
| A8 | SDK retries either are disabled for `cas`, or the client resolves `Conflict` by `writer` nonce (3.1 step 5). | P5 | Default SDK retry policy with naive conflict handling. |
| A9 | Nonces are unique per request. | P5, P6, P7 | Weak randomness; nonce reuse after restart; a forked process that inherits its parent's generator state (4.1). 63 random bits is enough. |
| A10 | Client ids are unique among the clients of a lock, and each client lives in one process. | P1, P4, P5 | `with_owner` given the same id twice; a `LockClient` built before `fork` and used on both sides; a forked process that inherits its parent's generator state (4.1). Two clients with one id are one session to the protocol: with A9 broken too, both hold the lock. |

### 4.1 Fork safety (A9, A10)

A process may `fork` without `exec`: a pre-fork worker model does, and so
may a host process that embeds the library. A child gets a copy of its
parent's memory, so anything random it draws from state in that memory
repeats what the parent, or a sibling, draws (issue #11). The client meets
A9 and A10 across `fork` like this:

- **Every owner id and nonce is drawn from the operating system's generator**
  (`random_id`, through `getrandom`) at the moment it is needed. So are
  `DynamoStore::fenced`'s `ClientRequestToken`s, which the client sets
  itself rather than leave to the SDK, whose generator `fork` copies (issue
  #34), and the jitter of the DSQL reconnect hold-off. The client keeps no
  generator state of its own, so a child shares nothing with its parent or
  siblings. `rand`'s thread generator is not used: `fork` copies it
  and does not reseed it. (`with_nonce_seed`, which draws nonces from a
  seeded generator, is a simulation test hook, absent from production
  builds.)
- **A `LockClient` and its `Lease`s belong to the process that built them.**
  A client built before `fork` carries its owner id into the child, and so
  breaks A10 if both sides use it. Build clients after `fork`, in each
  worker. (A `Lease`'s renewal task runs on the parent's runtime and does not
  survive `fork` in the child.)

What is trusted: that the OS generator gives a child draws independent of
its parent's. On Linux, macOS, Windows and the BSDs `getrandom` reads the
kernel's generator, which `fork` does not copy. A VM restored twice from one
snapshot is outside this: it relies on the guest kernel reseeding on
restore.

How it is checked: tested, not proved (T). `crates/lock-sim/examples/fork.rs`
(Unix; `cargo run -p lock-sim --example fork`, about 12 s) forks two workers
after the parent has drawn from the generator. Each builds a client and
takes one lock through a store both can reach. The test fails if both are
in the critical section at once; before the fix both took fence 1 under one
owner id and held together. `crates/lock-sim/examples/fork_tokens.rs` does
the same with `DynamoStore`s against a local endpoint that refuses a reused
token, as DynamoDB does; before its fix half of the workers' `fenced` calls
came back `Unknown` with nothing applied. `scripts/check.sh --quick` runs
both.

## 5. Backend notes

### DynamoDB

- Single-region tables only for P1–P5. Global tables in their default
  multi-region eventual consistency mode resolve conflicts by last writer
  wins, so conditional writes in different regions can both succeed. Whether
  multi-region strong consistency (MRSC) mode gives linearizable conditional
  writes is an open question to check before claiming it. MRSC tables
  [reject transaction operations](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/multi-region-strong-consistency-gt.html),
  so `fenced` (and P3) is unavailable there in any case.
- `GetItem` must use `ConsistentRead=true`.
- Store all integers as `N` and parse them strictly (P10).

### DSQL

- DSQL uses optimistic concurrency control at snapshot isolation. A single
  `UPDATE ... WHERE version = $v` is a correct `cas`: concurrent writers of
  the same row conflict at commit, and the loser gets `40001`.
- A transaction that reads the lock row and writes a different row does not
  conflict with a concurrent steal, because snapshot isolation only checks
  write-write conflicts. That is write skew, and it breaks P3. The fenced
  transaction must make the lock row part of its write set. The Veil model
  has a flag for this so the counterexample is on record.
- An interrupted `COMMIT` is `Unknown`, as above.

## 6. Trusted base

The proofs do not cover, and the system trusts:

- The DynamoDB and DSQL services implementing the semantics in 1.3.
- The AWS SDK and its retry configuration (A8), the HTTP stack, and TLS.
- The tokio runtime and the OS monotonic clock (A1).
- The OS random generator, for unique owner ids and nonces across `fork`
  (A9, A10, 4.1).
- The thin adapters that map SDK calls and errors to the abstract interface.
  These are covered by tests (T), not proofs.
- Charon, Aeneas, the Rust compiler, the Lean kernel and Veil, including
  Veil's model checker, whose results are not kernel-checked.
- cvc5, for P1: the P1 invariant's verification conditions are checked with
  `veil.smt.trust` on. The P2 and P3 proofs are reconstructed for the Lean
  kernel and do not trust it.
- The parts of the refinement that are hypotheses, not theorems
  (`docs/refinement.md`, "What is assumed, not proved"): that events reflect
  what the store returned, that the core's clock is the model's time, and
  fresh nonces. The model monitor tests them on simulated runs.
- The model's environment: runs it cannot produce, such as an older
  timed-out write landing after a newer one, are covered by no proof
  (`docs/veil-model.md`, "Limits").

## 7. Verification layers

1. **Veil protocol model** (`verification/veil/LockClient/Protocol.lean`).
   Clients, the store, delayed and duplicated requests, late fenced writes,
   crashes, real time. P1 to P5 are model-checked on a small instance,
   and P6 and P7 appear as design flags. Design flags reintroduce known
   bad choices, and each flag must produce a counterexample; that shows the
   model is sensitive enough to catch them. P2, P3 and P4 are also proved for
   every size with an inductive invariant (`scripts/veil_spec.py`, proofs
   reconstructed for the Lean kernel), and P1 and P5 by a larger one whose
   verification conditions cvc5 checks without Lean proofs.
2. **Rust core, sans-IO** (`crates/lock-core`). A pure
   `step(cfg, me, state, event, now, nonce) -> (state, command)` per lock
   session. No async, no SDK, no clock reads, no `unsafe`.
3. **Aeneas.** Charon and Aeneas translate the core to Lean. Proofs there show
   panic freedom, P8, and the local parts of P6 and P7. A refinement proof
   (`verification/refinement`, `docs/refinement.md`) shows that each step of
   the extracted `step` implements a Veil client transition, and
   (`Runs.lean`) that every run of the core inside the model's environment
   is matched by a run of the model.
4. **Adapters and conformance.** Thin DynamoDB and DSQL adapters, tested
   against the real services (opt-in) and against local fakes: a scripted
   DynamoDB endpoint driven by the real AWS SDK, and a scripted Postgres
   server driven by the real tokio-postgres, which inject `Unknown`
   outcomes, server errors, dropped connections and SDK-style retries.
5. **Deterministic simulation** (`crates/lock-sim`, `docs/simulation.md`).
   Many clients over a simulated network and store, with faults, checked by
   oracles for P1, P2 and P3 and for applied-but-unacknowledged writes. A
   monitor replays traced runs through the Veil model's own executable
   transitions and checks the refinement relation at every step
   (`docs/simulation.md`, "The model monitor").
