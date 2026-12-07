module

public import Veil

set_option veil.violationIsError false

/-
  Lock client protocol model. See docs/spec.md for the properties (P1-P7) and
  assumptions (A1-A10) this model refers to.

  What is modelled:
  - Several clients, each a sequential state machine with one outstanding
    write slot and one outstanding read slot.
  - One lock record in a linearizable store (A5), with owner, fence, version,
    released flag and the writer nonce of the last write. Nonces come from a
    global counter, so they are unique (A9), and clients are distinct
    indices of one type, so client ids are unique (A10). A client knows the
    send time of a nonce only while it tracks the request: its current
    request and at most one earlier request whose outcome was Unknown
    (`pend`). This matches the Rust core (`cur` and `pending`).
  - Real time as a global counter `now`. Clock-rate error and pause bounds are
    folded into two real-time quantities (spec 3.2):
      holdMax  latest real time after a lease start that a holder may act
      waitMin  least real time a waiter waits after observing a version
    The correct configuration needs holdMax < waitMin (strict because time is
    discrete here).
  - Ambiguous outcomes: a write can time out on the client while still in the
    network. It moves to a per-client "zombie" slot and the store can apply it
    at any later time. A newer timeout overwrites (loses) an older zombie.
  - SDK retries: a write that was applied can be re-executed by the SDK, which
    turns its response into a condition failure against the client's own write.
  - Crashes: a client loses all local state; its in-flight write becomes a
    zombie.
  - Fenced writes to a resource in the same store, either atomically
    (DynamoDB TransactWriteItems, DSQL with the lock row in the write set) or
    with a gap between snapshot and commit and no conflict on the lock row
    (DSQL snapshot-isolation write skew). A fenced write can reach the store
    at any time, also after the session that sent it has ended.

  Design flags. Each is a theory constant. The correct protocol sets all of
  them to `true`; each mutation run flips one and must find a counterexample,
  which shows the model can see that design mistake.
    stampAtSend            holder's lease starts at send time, not response time (P7)
    waitFromReceive        waiter's timer starts at read response, not read send (P7)
    resolveByWriter        after Unknown/Conflict, lease starts at the writer
                           nonce's send time, not the latest request's (P7)
    checkWriterOnConflict  a Conflict whose current record is this session's
                           own write counts as success (P5)
    fencedLocksRow         fenced transaction conflicts with lock-row writes (P3, A6)
  Environment switch:
    sdkRetries             the SDK may retry an applied conditional write (A8)

  To keep the explicit-state search small, every slot is reset to default
  values when it is consumed, so states that differ only in stale data are
  the same state.
-/

veil module LockProtocol

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

type client

enum ph = {idle, reading, waiting, acquiring, holding, releasing}
enum slot = {empty, inflight, answered}
enum wk = {acq, hb, rel}

-- Theory: configuration and design flags.
immutable individual holdMax : Nat
immutable individual waitMin : Nat
immutable individual maxTime : Nat
immutable individual maxVer : Nat
immutable individual maxNonce : Nat
immutable individual stampAtSend : Bool
immutable individual waitFromReceive : Bool
immutable individual resolveByWriter : Bool
immutable individual checkWriterOnConflict : Bool
immutable individual fencedLocksRow : Bool
immutable individual sdkRetries : Bool
-- Search controls: `fencing` enables the fenced-write actions; `witness`
-- turns on a deliberately false property to show a second acquisition is
-- reachable (a non-vacuity check); `checkMutex` gates P1.
immutable individual fencing : Bool
immutable individual witness : Bool
immutable individual checkMutex : Bool
-- Real time.
individual now : Nat

-- The store's lock record. Version 0 with released = true stands for "absent".
individual sOwner : client
individual sFence : Nat
individual sVer : Nat
individual sRel : Bool
individual sWriter : Nat         -- nonce of the request that wrote it

-- Nonce supply: the next request gets `nonceCtr`.
individual nonceCtr : Nat

-- Client-local state.
function phase : client → ph
relation holds : client → Bool
function stamp : client → Nat     -- lease start (real time)
function myFence : client → Nat
function myVer : client → Nat
relation obsValid : client → Bool
function obsVer : client → Nat
relation obsRel : client → Bool
function obsTime : client → Nat
-- An earlier write of this acquire whose outcome was Unknown and that may
-- still land (the Rust core's `pending`).
relation pendValid : client → Bool
function pendNonce : client → Nat
function pendSend : client → Nat

-- The client's current write request and its response.
function rq : client → slot
function rqKind : client → wk
function rqExpect : client → Nat
function rqFence : client → Nat
function rqSend : client → Nat
function rqNonce : client → Nat
relation rsOk : client → Bool
relation rsMine : client → Bool   -- conflict snapshot names this client
function rsFence : client → Nat
function rsVer : client → Nat
relation rsRel : client → Bool
function rsWriter : client → Nat

-- A timed-out write that may still be applied.
relation zb : client → Bool
function zbKind : client → wk
function zbExpect : client → Nat
function zbFence : client → Nat
function zbNonce : client → Nat

-- The client's current read and its response.
function rd : client → slot
function rdSend : client → Nat
relation rdMine : client → Bool
function rdFence : client → Nat
function rdVer : client → Nat
relation rdRel : client → Bool
function rdWriter : client → Nat

-- A fenced transaction between snapshot and commit.
relation fb : client → Bool
function fbFence : client → Nat   -- fence the snapshot checked

-- Ghost state for properties.
individual resFence : Nat          -- fence of the last committed fenced write
individual resBad : Bool           -- a fenced write committed with a smaller fence (P3)
individual fenceDecreased : Bool   -- the store's fence went down, or an acquisition did not raise it (P2)
individual lostWrongly : Bool      -- a client gave up a lock it could know it holds (P5)

#gen_state

after_init {
  now := 0
  sFence := 0
  sVer := 0
  sRel := true
  sWriter := 0
  nonceCtr := 1
  phase C := idle
  holds C := false
  stamp C := 0
  myFence C := 0
  myVer C := 0
  obsValid C := false
  obsVer C := 0
  obsRel C := false
  obsTime C := 0
  pendValid C := false
  pendNonce C := 0
  pendSend C := 0
  rq C := empty
  rqKind C := acq
  rqExpect C := 0
  rqFence C := 0
  rqSend C := 0
  rqNonce C := 0
  rsOk C := false
  rsMine C := false
  rsFence C := 0
  rsVer C := 0
  rsRel C := false
  rsWriter C := 0
  zb C := false
  zbKind C := acq
  zbExpect C := 0
  zbFence C := 0
  zbNonce C := 0
  rd C := empty
  rdSend C := 0
  rdMine C := false
  rdFence C := 0
  rdVer C := 0
  rdRel C := false
  rdWriter C := 0
  fb C := false
  fbFence C := 0
  resFence := 0
  resBad := false
  fenceDecreased := false
  lostWrongly := false
}

-- ---------------------------------------------------------------- slot resets

procedure clearResp (c : client) {
  rsOk c := false
  rsMine c := false
  rsFence c := 0
  rsVer c := 0
  rsRel c := false
  rsWriter c := 0
}

procedure clearReq (c : client) {
  rq c := empty
  rqKind c := acq
  rqExpect c := 0
  rqFence c := 0
  rqSend c := 0
  rqNonce c := 0
  clearResp c
}

procedure clearRead (c : client) {
  rd c := empty
  rdSend c := 0
  rdMine c := false
  rdFence c := 0
  rdVer c := 0
  rdRel c := false
  rdWriter c := 0
}

procedure clearZombie (c : client) {
  zb c := false
  zbKind c := acq
  zbExpect c := 0
  zbFence c := 0
  zbNonce c := 0
}

procedure clearObs (c : client) {
  obsValid c := false
  obsVer c := 0
  obsRel c := false
  obsTime c := 0
}

procedure clearPend (c : client) {
  pendValid c := false
  pendNonce c := 0
  pendSend c := 0
}

procedure clearHold (c : client) {
  holds c := false
  stamp c := 0
  myFence c := 0
  myVer c := 0
}

-- ---------------------------------------------------------------- store

-- Conditional write: applies iff the record's version equals `expect`.
-- acq sets a new owner and fence; hb and rel rewrite the same owner and fence.
procedure applyWrite (c : client) (k : wk) (expect fence nonce : Nat) {
  if sVer = expect then
    if fence < sFence then
      fenceDecreased := true
    if k = acq then
      if fence ≤ sFence then
        fenceDecreased := true
    sVer := expect + 1
    sOwner := c
    sFence := fence
    sWriter := nonce
    if k = rel then
      sRel := true
    else
      sRel := false
}

-- On a condition failure the response carries the record as it is (ALL_OLD).
procedure snapshotResp (c : client) {
  if rsOk c then
    rsMine c := false
    rsFence c := 0
    rsVer c := 0
    rsRel c := false
    rsWriter c := 0
  else
    rsMine c := (sOwner == c)
    rsFence c := sFence
    rsVer c := sVer
    rsRel c := sRel
    rsWriter c := sWriter
}

-- The store executes the client's current request and answers it.
action storeApply (c : client) {
  require rq c = inflight
  rsOk c := (sVer == rqExpect c)
  applyWrite c (rqKind c) (rqExpect c) (rqFence c) (rqNonce c)
  snapshotResp c
  rq c := answered
}

-- The SDK retries an applied write after losing its response (A8). The retry
-- fails its condition against the write it is retrying.
action sdkRetry (c : client) {
  require sdkRetries
  require rq c = answered
  require rsOk c
  rsOk c := (sVer == rqExpect c)
  snapshotResp c
}

-- A delayed request lands after the client stopped waiting for it.
action applyZombie (c : client) {
  require zb c
  applyWrite c (zbKind c) (zbExpect c) (zbFence c) (zbNonce c)
  clearZombie c
}

action storeRead (c : client) {
  require rd c = inflight
  rdMine c := (sOwner == c)
  rdFence c := sFence
  rdVer c := sVer
  rdRel c := sRel
  rdWriter c := sWriter
  rd c := answered
}

action tick {
  require now < maxTime
  now := now + 1
}

-- ---------------------------------------------------------------- client helpers

procedure sendWrite (c : client) (k : wk) (expect fence : Nat) {
  rq c := inflight
  rqKind c := k
  rqExpect c := expect
  rqFence c := fence
  rqSend c := now
  rqNonce c := nonceCtr
  nonceCtr := nonceCtr + 1
}

procedure sendRead (c : client) {
  rd c := inflight
  rdSend c := now
}

-- The current request may still land: park it as a zombie.
procedure parkRequest (c : client) {
  if rq c = inflight then
    zb c := true
    zbKind c := rqKind c
    zbExpect c := rqExpect c
    zbFence c := rqFence c
    zbNonce c := rqNonce c
}

procedure becomeHolder (c : client) (fence ver start : Nat) {
  holds c := true
  phase c := holding
  myFence c := fence
  myVer c := ver
  stamp c := start
  clearObs c
  clearPend c
}

-- Does this client track the request with nonce `n`? Nonces start at 1 and
-- 0 means "none". The current request's nonce stays in rqNonce until the
-- request is resolved, also after a timeout.
procedure tracked (c : client) (n : Nat) {
  return (n != 0 && (n == rqNonce c || (pendValid c && n == pendNonce c)))
}

-- Lease start for a tracked nonce: its send time (P7). The resolveByWriter
-- mutation uses the latest request's send time instead.
procedure sendTimeOf (c : client) (n : Nat) {
  if resolveByWriter ∧ n ≠ rqNonce c then
    return pendSend c
  else
    return rqSend c
}

-- The current request timed out and has not landed: remember it, replacing
-- any older pending request (the Rust core does the same).
procedure trackPending (c : client) {
  pendValid c := true
  pendNonce c := rqNonce c
  pendSend c := rqSend c
}

-- Record an observation of the lock; restart the wait timer only if the
-- version changed (spec 3.1 step 3).
procedure observe (c : client) (ver : Nat) (released : Bool) (t : Nat) {
  if ¬ (obsValid c ∧ obsVer c = ver) then
    obsTime c := t
  obsValid c := true
  obsVer c := ver
  obsRel c := released
  phase c := waiting
}

-- The client is about to conclude, from a definite answer, that it does not
-- own the lock. P5 says the store must agree right now.
procedure concludeNotOwner (c : client) (fence : Nat) {
  if sOwner = c ∧ sFence = fence ∧ ¬ sRel then
    lostWrongly := true
}

-- Acquire version: the client concludes it did not acquire. P5 says the store
-- must not, right now, hold a write this client is still tracking. (A write
-- the client has forgotten, from an attempt that gave up or from before a
-- crash, can name it; the client cannot know, and waits that lease out.)
procedure concludeNotAcquired (c : client) {
  let t ← tracked c sWriter
  if sOwner = c ∧ ¬ sRel ∧ t then
    lostWrongly := true
}

procedure loseLock (c : client) {
  clearHold c
  clearObs c
  clearPend c
  phase c := idle
}

-- ---------------------------------------------------------------- client actions

action startAcquire (c : client) {
  require phase c = idle
  require rq c = empty ∧ rd c = empty
  phase c := reading
  sendRead c
}

-- Read answered while acquiring: record what we saw. If the record is this
-- client's own pending write, landed late, the lock is ours from that write's
-- send time, as in recvAcquireResolve. (No write is current while reading, so
-- the pending one is the only one to check.)
action recvAcquireRead (c : client) {
  require phase c = reading
  require rd c = answered
  if rdMine c ∧ ¬ rdRel c ∧ pendValid c ∧ rdWriter c = pendNonce c ∧ rdWriter c ≠ 0 then
    becomeHolder c (rdFence c) (rdVer c) (pendSend c)
  else
    if waitFromReceive then
      observe c (rdVer c) (rdRel c) now
    else
      observe c (rdVer c) (rdRel c) (rdSend c)
  clearRead c
}

-- A read failed or timed out: send it again. Any answer to the old read is
-- dropped. (Reads have no effect on the store, so a lost read needs no
-- zombie.)
action retryRead (c : client) {
  require phase c = reading ∨ ((phase c = acquiring ∨ phase c = holding) ∧ rq c = empty)
  require rd c ≠ empty
  clearRead c
  sendRead c
}

-- Waiting: poll again.
action poll (c : client) {
  require phase c = waiting
  require rd c = empty ∧ rq c = empty
  phase c := reading
  sendRead c
}

-- Acquire a released lock immediately, or steal one whose version has not
-- changed for waitMin.
action sendAcquire (c : client) {
  require phase c = waiting
  require rq c = empty ∧ rd c = empty
  require obsValid c
  require obsRel c ∨ now ≥ obsTime c + waitMin
  require obsVer c < maxVer
  phase c := acquiring
  sendWrite c acq (obsVer c) (obsVer c + 1)
  -- Like the Rust core, keep no observation across the write: after a
  -- conflict the wait timer restarts from the conflict response.
  clearObs c
}

action recvAcquire (c : client) {
  require phase c = acquiring
  require rq c = answered
  if rsOk c then
    if stampAtSend then
      becomeHolder c (rqFence c) (rqExpect c + 1) (rqSend c)
    else
      becomeHolder c (rqFence c) (rqExpect c + 1) now
  else
    let t ← tracked c (rsWriter c)
    if checkWriterOnConflict ∧ rsMine c ∧ ¬ rsRel c ∧ t then
      -- Our own earlier write (an SDK retry or a pending one) already landed.
      let st ← sendTimeOf c (rsWriter c)
      becomeHolder c (rsFence c) (rsVer c) st
    else
      concludeNotAcquired c
      observe c (rsVer c) (rsRel c) now
  clearReq c
}

-- The acquire timed out: the request may still land. Resolve by reading.
-- rqFence and rqSend stay, for recvAcquireResolve.
action acquireTimeout (c : client) {
  require phase c = acquiring
  require rq c ≠ empty
  require rd c = empty
  parkRequest c
  rq c := empty
  clearResp c
  sendRead c
}

action recvAcquireResolve (c : client) {
  require phase c = acquiring
  require rq c = empty
  require rd c = answered
  let t ← tracked c (rdWriter c)
  if rdMine c ∧ ¬ rdRel c ∧ t then
    let st ← sendTimeOf c (rdWriter c)
    becomeHolder c (rdFence c) (rdVer c) st
  else
    -- Not (yet) ours. The request may still land later; keep tracking it.
    -- The wait timer restarts from this read (the Rust core keeps no
    -- observation across a write attempt; restarting is conservative).
    trackPending c
    clearObs c
    if waitFromReceive then
      observe c (rdVer c) (rdRel c) now
    else
      observe c (rdVer c) (rdRel c) (rdSend c)
  clearRead c
  clearReq c
}

-- Give up on acquiring (deadline). An in-flight write becomes a zombie.
action giveUp (c : client) {
  require phase c = reading ∨ phase c = waiting ∨ phase c = acquiring
  parkRequest c
  clearReq c
  clearRead c
  clearObs c
  clearPend c
  phase c := idle
}

action sendHeartbeat (c : client) {
  require phase c = holding
  require rq c = empty ∧ rd c = empty
  require myVer c < maxVer
  sendWrite c hb (myVer c) (myFence c)
}

action recvHeartbeat (c : client) {
  require phase c = holding
  require rq c = answered
  if rsOk c then
    myVer c := rqExpect c + 1
    if stampAtSend then
      stamp c := rqSend c
    else
      stamp c := now
  else
    let t ← tracked c (rsWriter c)
    if checkWriterOnConflict ∧ rsMine c ∧ rsFence c = myFence c ∧ ¬ rsRel c then
      if t then
        myVer c := rsVer c
        let st ← sendTimeOf c (rsWriter c)
        stamp c := st
        clearPend c
      else
        -- A write of this session we no longer track landed. It was sent
        -- after the write that produced myVer, so the old lease start is
        -- still conservative (as in recvHeartbeatResolve).
        myVer c := rsVer c
    else
      concludeNotOwner c (myFence c)
      loseLock c
  clearReq c
}

-- Heartbeat timed out. Keep the old lease start and resolve by reading.
action heartbeatTimeout (c : client) {
  require phase c = holding
  require rq c ≠ empty
  require rd c = empty
  parkRequest c
  rq c := empty
  clearResp c
  sendRead c
}

action recvHeartbeatResolve (c : client) {
  require phase c = holding
  require rq c = empty
  require rd c = answered
  let t ← tracked c (rdWriter c)
  if rdMine c ∧ rdFence c = myFence c ∧ ¬ rdRel c then
    if rdVer c ≠ myVer c ∧ t then
      -- A write of ours landed. Its nonce tells us when it was sent.
      myVer c := rdVer c
      let st ← sendTimeOf c (rdWriter c)
      stamp c := st
      clearPend c
    else
      if rdVer c = myVer c then
        -- Not landed yet; it may land later.
        trackPending c
      else
        -- A write of this session we no longer track landed. It was sent
        -- after the write that produced myVer, so the old lease start is
        -- still conservative.
        myVer c := rdVer c
  else
    concludeNotOwner c (myFence c)
    loseLock c
  clearRead c
  clearReq c
}

-- Release: stop believing first, then write.
action sendRelease (c : client) {
  require phase c = holding
  require rq c = empty ∧ rd c = empty
  require myVer c < maxVer
  sendWrite c rel (myVer c) (myFence c)
  clearHold c
  clearPend c
  phase c := releasing
}

action finishRelease (c : client) {
  require phase c = releasing
  require rq c ≠ empty
  parkRequest c
  clearReq c
  phase c := idle
}

-- Crash and restart with no memory. An in-flight write becomes a zombie.
action crash (c : client) {
  require phase c ≠ idle
  parkRequest c
  clearReq c
  clearRead c
  clearObs c
  clearHold c
  clearPend c
  fb c := false
  fbFence c := 0
  phase c := idle
}

-- ---------------------------------------------------------------- fenced writes

-- Commit a fenced write to the resource: the fence check passed.
procedure commitFenced (fence : Nat) {
  if fence < resFence then
    resBad := true
  resFence := fence
}

-- A fenced write arrives at the store. Snapshot: check the lock row names
-- the writer's session. With fencedLocksRow the whole transaction is atomic,
-- as on DynamoDB, so it commits here.
--
-- A fenced write can arrive at any time after it was sent, also after its
-- session ended (released, lost, crashed, abandoned), so this does not
-- require the client to hold the lock now. It carries the fence of the
-- session that sent it, and passes the check only if that is the store's
-- current fence, so a write that passes commits at `sFence`; one that fails
-- changes nothing. Any fence check the store performs is therefore this
-- action, for some client, whatever the sender knows by then.
action fencedBegin (c : client) {
  require fencing
  require ¬ fb c
  if sOwner = c ∧ ¬ sRel then
    if fencedLocksRow then
      commitFenced sFence
    else
      fb c := true
      fbFence c := sFence
}

-- Commit without re-validating the lock row (snapshot isolation, lock row
-- only read).
action fencedCommit (c : client) {
  require fb c
  commitFenced (fbFence c)
  fb c := false
  fbFence c := 0
}

-- ---------------------------------------------------------------- properties

ghost relation valid (c : client) := holds c ∧ now ≤ stamp c + holdMax

-- P1: at most one client holds a lease it judges valid. `checkMutex` exists
-- only so run 9 can check the fence properties with timing broken.
safety [mutual_exclusion] checkMutex → (valid C ∧ valid D → C = D)

-- P2: the store's fence never decreases, and every acquisition raises it
-- strictly, so a later session's fence is larger than every earlier one's.
safety [fence_monotonic] ¬ fenceDecreased

-- P3: fenced writes commit in non-decreasing fence order.
safety [fenced_ordered] ¬ resBad

-- P4: only the owner renews or releases. A heartbeat or release write
-- applies exactly when the store is at the version it expects, and then the
-- store names the write's session: its client, at its fence.
safety [owner_only]
  (rq C = inflight ∧ rqKind C ≠ acq ∧ sVer = rqExpect C → sOwner = C ∧ sFence = rqFence C) ∧
  (zb C ∧ zbKind C ≠ acq ∧ sVer = zbExpect C → sOwner = C ∧ sFence = zbFence C)

-- P5: no client concludes it lost a lock held by a write it can know is its
-- own (docs/spec.md P5: a write it still tracks, or, while holding, a record
-- naming its session).
safety [no_spurious_loss] ¬ lostWrongly

-- Non-vacuity witness, false by design when `witness` is on: some run steals
-- the lock (a second session acquires). The witness run must violate it.
safety [witness_no_second_session] witness → ¬ (holds C ∧ myFence C ≥ 2)

-- Bounds that keep the search finite.
state_constraint [bounded_versions] sVer ≤ maxVer
state_constraint [bounded_nonces] nonceCtr ≤ maxNonce

#gen_spec

-- Non-vacuity: the happy path reaches a holder.
sat trace [first_acquire] {
  startAcquire
  storeRead
  recvAcquireRead
  sendAcquire
  storeApply
  recvAcquire
  assert (∃ c, holds c ∧ myFence c = 1)
}

-- ---------------------------------------------------------------- model checks
-- Two clients, holdMax 1 < waitMin 2, time up to 3, versions up to 2: enough
-- for an acquisition, an expiry and a steal, with every fault on (zombies,
-- SDK retries, crashes, fenced writes). `compiled` runs one search, in the
-- compiled checker; the default mode also runs an interpreted search beside
-- it, which costs memory for the same answer. For other sizes, see
-- scripts/check-veil-deep.py.
--
-- Every check carries an `-- expect:` line, either `no violation` or
-- `violates <property>`. scripts/check-veil.sh fails unless each check's
-- result matches it (scripts/veil_expect.py).

-- 1. The correct protocol: no violation, exhaustively.
-- expect: no violation
#model_check compiled { client := Fin 2 }
  { holdMax := 1, waitMin := 2, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := true, waitFromReceive := true, resolveByWriter := true,
    checkWriterOnConflict := true, fencedLocksRow := true, sdkRetries := true,
    fencing := true, witness := false, checkMutex := true }

-- 2. Non-vacuity: the same instance does reach a steal (expect a violation of
-- witness_no_second_session).
-- expect: violates witness_no_second_session
#model_check compiled { client := Fin 2 }
  { holdMax := 1, waitMin := 2, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := true, waitFromReceive := true, resolveByWriter := true,
    checkWriterOnConflict := true, fencedLocksRow := true, sdkRetries := true,
    fencing := false, witness := true, checkMutex := true }

-- Mutations. Each must report a violation of the property in its comment.

-- 3. holdMax = waitMin: the timing assumption is needed (mutual_exclusion).
-- expect: violates mutual_exclusion
#model_check compiled { client := Fin 2 }
  { holdMax := 2, waitMin := 2, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := true, waitFromReceive := true, resolveByWriter := true,
    checkWriterOnConflict := true, fencedLocksRow := true, sdkRetries := false,
    fencing := false, witness := false, checkMutex := true }

-- 4. Lease from response time (mutual_exclusion).
-- expect: violates mutual_exclusion
#model_check compiled { client := Fin 2 }
  { holdMax := 1, waitMin := 2, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := false, waitFromReceive := true, resolveByWriter := true,
    checkWriterOnConflict := true, fencedLocksRow := true, sdkRetries := false,
    fencing := false, witness := false, checkMutex := true }

-- 5. Waiter's timer from read send time (mutual_exclusion).
-- expect: violates mutual_exclusion
#model_check compiled { client := Fin 2 }
  { holdMax := 1, waitMin := 2, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := true, waitFromReceive := false, resolveByWriter := true,
    checkWriterOnConflict := true, fencedLocksRow := true, sdkRetries := false,
    fencing := false, witness := false, checkMutex := true }

-- 6. After an ambiguous outcome, lease from the latest request instead of the
-- writer nonce's (mutual_exclusion).
-- expect: violates mutual_exclusion
#model_check compiled { client := Fin 2 }
  { holdMax := 1, waitMin := 2, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := true, waitFromReceive := true, resolveByWriter := false,
    checkWriterOnConflict := true, fencedLocksRow := true, sdkRetries := false,
    fencing := false, witness := false, checkMutex := true }

-- 7. SDK retries with naive conflict handling (no_spurious_loss).
-- expect: violates no_spurious_loss
#model_check compiled { client := Fin 2 }
  { holdMax := 1, waitMin := 2, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := true, waitFromReceive := true, resolveByWriter := true,
    checkWriterOnConflict := false, fencedLocksRow := true, sdkRetries := true,
    fencing := false, witness := false, checkMutex := true }

-- 8. DSQL fenced transaction that only reads the lock row (fenced_ordered).
-- expect: violates fenced_ordered
#model_check compiled { client := Fin 2 }
  { holdMax := 1, waitMin := 2, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := true, waitFromReceive := true, resolveByWriter := true,
    checkWriterOnConflict := true, fencedLocksRow := false, sdkRetries := false,
    fencing := true, witness := false, checkMutex := true }

-- 9. Fencing needs no timing at all. Fenced writes already ignore lease
-- validity (a holder paused past its lease still issues them), so run 1
-- covers unbounded pauses. Here waiters also steal immediately (waitMin 0):
-- mutual exclusion is meaningless, so it is switched off, and the fence
-- properties must still hold exhaustively (expect no violation).
-- expect: no violation
#model_check compiled { client := Fin 2 }
  { holdMax := 1, waitMin := 0, maxTime := 3, maxVer := 2, maxNonce := 4,
    stampAtSend := true, waitFromReceive := true, resolveByWriter := true,
    checkWriterOnConflict := true, fencedLocksRow := true, sdkRetries := true,
    fencing := true, witness := false, checkMutex := false }

end LockProtocol
