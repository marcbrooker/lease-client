/-
The abstraction relation between the Rust core's state and one Veil client.

`R rs v` says that the Rust state `rs` (from the Aeneas model of
crates/lock-core) and the Veil client view `v` describe the same client. The
event relation `E` says what the Veil response slots hold when the Rust core
receives an event, and `CmdR` says that the Veil client sent what the Rust
core asked its driver to send.

Conventions: an absent record is version 0 and released in the model, and
`None` in the core; Rust `u64` values map to their `Nat` values; nonces are
the same numbers on both sides, and nonce 0 means "none".
-/
import LockRefinement.Veil
import LockCore.Proofs

open Aeneas Aeneas.Std Result
open LockProtocol

namespace LockRefinement

/-- A record version as the model stores it: absent is 0. -/
def verN : Option Std.U64 → Nat
  | none => 0
  | some v => v.val

def ObsR : Option LockCore.Observation → View → Prop
  | none, v => v.obsValid = false
  | some p, v =>
      v.obsValid = true ∧ v.obsVer = verN p.version ∧ v.obsRel = p.released ∧
      v.obsTime = p.at.val ∧ (∀ x, p.version = some x → 1 ≤ x.val)

def PendR : Option LockCore.Sent → View → Prop
  | none, v => v.pendValid = false
  | some q, v => v.pendValid = true ∧ v.pendNonce = q.nonce.val ∧ v.pendSend = q.at.val ∧ 1 ≤ q.nonce.val

def R : LockCore.State → View → Prop
  | .Idle, v =>
      v.phase = .idle ∧ v.rq = .empty ∧ v.rd = .empty ∧ v.obsValid = false ∧ v.pendValid = false ∧
      v.holds = false
  | .Reading _ prev pending, v =>
      v.phase = .reading ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧ ObsR prev v ∧ PendR pending v ∧
      v.holds = false
  | .Waiting _ obs pending, v =>
      v.phase = .waiting ∧ v.rq = .empty ∧ v.rd = .empty ∧ ObsR (some obs) v ∧ PendR pending v ∧
      v.holds = false
  | .Writing _ fence cur pending, v =>
      v.phase = .acquiring ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧ v.rqExpect + 1 = fence.val ∧
      v.rqFence = fence.val ∧ v.rqSend = cur.at.val ∧ v.rqNonce = cur.nonce.val ∧ 1 ≤ cur.nonce.val ∧
      v.obsValid = false ∧ PendR pending v ∧ v.holds = false
  | .Resolving _ fence cur pending, v =>
      v.phase = .acquiring ∧ v.rq = .empty ∧ v.rd ≠ .empty ∧ v.rqFence = fence.val ∧
      v.rqSend = cur.at.val ∧ v.rqNonce = cur.nonce.val ∧ 1 ≤ cur.nonce.val ∧ v.obsValid = false ∧
      PendR pending v ∧ v.holds = false
  | .Holding f ver l pending, v =>
      v.phase = .holding ∧ v.holds = true ∧ v.myFence = f.val ∧ v.myVer = ver.val ∧ v.stamp = l.val ∧
      v.rq = .empty ∧ v.rd = .empty ∧ v.obsValid = false ∧ PendR pending v
  | .Renewing f ver l cur pending _, v =>
      v.phase = .holding ∧ v.holds = true ∧ v.myFence = f.val ∧ v.myVer = ver.val ∧ v.stamp = l.val ∧
      v.rq ≠ .empty ∧ v.rd = .empty ∧ v.rqExpect = ver.val ∧ v.rqSend = cur.at.val ∧
      v.rqNonce = cur.nonce.val ∧ 1 ≤ cur.nonce.val ∧ ver.val < U64.max ∧ v.obsValid = false ∧
      PendR pending v
  | .RenewResolving f ver l cur pending _, v =>
      v.phase = .holding ∧ v.holds = true ∧ v.myFence = f.val ∧ v.myVer = ver.val ∧ v.stamp = l.val ∧
      v.rq = .empty ∧ v.rd ≠ .empty ∧ v.rqSend = cur.at.val ∧ v.rqNonce = cur.nonce.val ∧
      1 ≤ cur.nonce.val ∧ v.obsValid = false ∧ PendR pending v
  | .Releasing, v =>
      v.phase = .releasing ∧ v.rq ≠ .empty ∧ v.rd = .empty ∧ v.holds = false ∧ v.obsValid = false ∧
      v.pendValid = false

/-- A record as one of the model's response slots holds it, seen by client
`c`. Records the protocol writes have version at least 1. -/
def RecR (c : Client) : Option LockCore.Record → Bool → Nat → Nat → Bool → Nat → Prop
  | none, _, _, ver, rel, _ => ver = 0 ∧ rel = true
  | some x, mine, fence, ver, rel, writer =>
      mine = decide (x.owner = c) ∧ fence = x.fence.val ∧ ver = x.version.val ∧ rel = x.released ∧
      writer = x.writer.val ∧ 1 ≤ x.version.val

/-- The model's response slots hold what the event carries. -/
def E (c : Client) : LockCore.Event → View → Prop
  | .ReadDone r, v => v.rd = .answered ∧ RecR c r v.rdMine v.rdFence v.rdVer v.rdRel v.rdWriter
  | .ReadFailed, v => v.rd ≠ .empty
  | .CasOk, v => v.rq = .answered ∧ v.rsOk = true
  | .CasConflict r, v =>
      v.rq = .answered ∧ v.rsOk = false ∧ RecR c r v.rsMine v.rsFence v.rsVer v.rsRel v.rsWriter
  | .CasUnknown, _ => True
  | .Wake, _ => True
  | .Acquire _, _ => True
  | .Renew, _ => True
  | .Release, _ => True

/-- The model client sent what the core's command asks for, at time `now`. -/
def CmdR (cmd : LockCore.Command) (v : View) (now : Nat) : Prop :=
  match cmd with
  | .Read => v.rd = .inflight ∧ v.rdSend = now
  | .Cas e r =>
      v.rq = .inflight ∧ v.rqExpect = verN e ∧ v.rqFence = r.fence.val ∧ v.rqNonce = r.writer.val ∧
      v.rqSend = now ∧ (r.released = true ↔ v.rqKind = .rel)
  | .Acquired f => v.holds = true ∧ v.myFence = f.val
  | .NotAcquired => v.phase = .idle
  | .Lost => v.phase = .idle
  | .Released => v.phase = .idle
  | .NotReleased => v.phase = .idle
  | .Expired => v.phase = .idle
  | _ => True

/-- The protocol configuration the Rust core implements: every design flag
on, the model's waiter timeout equal to the configured lease, and the model's
version bound out of reach of a `u64`. -/
structure Good (th : VT) (cfg : LockCore.Config) : Prop where
  waitFromReceive : th.waitFromReceive = true
  stampAtSend : th.stampAtSend = true
  resolveByWriter : th.resolveByWriter = true
  checkWriter : th.checkWriterOnConflict = true
  waitMin : th.waitMin = cfg.lease.val
  maxVer : ∀ x : Std.U64, x.val + 1 < th.maxVer

/-- The refinement postcondition for a core step from model state `s`: some
sequence of client-`c` model actions reaches `s'`, which relates to the
core's new state and carries out its command, at the same model time. -/
def Sim (th : VT) (c : Client) (s : VS) (res : LockCore.State × LockCore.Command) : Prop :=
  ∃ s', Steps th c s s' ∧ R res.1 (view s' c) ∧ CmdR res.2 (view s' c) s'.now ∧ s'.now = s.now

theorem Sim.stutter {th c s} {rs : LockCore.State} {cmd : LockCore.Command}
    (hR : R rs (view s c)) (hc : CmdR cmd (view s c) s.now) : Sim th c s (rs, cmd) :=
  ⟨s, Relation.ReflTransGen.refl, hR, hc, rfl⟩

theorem Sim.single {th c s s'} {res : LockCore.State × LockCore.Command}
    (ha : ClientAct th c s s') (hR : R res.1 (view s' c)) (hc : CmdR res.2 (view s' c) s'.now)
    (hn : s'.now = s.now) : Sim th c s res :=
  ⟨s', Relation.ReflTransGen.single ha, hR, hc, hn⟩

/-- Prefix a model step to a simulation. -/
theorem Sim.cons {th c s s₁} {res : LockCore.State × LockCore.Command}
    (ha : ClientAct th c s s₁) (hn : s₁.now = s.now) (h : Sim th c s₁ res) : Sim th c s res := by
  obtain ⟨s', h1, h2, h3, h4⟩ := h
  exact ⟨s', Relation.ReflTransGen.head ha h1, h2, h3, h4.trans hn⟩

/-! ## Exact results of the core's helpers -/

open LockCore

theorem same_version_eq (a b : Option Std.U64) : same_version a b = ok (decide (a = b)) := by
  unfold same_version
  cases a <;> cases b <;> simp

/-- The observation `observe` builds, as a plain function. -/
def observeP (r : Option Record) (prev : Option Observation) (now : Std.U64) : Observation :=
  let version := r.map (·.version)
  let released := match r with | none => true | some x => x.released
  { version, released,
    «at» := match prev with
      | some p => if p.version = version then p.at else now
      | none => now }

theorem observe_eq (r : Option Record) (prev : Option Observation) (now : Std.U64) :
    LockCore.observe r prev now = ok (observeP r prev now) := by
  unfold LockCore.observe observeP
  cases r <;> cases prev <;> simp [same_version_eq] <;> split <;> simp_all

def writtenByP (me : Std.U64) (r : Record) (s : Sent) : Bool :=
  decide (r.owner = me ∧ r.released = false ∧ r.writer = s.nonce)

/-- `own_write`, as a plain function. -/
def ownWriteP (me : Std.U64) (r : Record) (cur : Sent) (pending : Option Sent) : Option Std.U64 :=
  if writtenByP me r cur then some cur.at
  else match pending with
    | some p => if writtenByP me r p then some p.at else none
    | none => none

theorem own_write_eq (me : Std.U64) (r : Record) (cur : Sent) (pending : Option Sent) :
    own_write me r cur pending = ok (ownWriteP me r cur pending) := by
  unfold own_write written_by ownWriteP writtenByP
  by_cases h1 : r.owner = me <;> by_cases h2 : r.released = true <;>
    by_cases h3 : r.writer = cur.nonce <;> simp_all <;>
    cases pending <;> simp_all <;> split <;> simp_all

/-- `landed`, as a plain function. -/
def landedP (me : Std.U64) (r : Record) (pending : Option Sent) : Option Std.U64 :=
  match pending with
  | some p => if writtenByP me r p then some p.at else none
  | none => none

theorem landed_eq (me : Std.U64) (r : Record) (pending : Option Sent) :
    landed me r pending = ok (landedP me r pending) := by
  unfold landed written_by landedP writtenByP
  cases pending with
  | none => simp
  | some p =>
    by_cases h1 : r.owner = me <;> by_cases h2 : r.released = true <;>
      by_cases h3 : r.writer = p.nonce <;> simp_all

end LockRefinement
