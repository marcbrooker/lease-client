/-
From a store adapter's `cas` answer to the refinement's event hypothesis `E`.

The run theorems (`Runs.lean`) hold for every run in which each event the
core receives satisfies `E`: the model's response slots hold what the event
says. For a conditional write, the event comes from a store adapter, which
decides it with `lock_core::cas_outcome` from what the write answered and
what reading the record back gave (docs/spec.md 1.4). This module shows that
the event `cas_outcome` leads to satisfies `E`, given one assumption about
the adapter, stated in the model's terms (`Honest`):

* the model's write has been answered (`rq = answered`);
* an "applied" answer is a response in which the model's write applied
  (`rsOk = true`);
* a "not applied" answer, certain or not, is a response in which it did not
  (`rsOk = false`). For an uncertain one whose write did land (a DSQL error
  after the commit, a retried DynamoDB request), that is the model's
  `sdkRetry`: the store applied the write, and the response the client sees
  failed its condition against it;
* a record read back is the record in the response slot (`RecR`).

`Honest` is where the formal chain meets the real services: it is part of
assumption A5 and of each adapter's mapping of its errors to answers, which
the answer-sequence tests check (`every_cas_outcome_keeps_its_promise`).

`Fatal` leads to no event: the driver ends the session, which a run already
allows as a restart (`Run.restart`).
-/
import LockRefinement.Relation

open Aeneas Aeneas.Std Result
open LockProtocol

namespace LockRefinement

/-- The record an adapter read back, if it got one. -/
def recordOf : LockCore.ReadBack → Option LockCore.Record
  | .Record r => r
  | _ => none

/-- The event the driver hands the core for a `cas` verdict (`none` for
`Fatal`: the session ends). A `Conflict` carries the record read back. -/
def casEvent : LockCore.CasVerdict → LockCore.ReadBack → Option LockCore.Event
  | .Ok, _ => some .CasOk
  | .Conflict, back => some (.CasConflict (recordOf back))
  | .Unknown, _ => some .CasUnknown
  | .Fatal, _ => none

/-- The adapter's answers agree with client `c`'s response slots in the
model (see the module comment). -/
structure Honest (c : Client) (v : View) (write : LockCore.WriteAnswer)
    (back : LockCore.ReadBack) : Prop where
  answered : v.rq = .answered
  applied : write = .Applied → v.rsOk = true
  notApplied : ∀ certain, write = .NotApplied certain → v.rsOk = false
  record : ∀ r, back = .Record r → RecR c r v.rsMine v.rsFence v.rsVer v.rsRel v.rsWriter

/-- **An adapter's `cas` gives the core only events `E` allows.** For an
honest adapter, whatever `cas_outcome` decides, the event it leads to
satisfies the refinement's event hypothesis, so `run_core` applies to it. -/
theorem cas_outcome_E {c : Client} {v : View} (expect : Option Std.U64)
    (write : LockCore.WriteAnswer) (back : LockCore.ReadBack) (h : Honest c v write back) :
    LockCore.cas_outcome expect write back ⦃ verdict =>
      ∀ ev, casEvent verdict back = some ev → E c ev v ⦄ := by
  apply WP.spec_mono (LockCore.cas_outcome_spec expect write back)
  rintro verdict ⟨hok, hconf, -⟩ ev hev
  cases verdict with
  | Ok =>
    simp [casEvent] at hev; subst hev
    exact ⟨h.answered, h.applied (hok.mp rfl)⟩
  | Conflict =>
    simp [casEvent] at hev; subst hev
    obtain ⟨⟨certain, hw⟩, cur, hb, -⟩ := hconf rfl
    subst hb
    exact ⟨h.answered, h.notApplied certain hw, h.record cur rfl⟩
  | Unknown =>
    simp [casEvent] at hev; subst hev
    trivial
  | Fatal => simp [casEvent] at hev

end LockRefinement
