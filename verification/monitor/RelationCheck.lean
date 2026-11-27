/-
Checks the model monitor's `R`, `E` and `CmdR` (crates/lock-sim/src/monitor.rs)
against the definitions the refinement proof uses
(verification/refinement/LockRefinement/Relation.lean).

The monitor writes samples (`write_relation_samples` in
crates/lock-sim/tests/monitor.rs): an evaluation of one relation, in the
model's terms, with the monitor's verdict. This file evaluates the Lean
definition on each sample, in the interpreter, and fails if any verdict
differs. scripts/check-monitor-relation.sh runs both.

A sample line is `<verdict> <relation> | <view>`, where the relation is one of

  R <core state>
  E <owner> <event>
  C <now> <command>

and the view is the 31 fields of `LockRefinement.View`, in order. Records are
`owner fence version released writer`; options are `N` or `S <value>`; a
`Sent` is `nonce at`; an `Observation` is `version released at`.
-/
import LockRefinement.Relation

open Aeneas Aeneas.Std LockProtocol LockRefinement

namespace LockMonitorCheck

/-! ## The relations are decidable -/

instance optForallDec {α} (o : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ x, o = some x → P x) :=
  match o with
  | none => isTrue (fun _ h => by cases h)
  | some y =>
    if h : P y then isTrue (fun x hx => by cases hx; exact h)
    else isFalse (fun H => h (H y rfl))

instance (o : Option LockCore.Observation) (v : View) : Decidable (ObsR o v) := by
  cases o <;> unfold ObsR <;> infer_instance
instance (p : Option LockCore.Sent) (v : View) : Decidable (PendR p v) := by
  cases p <;> unfold PendR <;> infer_instance
instance (rs : LockCore.State) (v : View) : Decidable (R rs v) := by
  cases rs <;> unfold R <;> infer_instance
instance (c : Client) (r : Option LockCore.Record) (m : Bool) (f ver : Nat) (rel : Bool) (w : Nat) :
    Decidable (RecR c r m f ver rel w) := by
  cases r <;> unfold RecR <;> infer_instance
instance (c : Client) (ev : LockCore.Event) (v : View) : Decidable (E c ev v) := by
  cases ev <;> unfold E <;> infer_instance
instance (cmd : LockCore.Command) (v : View) (now : Nat) : Decidable (CmdR cmd v now) := by
  cases cmd <;> unfold CmdR <;> infer_instance

/-! ## Parsing -/

abbrev P := StateT (List String) (Except String)

def tok : P String := do
  match ← get with
  | t :: ts => set ts; pure t
  | [] => throw "unexpected end of line"

def nat : P Nat := do
  let t ← tok
  match t.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {t}"

def u64 : P Std.U64 := do
  let n ← nat
  match UScalar.tryMkOpt .U64 n with
  | some x => pure x
  | none => throw s!"out of u64 range: {n}"

def bool : P Bool := do
  match ← tok with
  | "0" => pure false
  | "1" => pure true
  | t => throw s!"not a bool: {t}"

def opt {α} (p : P α) : P (Option α) := do
  match ← tok with
  | "N" => pure none
  | "S" => some <$> p
  | t => throw s!"not an option: {t}"

def sent : P LockCore.Sent := do
  let nonce ← u64
  let t ← u64
  pure { nonce, «at» := t }

def obs : P LockCore.Observation := do
  let version ← opt u64
  let released ← bool
  let t ← u64
  pure { version, released, «at» := t }

def record : P LockCore.Record := do
  let owner ← u64
  let fence ← u64
  let version ← u64
  let released ← bool
  let writer ← u64
  pure { owner, fence, version, released, writer }

def state : P LockCore.State := do
  match ← tok with
  | "Idle" => pure .Idle
  | "Reading" => return .Reading (← u64) (← opt obs) (← opt sent)
  | "Waiting" => return .Waiting (← u64) (← obs) (← opt sent)
  | "Writing" => return .Writing (← u64) (← u64) (← sent) (← opt sent)
  | "Resolving" => return .Resolving (← u64) (← u64) (← sent) (← opt sent)
  | "Holding" => return .Holding (← u64) (← u64) (← u64) (← opt sent)
  | "Renewing" => return .Renewing (← u64) (← u64) (← u64) (← sent) (← opt sent) (← bool)
  | "RenewResolving" => return .RenewResolving (← u64) (← u64) (← u64) (← sent) (← opt sent) (← bool)
  | "Releasing" => pure .Releasing
  | t => throw s!"not a state: {t}"

def event : P LockCore.Event := do
  match ← tok with
  | "Acquire" => return .Acquire (← u64)
  | "ReadDone" => return .ReadDone (← opt record)
  | "ReadFailed" => pure .ReadFailed
  | "CasOk" => pure .CasOk
  | "CasConflict" => return .CasConflict (← opt record)
  | "CasUnknown" => pure .CasUnknown
  | "Wake" => pure .Wake
  | "Renew" => pure .Renew
  | "Release" => pure .Release
  | t => throw s!"not an event: {t}"

def command : P LockCore.Command := do
  match ← tok with
  | "Nothing" => pure .Nothing
  | "Read" => pure .Read
  | "Cas" => return .Cas (← opt u64) (← record)
  | "SleepUntil" => return .SleepUntil (← u64)
  | "Acquired" => return .Acquired (← u64)
  | "NotAcquired" => pure .NotAcquired
  | "Lost" => pure .Lost
  | "Released" => pure .Released
  | "NotReleased" => pure .NotReleased
  | "Expired" => pure .Expired
  | t => throw s!"not a command: {t}"

def phase : P ph_IndT := do
  match ← tok with
  | "idle" => pure .idle
  | "reading" => pure .reading
  | "waiting" => pure .waiting
  | "acquiring" => pure .acquiring
  | "holding" => pure .holding
  | "releasing" => pure .releasing
  | t => throw s!"not a phase: {t}"

def slot : P slot_IndT := do
  match ← tok with
  | "empty" => pure .empty
  | "inflight" => pure .inflight
  | "answered" => pure .answered
  | t => throw s!"not a slot: {t}"

def kind : P wk_IndT := do
  match ← tok with
  | "acq" => pure .acq
  | "hb" => pure .hb
  | "rel" => pure .rel
  | t => throw s!"not a write kind: {t}"

def view : P View := do
  return {
    phase := ← phase, holds := ← bool, stamp := ← nat, myFence := ← nat, myVer := ← nat,
    obsValid := ← bool, obsVer := ← nat, obsRel := ← bool, obsTime := ← nat,
    pendValid := ← bool, pendNonce := ← nat, pendSend := ← nat,
    rq := ← slot, rqKind := ← kind, rqExpect := ← nat, rqFence := ← nat, rqSend := ← nat,
    rqNonce := ← nat, rsOk := ← bool, rsMine := ← bool, rsFence := ← nat, rsVer := ← nat,
    rsRel := ← bool, rsWriter := ← nat, rd := ← slot, rdSend := ← nat, rdMine := ← bool,
    rdFence := ← nat, rdVer := ← nat, rdRel := ← bool, rdWriter := ← nat }

def expectBar : P Unit := do
  let t ← tok
  unless t == "|" do throw s!"expected | but found {t}"

/-- The Lean verdict on one sample line, and the monitor's. -/
def sample : P (Bool × Bool × String) := do
  let mon ← bool
  let rel ← tok
  match rel with
  | "R" =>
    let rs ← state; expectBar; let v ← view
    return (decide (R rs v), mon, rel)
  | "E" =>
    let c ← u64; let ev ← event; expectBar; let v ← view
    return (decide (E c ev v), mon, rel)
  | "C" =>
    let now ← nat; let cmd ← command; expectBar; let v ← view
    return (decide (CmdR cmd v now), mon, rel)
  | t => throw s!"not a relation: {t}"

def run (path : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  let mut agree : Std.HashMap (String × Bool) Nat := {}
  let mut bad : Array String := #[]
  for line in lines do
    match (sample.run (line.splitOn " " |>.filter (· ≠ ""))) with
    | .error e => throw <| IO.userError s!"cannot parse ({e}): {line}"
    | .ok ((lean, mon, rel), rest) =>
      unless rest.isEmpty do throw <| IO.userError s!"trailing fields: {line}"
      if lean == mon then
        agree := agree.insert (rel, lean) (agree.getD (rel, lean) 0 + 1)
      else
        bad := bad.push s!"Lean {lean}, monitor {mon}: {line}"
  for ((rel, v), n) in agree.toList.toArray.qsort (fun a b => toString a.1 < toString b.1) do
    IO.println s!"{rel} {if v then "holds" else "fails"}: {n} samples agree"
  unless bad.isEmpty do
    for b in bad.toList.take 20 do IO.eprintln b
    throw <| IO.userError s!"{bad.size} of {lines.size} samples disagree with Relation.lean"
  IO.println s!"all {lines.size} samples agree with Relation.lean"

end LockMonitorCheck

#eval show IO Unit from do
  let some path ← IO.getEnv "LOCK_MONITOR_SAMPLES"
    | throw <| IO.userError "set LOCK_MONITOR_SAMPLES to the samples file"
  LockMonitorCheck.run path
