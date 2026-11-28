/-
P2, P3 and P4 along every run of the Rust core.

`Models.LockClient.Spec` (derived from the Veil model by
scripts/veil_spec.py) declares an inductive invariant for the fencing
properties: P2 (`fence_monotonic`, the store's fence never goes down) and P3
(`fenced_ordered`, fenced writes commit in fence order), P4 (`owner_only`,
a heartbeat or release write the store would apply is by the client the
store names), plus the clauses that make them inductive. Veil proves each verification condition with cvc5
and reconstructs the proof for the Lean kernel, then adds it as a theorem
named `<action>_<clause>` (and `initializer_<clause>` for the initial
states).

Those theorems are stated over each action's `VeilM` program. Here they are
assembled into a statement about the transition system Veil assembles
(`Sys`, the one `run_reachable` speaks of): under the model's one
assumption, the invariant holds in every reachable state
(`reachable_inv`). With `run_reachable`, every model state on a run of the
Rust core satisfies P2 and P3 (`run_fencing`) and P4 (`run_owner_only`).
-/
import LockRefinement.Runs

open Veil LockProtocol

namespace LockRefinement

/-- A verification condition, read as a statement about the action's
transition relation. -/
theorem vc_tr {m : Mode} {ρ σ : Type} {act : VeilM m ρ σ Unit} {A : ρ → Prop}
    {pre post : ρ → σ → Prop} (h : act.meetsSpecificationIfSuccessfulAssuming A pre post)
    {r : ρ} {s s' : σ} (hA : A r) (hpre : pre r s) (ht : act.toTransitionDerived r s s') :
    post r s' := by
  rw [← VeilM.toTransitionDerived_sound] at ht
  have := (Transition.meetsSpecificationIfSuccessful_eq act (fun th st => A th ∧ pre th st) post).mpr h
  exact this r s s' ⟨hA, hpre⟩ ht

open Lean Elab Tactic Meta in
/-- Splits the goal into its conjuncts, looking through reducible
definitions only, so each goal is one invariant clause. -/
partial def splitConj (g : MVarId) : MetaM (List MVarId) := do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``And 2 then
    match ← g.apply (mkConst ``And.intro) with
    | [l, r] => return (← splitConj l) ++ (← splitConj r)
    | _ => throwError "splitConj: unexpected goals from And.intro"
  else
    return [g]

open Lean Elab Tactic Meta in
/-- `vc_close act args* from hA hpre ht` proves `Inv th s'` from the
verification-condition theorems `LockProtocol.act_<clause> … args*`, one
per clause, given the assumption `hA`, the precondition `hpre`, and the
transition `ht` of `act`. -/
elab "vc_close " act:ident args:(ppSpace colGt term:max)* " from " hA:term:max hpre:term:max
    ht:term:max : tactic => do
  let goals ← splitConj (← getMainGoal)
  for g in goals do
    let some clause := (← instantiateMVars (← g.getType)).getAppFn.constName?
      | throwError "vc_close: goal is not an invariant clause: {← g.getType}"
    let thm := mkIdent (`LockProtocol ++ Name.mkSimple s!"{act.getId}_{clause.lastComponentAsString}")
    setGoals [g]
    evalTactic (← `(tactic|
      exact vc_tr ($thm VT VS Client ph_IndT slot_IndT wk_IndT Fam $args*) $hA $hpre $ht))
  setGoals []

/- `Sys` is assembled under `open Classical`, so its decidability instances
are the classical ones. The invariant and the verification-condition
theorems are generic in those instances; using the classical ones from here
on makes every term below match `Sys` syntactically. -/
attribute [local instance 10000] Classical.propDecidable

/-- The conjunction of the model's invariant clauses with P2, P3 and P4. -/
abbrev Inv (th : VT) (s : VS) : Prop :=
  LockProtocol.Invariants VT VS Client ph_IndT slot_IndT wk_IndT Fam th s

set_option maxHeartbeats 4000000 in
/-- **The invariant holds in every reachable state** of the model, under its
one assumption (`fencedLocksRow`, part of `Sys.assumptions`, which
`reachable` requires of its initial state). -/
theorem reachable_inv {th : VT} {s : VS} (h : Sys.reachable th s) : Inv th s := by
  induction h with
  | init s hA hi =>
    -- The initial state is one concrete state; evaluate every clause on it.
    -- (The initial-state verification conditions Veil generates have a
    -- statement Lean cannot instantiate in reasonable time, so they are not
    -- used.)
    simp only [Sys, relationalTransitionSystem, Init] at hi
    unfold initializer.ext.tr at hi
    vsimp
    subst hi
    simp only [Inv, Invariants, invSimp]
    vsimp
  | step s s' hr hn ih =>
    have hA := RelationalTransitionSystem.reachable_assumptions _ _ _ hr
    obtain ⟨l, hl⟩ := hn
    simp only [Sys, relationalTransitionSystem, Next, NextAct] at hl
    cases l with
    | storeApply d => vc_close storeApply d from hA ih hl
    | sdkRetry d => vc_close sdkRetry d from hA ih hl
    | applyZombie d => vc_close applyZombie d from hA ih hl
    | storeRead d => vc_close storeRead d from hA ih hl
    | tick => vc_close tick from hA ih hl
    | startAcquire d => vc_close startAcquire d from hA ih hl
    | recvAcquireRead d => vc_close recvAcquireRead d from hA ih hl
    | retryRead d => vc_close retryRead d from hA ih hl
    | poll d => vc_close poll d from hA ih hl
    | sendAcquire d => vc_close sendAcquire d from hA ih hl
    | recvAcquire d => vc_close recvAcquire d from hA ih hl
    | acquireTimeout d => vc_close acquireTimeout d from hA ih hl
    | recvAcquireResolve d => vc_close recvAcquireResolve d from hA ih hl
    | giveUp d => vc_close giveUp d from hA ih hl
    | sendHeartbeat d => vc_close sendHeartbeat d from hA ih hl
    | recvHeartbeat d => vc_close recvHeartbeat d from hA ih hl
    | heartbeatTimeout d => vc_close heartbeatTimeout d from hA ih hl
    | recvHeartbeatResolve d => vc_close recvHeartbeatResolve d from hA ih hl
    | sendRelease d => vc_close sendRelease d from hA ih hl
    | finishRelease d => vc_close finishRelease d from hA ih hl
    | crash d => vc_close crash d from hA ih hl
    | fencedBegin d => vc_close fencedBegin d from hA ih hl
    | fencedCommit d => vc_close fencedCommit d from hA ih hl

/-- The model's one assumption, in plain terms. -/
theorem sys_assumptions_iff {th : VT} : Sys.assumptions th ↔ th.fencedLocksRow = true := by
  simp [Sys, relationalTransitionSystem, Assumptions, fenced_writes_lock_row, readFrom,
    IsSubReaderOf.readFrom]

/-- **P2 and P3 in every reachable state**: the store's fence has never gone
down, and no fenced write has committed with a fence smaller than an
earlier one's. -/
theorem reachable_fencing {th : VT} {s : VS} (h : Sys.reachable th s) :
    s.fenceDecreased = false ∧ s.resBad = false := by
  have hi := reachable_inv h
  obtain ⟨h2, h3, -⟩ := hi
  simp only [fence_monotonic, fenced_ordered] at h2 h3
  vsimp
  constructor
  · cases hs : s.fenceDecreased <;> simp_all
  · cases hs : s.resBad <;> simp_all

/-- **P2 and P3 along every run of the Rust core.** Run the core as client
`c` inside the model's environment (`Run`): whatever the store, the network,
the clock, the other clients and process restarts do, no model state on the
run has the store's fence gone down or a fenced write committed out of fence
order. The hypothesis is assumption A6 as the model states it: a fenced
write's transaction writes the lock row. -/
theorem run_fencing {th : VT} {cfg : LockCore.Config} {c : Client} {rs : LockCore.State} {s : VS}
    (hrow : th.fencedLocksRow = true) (h : Run th cfg c rs s) :
    s.fenceDecreased = false ∧ s.resBad = false :=
  reachable_fencing (run_reachable (sys_assumptions_iff.mpr hrow) h)

/-- **P4 in every reachable state**: a heartbeat or release write, in flight
or delayed, that the store would apply (the store is at the version it
expects) is by the client the store names, at the store's fence. -/
theorem reachable_owner_only {th : VT} {s : VS} (h : Sys.reachable th s) :
    LockProtocol.owner_only th s := by
  obtain ⟨-, -, h4, -⟩ := reachable_inv h
  exact h4

/-- **P4 along every run of the Rust core**, under the same hypothesis as
`run_fencing`. -/
theorem run_owner_only {th : VT} {cfg : LockCore.Config} {c : Client} {rs : LockCore.State}
    {s : VS} (hrow : th.fencedLocksRow = true) (h : Run th cfg c rs s) :
    LockProtocol.owner_only th s :=
  reachable_owner_only (run_reachable (sys_assumptions_iff.mpr hrow) h)

end LockRefinement
