/-
Runs with several Rust cores at once.

`Run` puts one core in the model, as client `c`, and lets the model play
every other client. `MultiRun` puts a core at every client in `Cores`, each
with its own configuration, and lets the model play the store, the network,
the clock and the clients outside `Cores`. A step of one core is followed by
that client's own model actions; to every other core, those are environment
actions (`EnvAct`: actions of another client). So a `MultiRun` projects onto
a `Run` for each of its cores (`multiRun_run`), and every result about runs
applies to all of them at once: each core stays related to its client
(`multiRun_R`), every model state is reachable (`multiRun_reachable`), and P2,
P3 and P4 hold throughout (`multiRun_fencing`, `multiRun_owner_only`).
-/
import LockRefinement.Invariants

open Aeneas Aeneas.Std Result
open Veil LockProtocol

namespace LockRefinement

/-- The joint system with a Rust core at every client in `Cores`, client `c`
running with configuration `cfg c`.

* `init`: fresh cores and an initial model state.
* `env`: the model takes an action that is no core's own: a model action
  that is an environment action for every core.
* `core`: the core at `c ∈ Cores` takes a step exactly as in `Run.core`, and
  the model follows by `c`'s own actions.
* `restart`: the process at `c ∈ Cores` restarts with a fresh core, and the
  model takes `crash` for `c`. -/
inductive MultiRun (th : VT) (cfg : Client → LockCore.Config) (Cores : Client → Prop) :
    (Client → LockCore.State) → VS → Prop
  | init {s : VS} : Sys.init th s → MultiRun th cfg Cores (fun _ => .Idle) s
  | env {rs : Client → LockCore.State} {s s' : VS} :
      MultiRun th cfg Cores rs s → Sys.next th s s' → (∀ c, Cores c → EnvAct th c s s') →
      MultiRun th cfg Cores rs s'
  | core {rs : Client → LockCore.State} {c : Client} {rs' : LockCore.State}
      {cmd : LockCore.Command} {s s' : VS} {ev : LockCore.Event} {now nonce : Std.U64} :
      MultiRun th cfg Cores rs s → Cores c → E c ev (view s c) → s.now = now.val →
      s.nonceCtr = nonce.val → LockCore.step (cfg c) c (rs c) ev now nonce = ok (rs', cmd) →
      Steps th c s s' → R rs' (view s' c) → CmdR cmd (view s' c) s'.now → s'.now = s.now →
      MultiRun th cfg Cores (Function.update rs c rs') s'
  | restart {rs : Client → LockCore.State} {c : Client} {s s' : VS} :
      MultiRun th cfg Cores rs s → Cores c → Crash th c s s' →
      MultiRun th cfg Cores (Function.update rs c .Idle) s'

section
variable {th : VT} {cfg : Client → LockCore.Config} {Cores : Client → Prop}

/-- Another client's own steps are environment steps for core `c`. -/
theorem run_other_steps {c d : Client} {rc : LockCore.State} {s s' : VS} (hne : d ≠ c)
    (h : Steps th d s s') (hr : Run th (cfg c) c rc s) : Run th (cfg c) c rc s' := by
  induction h with
  | refl => exact hr
  | tail _ ha ih => exact .env ih (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hne, ha⟩)))))))

/-- **Every core of a multi-core run is on a run of its own.** -/
theorem multiRun_run {rs : Client → LockCore.State} {s : VS} (h : MultiRun th cfg Cores rs s) :
    ∀ c, Cores c → Run th (cfg c) c (rs c) s := by
  induction h with
  | init hi => intro c _; exact .init hi
  | env _ _ henv ih => intro c hc; exact .env (ih c hc) (henv c hc)
  | @core rs d rs' cmd s s' ev now nonce _ hd hE hnow hn hst hs hR hC hnw ih =>
    intro c hc
    by_cases hcd : c = d
    · subst hcd
      simp only [Function.update_self]
      exact .core (ih c hc) hE hnow hn hst hs hR hC hnw
    · simp only [Function.update_of_ne hcd]
      exact run_other_steps (Ne.symm hcd) hs (ih c hc)
  | @restart rs d s s' _ hd hcr ih =>
    intro c hc
    by_cases hcd : c = d
    · subst hcd
      simp only [Function.update_self]
      exact .restart (ih c hc) hcr
    · simp only [Function.update_of_ne hcd]
      exact .env (ih c hc)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨d, Ne.symm hcd, ClientAct.ofCrash th d hcr⟩)))))))

/-- Along every multi-core run, every core is related to its client. -/
theorem multiRun_R {rs : Client → LockCore.State} {s : VS} (h : MultiRun th cfg Cores rs s)
    {c : Client} (hc : Cores c) : R (rs c) (view s c) :=
  run_R (multiRun_run h c hc)

/-- Every model state on a multi-core run is reachable, with or without
cores. -/
theorem multiRun_reachable (hA : Sys.assumptions th) {rs : Client → LockCore.State} {s : VS}
    (h : MultiRun th cfg Cores rs s) : Sys.reachable th s := by
  induction h with
  | init hi => exact .init _ hA hi
  | env _ hn _ ih => exact .step _ _ ih hn
  | core _ _ _ _ _ _ hs _ _ _ ih => exact steps_reachable hs ih
  | @restart rs d s s' _ _ hcr ih => exact .step _ _ ih (clientAct_next (ClientAct.ofCrash th d hcr))

/-- **P2 and P3 along every multi-core run.** -/
theorem multiRun_fencing (hrow : th.fencedLocksRow = true) {rs : Client → LockCore.State}
    {s : VS} (h : MultiRun th cfg Cores rs s) : s.fenceDecreased = false ∧ s.resBad = false :=
  reachable_fencing (multiRun_reachable (sys_assumptions_iff.mpr hrow) h)

/-- **P4 along every multi-core run.** -/
theorem multiRun_owner_only (hrow : th.fencedLocksRow = true) {rs : Client → LockCore.State}
    {s : VS} (h : MultiRun th cfg Cores rs s) : LockProtocol.owner_only th s :=
  reachable_owner_only (multiRun_reachable (sys_assumptions_iff.mpr hrow) h)

/-- Every core's lease check, along a multi-core run, implies the model's
`valid` for its client. -/
theorem multiRun_is_valid {rs : Client → LockCore.State} {s : VS} {c : Client}
    (h : MultiRun th cfg Cores rs s) (hc : Cores c) (hhold : th.holdMax = (cfg c).hold.val)
    {now : Std.U64} (hnow : s.now = now.val) :
    LockCore.is_valid (cfg c) (rs c) now ⦃ b => b = true → s.holds c = true ∧ s.now ≤ s.stamp c + th.holdMax ⦄ :=
  is_valid_sim hhold (multiRun_R h hc) hnow

end

end LockRefinement
