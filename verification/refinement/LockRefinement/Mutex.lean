/-
P1 and P5 along every run of the Rust core.

`p1_p5_invariant` states the two clauses of the P1 and P5 invariant the run
theorems use: `mutex`, guarded by the four settings the Rust core uses
(`holdMax < waitMin`, leases from send times, waiting from read responses,
resolving by writer), and `spurious_loss`, guarded by
`checkWriterOnConflict`. It is proved in Lean, about `Sys`, the transition
system the refinement uses: `reachable_p1` (LockRefinement/P1) shows the
whole P1 and P5 invariant holds in every reachable state, and
`mutex_of_inv` derives `mutex` from its `lease_gone` clause.
-/
import LockRefinement.MultiRuns
import LockRefinement.P1.Reachable

open Aeneas Aeneas.Std Result
open Veil LockProtocol

namespace LockRefinement

/-- **The P1 and P5 invariant**, proved in Lean (`reachable_p1`). In every
reachable state of the model: if the hold window is shorter than the wait
and the three P7 rules are on, no two clients hold a lease they judge valid
(P1); and if clients check the writer on a conflict, no client has
concluded it lost a lock held by a write it can know is its own (P5). -/
theorem p1_p5_invariant {th : VT} {s : VS} (h : Sys.reachable th s) :
    (th.holdMax < th.waitMin ∧ th.stampAtSend = true ∧ th.waitFromReceive = true ∧
        th.resolveByWriter = true →
      ∀ C D : Client, s.holds C = true ∧ s.now ≤ s.stamp C + th.holdMax ∧
        s.holds D = true ∧ s.now ≤ s.stamp D + th.holdMax → C = D) ∧
    (th.checkWriterOnConflict = true → s.lostWrongly = false) := by
  have hp := reachable_p1 h
  refine ⟨fun hset => mutex_of_inv hp hset, fun hc => ?_⟩
  have := hp.spurious_loss hc
  simpa using this

section
variable {th : VT}

/-- The P1 settings follow from `Good` and a hold window shorter than the
lease (which `holdSafe_lt_lease` proves of the core's). -/
theorem p1_settings {cfg : LockCore.Config} (hg : Good th cfg) (hhold : th.holdMax = cfg.hold.val)
    (hlt : cfg.hold.val < cfg.lease.val) :
    th.holdMax < th.waitMin ∧ th.stampAtSend = true ∧ th.waitFromReceive = true ∧
      th.resolveByWriter = true :=
  ⟨by rw [hhold, hg.waitMin]; exact hlt, hg.stampAtSend, hg.waitFromReceive, hg.resolveByWriter⟩

/-- **P1 along every run of the Rust core**. If the core
judges its lease valid at the model's time, no other client of the model
holds a lease it judges valid. -/
theorem run_mutex {cfg : LockCore.Config} {c : Client} {rs : LockCore.State} {s : VS}
    (hg : Good th cfg) (hrow : th.fencedLocksRow = true) (hhold : th.holdMax = cfg.hold.val)
    (hlt : cfg.hold.val < cfg.lease.val) (h : Run th cfg c rs s) {now : Std.U64}
    (hnow : s.now = now.val) :
    LockCore.is_valid cfg rs now ⦃ b => b = true →
      ∀ D : Client, s.holds D = true ∧ s.now ≤ s.stamp D + th.holdMax → D = c ⦄ := by
  have hr := run_reachable (sys_assumptions_iff.mpr hrow) h
  apply WP.spec_mono (is_valid_sim hhold (run_R h) hnow)
  intro b hb hbt D hD
  exact ((p1_p5_invariant hr).1 (p1_settings hg hhold hlt) D c ⟨hD.1, hD.2, (hb hbt).1, (hb hbt).2⟩)

/-- **P5 along every run of the Rust core**. -/
theorem run_no_spurious_loss {cfg : LockCore.Config} {c : Client} {rs : LockCore.State} {s : VS}
    (hg : Good th cfg) (hrow : th.fencedLocksRow = true) (h : Run th cfg c rs s) :
    s.lostWrongly = false :=
  (p1_p5_invariant (run_reachable (sys_assumptions_iff.mpr hrow) h)).2 hg.checkWriter

/-- **P1 between Rust cores**. Along a run with several
cores sharing the hold window, two cores that both judge their leases valid
at the model's time are the same core. -/
theorem multiRun_mutex {cfg : Client → LockCore.Config} {Cores : Client → Prop}
    {rs : Client → LockCore.State} {s : VS} {c₁ c₂ : Client} (hc₁ : Cores c₁) (hc₂ : Cores c₂)
    (hg : Good th (cfg c₁)) (hrow : th.fencedLocksRow = true)
    (hhold : ∀ c, Cores c → th.holdMax = (cfg c).hold.val)
    (hlt : (cfg c₁).hold.val < (cfg c₁).lease.val) (h : MultiRun th cfg Cores rs s)
    {now : Std.U64} (hnow : s.now = now.val)
    (h₁ : LockCore.is_valid (cfg c₁) (rs c₁) now = ok true)
    (h₂ : LockCore.is_valid (cfg c₂) (rs c₂) now = ok true) : c₁ = c₂ := by
  have hr := multiRun_reachable (sys_assumptions_iff.mpr hrow) h
  have v₁ := multiRun_is_valid h hc₁ (hhold c₁ hc₁) hnow
  have v₂ := multiRun_is_valid h hc₂ (hhold c₂ hc₂) hnow
  rw [h₁] at v₁; rw [h₂] at v₂
  simp only [WP.spec_ok] at v₁ v₂
  obtain ⟨a₁, b₁⟩ := v₁ trivial
  obtain ⟨a₂, b₂⟩ := v₂ trivial
  exact (p1_p5_invariant hr).1 (p1_settings hg (hhold c₁ hc₁) hlt) c₁ c₂ ⟨a₁, b₁, a₂, b₂⟩

/-- **P5 along every multi-core run**. -/
theorem multiRun_no_spurious_loss {cfg : Client → LockCore.Config} {Cores : Client → Prop}
    {rs : Client → LockCore.State} {s : VS} (hcw : th.checkWriterOnConflict = true)
    (hrow : th.fencedLocksRow = true) (h : MultiRun th cfg Cores rs s) : s.lostWrongly = false :=
  (p1_p5_invariant (multiRun_reachable (sys_assumptions_iff.mpr hrow) h)).2 hcw

end

end LockRefinement
