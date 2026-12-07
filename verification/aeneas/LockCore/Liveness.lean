/-
Liveness of the driver's retries, over the timing functions the core
decides (`Proofs.lean`, "Timing").

`store_back_seen`: while reads fail they are retried as `retry_at` says; if
the store answers every read from some time `b` on, and `b` is at least two
answers before the deadline (the end of the hold window while a heartbeat
is resolved, or an acquisition's deadline), a read is sent at or after `b`
early enough to be answered by the deadline. So a holder whose store comes
back two answers before its hold window ends resolves its heartbeat before
the lease runs out (issue #20), and a waiter sees the store before its
deadline.

That the driver sends what the core asks at the time `retry_at` gives, and
that the store's answers arrive within `rpc`, are outside this file, as in
`Takeover.lean`.
-/
import LockCore.Proofs

open Aeneas Aeneas.Std Result
set_option Aeneas.Deprecated.progressWarning false
namespace LockCore

/-- A retry with a delay of at least 1 ms goes out after the failure it
follows, when there is time left before the deadline. -/
theorem retry_at_advances (now delay d rpc : Std.U64) (hdel : 1 ≤ delay.val)
    (hroom : now.val + rpc.val < d.val) :
    retry_at now delay (some d) rpc ⦃ r => ∃ t, r = .At t ∧ now.val < t.val ∧ t.val + rpc.val ≤ d.val ⦄ := by
  unfold retry_at
  progress as ⟨a, ha⟩
  have h1 : ¬ now > d := by scalar_tac
  simp only [h1, ↓reduceIte]
  progress as ⟨last, hl⟩
  split
  · simp only [WP.spec_ok]; exact ⟨a, rfl, by sat_tac, by sat_tac⟩
  · split
    · simp only [WP.spec_ok]; exact ⟨last, rfl, by sat_tac, by sat_tac⟩
    · exfalso; sat_tac

namespace Liveness

/-- One retry as the driver makes it: a read sent at `s` failed, the
failure was seen at `a ∈ [s, s + rpc]`, and the next read goes out at `t`,
the time `retry_at` gives for a delay of at least 1 ms (the driver's
backoff is at least 1 ms). -/
def RetryStep (d rpc : Std.U64) (s : Nat) (t : Std.U64) : Prop :=
  ∃ a delay : Std.U64, s ≤ a.val ∧ a.val ≤ s + rpc.val ∧ 1 ≤ delay.val ∧
    retry_at a delay (some d) rpc = ok (.At t)

theorem retry_step_ok {d rpc : Std.U64} {b s : Nat} {t : Std.U64} (hb : b + 2 * rpc.val ≤ d.val)
    (hs : s < b) (h : RetryStep d rpc s t) : s < t.val ∧ t.val + rpc.val ≤ d.val := by
  obtain ⟨a, delay, h1, h2, h3, h4⟩ := h
  have := retry_at_advances a delay d rpc h3 (by omega)
  rw [h4] at this
  simp only [WP.spec_ok] at this
  obtain ⟨t', ht', h5, h6⟩ := this
  simp only [Retry.At.injEq] at ht'
  subst ht'
  exact ⟨by omega, h6⟩

/-- **A store that comes back in time is seen (issue #20, at run level).**
Reads are retried while they fail, each as `retry_at` says. If the store
answers every read sent from `b` on, and `b` is at least two answers before
the deadline `d` (the end of the hold window while a heartbeat is
resolved, or an acquisition's deadline), then some read is sent at or
after `b` and early enough to be answered by `d`: the core sees the store
before it gives up. -/
theorem store_back_seen {d rpc : Std.U64} {b : Nat} (hb : b + 2 * rpc.val ≤ d.val)
    (send : Nat → Std.U64) (h0 : (send 0).val < b)
    (hstep : ∀ i, (send i).val < b → RetryStep d rpc (send i).val (send (i + 1))) :
    ∃ i, b ≤ (send i).val ∧ (send i).val + rpc.val ≤ d.val := by
  -- Every read sent before `b` is followed by a later one answerable by `d`;
  -- times only grow, so one is sent at or after `b`.
  have key : ∀ k i, b - (send i).val = k → (send i).val < b →
      ∃ j, b ≤ (send j).val ∧ (send j).val + rpc.val ≤ d.val := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hk hi
      obtain ⟨hlt, hle⟩ := retry_step_ok hb hi (hstep i hi)
      by_cases hn : b ≤ (send (i + 1)).val
      · exact ⟨i + 1, hn, hle⟩
      · exact ih (b - (send (i + 1)).val) (by omega) (i + 1) rfl (by omega)
  exact key _ 0 rfl h0

end Liveness
end LockCore
