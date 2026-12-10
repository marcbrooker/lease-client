/-
The retry budget (`lock_core::Budget`): how the driver paces the reads it
retries (README, "Load on the store").

The bucket is counted in tenths of a token, in a `u32`: a full bucket is
100 (10 tokens), a retry costs 10, and each answered request refills 1. The
step theorems state the arithmetic exactly, so no rounding can be lost or
gained. The theorems after them state the rules the README gives: ten
answers buy one token, from any fill (issue #40, where the driver's `f64`
bucket needed eleven); nine do not, from an empty bucket; and a full bucket
pays for exactly ten retries.
-/
import LockCore.Proofs

open Aeneas Aeneas.Std Result
set_option Aeneas.Deprecated.progressWarning false
namespace LockCore

/-- `scalar_tac`, after unfolding `u32::MAX` and `u64::MAX`. -/
macro "sat32_tac" : tactic =>
  `(tactic| ((try simp only [core.num.U32.MAX, U32.rMax, U32.max_eq,
      core.num.U64.MAX, U64.rMax, U64.max_eq] at *) <;> scalar_tac))

/-! ### One step -/

theorem budget_full_spec :
    budget_full ⦃ b => b.tenths.val = 100 ∧ b.streak.val = 0 ⦄ := by
  unfold budget_full
  simp

/-- An answer refills a tenth of a token, up to a full bucket, and ends the
streak; a failure leaves the bucket as it is and lengthens the streak. -/
@[progress]
theorem budget_note_spec (b : Budget) (ok : Bool) :
    budget_note b ok ⦃ r =>
      (ok = true → r.tenths.val = min (b.tenths.val + 1) 100 ∧ r.streak.val = 0) ∧
      (ok = false → r.tenths = b.tenths ∧ r.streak.val = min (b.streak.val + 1) U32.max) ⦄ := by
  unfold budget_note
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split
  · progress as ⟨s, hs⟩
    · sat32_tac
    sat32_tac
  · simp only [WP.spec_ok, IsEmpty.forall_iff, true_and, forall_const]
    sat32_tac
  · progress as ⟨t, ht⟩
    exact ⟨by sat32_tac, by simp, fun h => by simp at h⟩
  · simp only [WP.spec_ok, reduceCtorEq, IsEmpty.forall_iff, and_true, forall_const]
    sat32_tac

/-- A retry may go fast exactly when a whole token is left. -/
@[progress]
theorem has_token_spec (b : Budget) :
    has_token b ⦃ r => (r = true ↔ 10 ≤ b.tenths.val) ⦄ := by
  unfold has_token
  simp only [WP.spec_ok, decide_eq_true_eq]
  scalar_tac

/-- A retry spends one whole token when there is one, and nothing
otherwise; the streak is unchanged. -/
@[progress]
theorem budget_spend_spec (b : Budget) :
    budget_spend b ⦃ r =>
      (10 ≤ b.tenths.val → r.tenths.val = b.tenths.val - 10) ∧
      (b.tenths.val < 10 → r = b) ∧ r.streak = b.streak ⦄ := by
  unfold budget_spend
  split
  · progress as ⟨t, ht⟩
    exact ⟨fun _ => ht, fun h => by scalar_tac⟩
  · simp only [WP.spec_ok, and_true]
    exact ⟨fun h => by scalar_tac, fun _ => trivial⟩

/-- `base` doubled once for each earlier failure in the streak, at most 32
times, saturating at `u64::MAX`. -/
theorem doubled_by (base : Std.U64) (d : Std.U32) (hd : d.val ≤ 32) :
    (do
      let f ← 1#u64 <<< d
      let i ← core.num.U64.MAX / f
      if base > i then ok core.num.U64.MAX else base * f) ⦃ r =>
      r.val = min (base.val * 2 ^ d.val) U64.max ⦄ := by
  have hp : 2 ^ d.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hd
  have hpos : 0 < 2 ^ d.val := Nat.two_pow_pos _
  progress as ⟨f, hf, _⟩
  have hf' : f.val = 2 ^ d.val := by
    rw [hf, Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    have : (2 : Nat) ^ 32 < U64.size := by simp [U64.size, U64.numBits]
    omega
  progress as ⟨i, hi⟩
  have hmax : U64.rMax = U64.max := by simp [U64.rMax, U64.max_eq]
  have hmax' : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.rMax, U64.max_eq]
  split
  · simp only [WP.spec_ok]
    rename_i hgt
    have hgt' : U64.max / 2 ^ d.val < base.val := by
      have h2 : i.val < base.val := by scalar_tac
      rw [hi, hmax, hf'] at h2; exact h2
    have : U64.max < base.val * 2 ^ d.val := by
      rw [Nat.div_lt_iff_lt_mul hpos] at hgt'; exact hgt'
    rw [hmax']; omega
  · rename_i hle
    have hle' : base.val ≤ U64.max / 2 ^ d.val := by
      have h2 : base.val ≤ i.val := by scalar_tac
      rw [hi, hmax, hf'] at h2; exact h2
    have hm : base.val * 2 ^ d.val ≤ U64.max := (Nat.le_div_iff_mul_le hpos).mp hle'
    progress as ⟨r, hr⟩
    rw [hr, hf']; omega

/-- `base` doubled once for each earlier failure in the streak, at most 32
times, saturating at `u64::MAX`. -/
@[progress]
theorem doubled_spec (b : Budget) (base : Std.U64) :
    doubled b base ⦃ r =>
      r.val = min (base.val * 2 ^ min (b.streak.val - 1) 32) U64.max ⦄ := by
  unfold doubled
  split
  · have h0 : b.streak.val = 0 := by scalar_tac
    have := doubled_by base 0#u32 (by simp)
    simpa [h0] using this
  · split
    · have h0 : min (b.streak.val - 1) 32 = 32 := by scalar_tac
      have := doubled_by base 32#u32 (by simp)
      simpa [h0] using this
    · progress as ⟨d, hd⟩
      have h0 : min (b.streak.val - 1) 32 = d.val := by scalar_tac
      rw [h0]
      exact doubled_by base d (by scalar_tac)

/-! ### The budget's rules

Repeated steps, in Lean, over the extracted functions. -/

/-- `n` answered requests in a row. -/
def answers : Nat → Budget → Result Budget
  | 0, b => ok b
  | n + 1, b => do
    let b ← budget_note b true
    answers n b

/-- `n` retries in a row, each spending a token if there is one. -/
def retries : Nat → Budget → Result Budget
  | 0, b => ok b
  | n + 1, b => do
    let b ← budget_spend b
    retries n b

/-- The bucket is never over full: a full bucket and every step keep it at
most 100 tenths, so `answers_spec` below applies to every budget the driver
holds. -/
theorem budget_bounded (b : Budget) (ok : Bool) (hb : b.tenths.val ≤ 100) :
    (budget_full ⦃ r => r.tenths.val ≤ 100 ⦄) ∧
    (budget_note b ok ⦃ r => r.tenths.val ≤ 100 ⦄) ∧
    (budget_spend b ⦃ r => r.tenths.val ≤ 100 ⦄) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold budget_full; simp
  · progress as ⟨r, h1, h2⟩
    cases ok
    · rw [(h2 rfl).1]; exact hb
    · rw [(h1 rfl).1]; omega
  · progress as ⟨r, h1, h2, _⟩
    by_cases h : 10 ≤ b.tenths.val
    · rw [h1 h]; omega
    · rw [h2 (by omega)]; exact hb

/-- `n` answers refill exactly `n` tenths, up to a full bucket. -/
theorem answers_spec (n : Nat) (b : Budget) (hb : b.tenths.val ≤ 100) :
    answers n b ⦃ r => r.tenths.val = min (b.tenths.val + n) 100 ⦄ := by
  induction n generalizing b with
  | zero => simp [answers]; omega
  | succ n ih =>
    simp only [answers]
    progress as ⟨b', h, _⟩
    have := ih b' (by omega)
    apply WP.spec_mono this
    intro r hr
    omega

/-- `n` retries spend exactly one token each while there is one. -/
theorem retries_spec (n : Nat) (b : Budget) :
    retries n b ⦃ r => r.tenths.val = b.tenths.val - 10 * min n (b.tenths.val / 10) ⦄ := by
  induction n generalizing b with
  | zero => simp [retries]
  | succ n ih =>
    simp only [retries]
    progress as ⟨b', h1, h2, _⟩
    apply WP.spec_mono (ih b')
    intro r hr
    by_cases h : 10 ≤ b.tenths.val
    · rw [h1 h] at hr; omega
    · rw [h2 (by omega)] at hr; omega

/-- Issue #40: ten answers buy one token, from any fill, an empty bucket
included. The driver's `f64` bucket needed eleven. -/
theorem ten_answers_buy_a_token (b : Budget) (hb : b.tenths.val ≤ 100) :
    answers 10 b ⦃ r => has_token r = ok true ⦄ := by
  apply WP.spec_mono (answers_spec 10 b hb)
  intro r hr
  simp only [has_token, ge_iff_le, ok.injEq, decide_eq_true_eq]
  scalar_tac

/-- And nine do not, from an empty bucket: a token is ten answers, no
fewer. -/
theorem nine_answers_do_not (b : Budget) (h0 : b.tenths.val = 0) :
    answers 9 b ⦃ r => has_token r = ok false ⦄ := by
  apply WP.spec_mono (answers_spec 9 b (by omega))
  intro r hr
  simp only [has_token, ge_iff_le, ok.injEq, decide_eq_false_iff_not, not_le]
  scalar_tac

/-- A full bucket pays for exactly ten fast retries: after nine a token is
still left, and after ten none is. -/
theorem full_bucket_pays_ten_retries (b : Budget) (h : budget_full = ok b) :
    (retries 9 b ⦃ r => has_token r = ok true ⦄) ∧
    (retries 10 b ⦃ r => has_token r = ok false ⦄) := by
  have hb : b.tenths.val = 100 := by
    have := budget_full_spec; rw [h, WP.spec_ok] at this; exact this.1
  constructor
  · apply WP.spec_mono (retries_spec 9 b)
    intro r hr
    simp only [has_token, ge_iff_le, ok.injEq, decide_eq_true_eq]
    rw [hb] at hr; scalar_tac
  · apply WP.spec_mono (retries_spec 10 b)
    intro r hr
    simp only [has_token, ge_iff_le, ok.injEq, decide_eq_false_iff_not, not_le]
    rw [hb] at hr; scalar_tac

end LockCore
