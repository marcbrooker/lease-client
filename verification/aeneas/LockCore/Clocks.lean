/-
The timing argument behind P1 (spec 3.2), over real time and drifting
clocks.

`hold_window_spec` shows that the core's hold window `H` satisfies
`HoldSafe`, the integer form of `(H + 1)/(1 - ρ) + δ ≤ (L - 1)/(1 + ρ)`.
This file shows why that inequality is enough. Time is real-valued, in
milliseconds. Each client reads a local clock that may run fast or slow by
a fraction up to `ρ` (assumption A1), and the core sees only its whole
milliseconds, as `now`. A holder's action, checked valid at most `δ` before
it takes effect (A3), takes effect before any waiter takes over: a waiter
whose timer for the holder's version started after that version's write was
sent (P7), and which waits until its own clock shows `L` whole milliseconds
more.

Not covered here: that the Veil model's single discrete clock, with
`holdMax = H` and `waitMin = L`, describes every such real-time run. This
file proves the inequality that argument rests on, not the abstraction.
-/
import LockCore.Proofs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace LockCore.Clocks

/-- A local clock `c`, from real time to local time (both in milliseconds),
whose rate stays within `[1 - ρ, 1 + ρ]` of real time (assumption A1). -/
def RateBounded (ρ : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t₁ t₂, t₁ ≤ t₂ → (1 - ρ) * (t₂ - t₁) ≤ c t₂ - c t₁ ∧ c t₂ - c t₁ ≤ (1 + ρ) * (t₂ - t₁)

/-- `HoldSafe` over the reals, with `ρ = r / 10^6`: it implies `ρ < 1`,
`L ≥ 1`, and `(H + 1)(1 + ρ) + P(1 - ρ)(1 + ρ) ≤ (L - 1)(1 - ρ)`, the spec's
inequality multiplied by `(1 - ρ)(1 + ρ)`. -/
theorem holdSafe_real {L P r H : ℕ} (hs : HoldSafe L P r H) :
    r < 1000000 ∧ 1 ≤ L ∧
      ((H : ℝ) + 1) * (1 + r / 1000000) + P * (1 - r / 1000000) * (1 + r / 1000000) ≤
        ((L : ℝ) - 1) * (1 - r / 1000000) := by
  unfold HoldSafe at hs
  have hr : r < 1000000 := by
    by_contra h
    have : 1000000 - r = 0 := by omega
    rw [this] at hs
    simp at hs
  have hL : 1 ≤ L := by
    by_contra h
    have : L - 1 = 0 := by omega
    rw [this] at hs
    simp at hs
  refine ⟨hr, hL, ?_⟩
  have hc : (((H + 1) * ((1000000 + r) * 1000000) + P * (1000000 - r) * (1000000 + r) : ℕ) : ℝ) ≤
      (((L - 1) * (1000000 - r) * 1000000 : ℕ) : ℝ) := by exact_mod_cast hs
  push_cast [Nat.cast_sub (le_of_lt hr), Nat.cast_sub hL] at hc
  nlinarith

/-- **A holder's action takes effect before a waiter takes over** (P1's
timing argument, spec 3.2).

The holder sent the write that started its lease at real time `rs`, and its
lease start is its clock's whole-millisecond reading then. At real time `t`
its own reading is at most `H` whole milliseconds later, so `is_valid`
holds, and the action it checks takes effect at `e`, at most `δ ≤ P` after
`t`. A waiter started its timer for that write's version at `r₀`, no
earlier than the write was sent, and takes over at `t'`, once its own
reading is `L` whole milliseconds past its reading at `r₀`. If `H` satisfies
`HoldSafe` for `L`, `P` and `ρ = r / 10^6`, and both clocks are within `ρ`,
then `e < t'`. -/
theorem holder_acts_before_takeover {L P r H : ℕ} (hs : HoldSafe L P r H)
    {h w : ℝ → ℝ} (hh : RateBounded ((r : ℝ) / 1000000) h)
    (hw : RateBounded ((r : ℝ) / 1000000) w)
    {rs t e δ r₀ t' : ℝ}
    (hvalid : ⌊h t⌋ - ⌊h rs⌋ ≤ (H : ℤ))
    (he : e ≤ t + δ) (hδ : δ ≤ P)
    (hr₀ : rs ≤ r₀)
    (htake : (L : ℤ) ≤ ⌊w t'⌋ - ⌊w r₀⌋) :
    e < t' := by
  obtain ⟨hr, hL, hineq⟩ := holdSafe_real hs
  set ρ : ℝ := (r : ℝ) / 1000000 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one (by norm_num)]; exact_mod_cast hr
  -- The holder: less than H + 1 local milliseconds since the send.
  have hloc : h t - h rs < (H : ℝ) + 1 := by
    have h1 := Int.lt_floor_add_one (h t)
    have h2 := Int.floor_le (h rs)
    have h3 : ((⌊h t⌋ : ℤ) : ℝ) - ((⌊h rs⌋ : ℤ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hvalid
    linarith
  have hx : (1 - ρ) * (t - rs) < (H : ℝ) + 1 := by
    rcases le_or_gt rs t with hle | hlt
    · exact lt_of_le_of_lt ((hh rs t hle).1) hloc
    · have : (1 - ρ) * (t - rs) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
  -- The waiter: more than L - 1 local milliseconds since it started timing.
  have hwloc : (L : ℝ) - 1 < w t' - w r₀ := by
    have h1 := Int.floor_le (w t')
    have h2 := Int.lt_floor_add_one (w r₀)
    have h3 : (L : ℝ) ≤ ((⌊w t'⌋ : ℤ) : ℝ) - ((⌊w r₀⌋ : ℤ) : ℝ) := by exact_mod_cast htake
    linarith
  have hLr : (0 : ℝ) ≤ (L : ℝ) - 1 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hord : r₀ ≤ t' := by
    by_contra hge
    have hlt : t' < r₀ := lt_of_not_ge hge
    have := (hw t' r₀ (le_of_lt hlt)).1
    have : 0 ≤ (1 - ρ) * (r₀ - t') := mul_nonneg (by linarith) (by linarith)
    linarith
  have hy : (L : ℝ) - 1 < (1 + ρ) * (t' - r₀) := lt_of_lt_of_le hwloc ((hw r₀ t' hord).2)
  -- Combine: (1 - ρ)(1 + ρ)(t' - r₀ - (t - rs) - P) > 0.
  have ha : 0 < 1 - ρ := by linarith
  have hb : 0 < 1 + ρ := by linarith
  have key : 0 < (1 - ρ) * (1 + ρ) * ((t' - r₀) - (t - rs) - P) := by
    have e1 := mul_lt_mul_of_pos_left hy ha
    have e2 := mul_lt_mul_of_pos_left hx hb
    nlinarith
  have hpos : 0 < (t' - r₀) - (t - rs) - P := by
    by_contra hgt
    have hn : (t' - r₀) - (t - rs) - P ≤ 0 := le_of_not_gt hgt
    have : (1 - ρ) * (1 + ρ) * ((t' - r₀) - (t - rs) - P) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos ha hb)) hn
    linarith
  linarith

/-- The millisecond rounding matters: with `L = 10`, no pause and exact
clock rates, `HoldSafe` allows `H = 8` but not `H = 9`, and with `H = 9` a
waiter whose clock reads 0.999 ms ahead of the holder's takes over at real
time 9.001 while the holder still acts at 9.5. -/
example : ¬ HoldSafe 10 0 0 9 ∧
    ∃ (h w : ℝ → ℝ) (rs t e δ r₀ t' : ℝ),
      RateBounded 0 h ∧ RateBounded 0 w ∧ ⌊h t⌋ - ⌊h rs⌋ ≤ (9 : ℤ) ∧ e ≤ t + δ ∧ δ ≤ 0 ∧
      rs ≤ r₀ ∧ (10 : ℤ) ≤ ⌊w t'⌋ - ⌊w r₀⌋ ∧ t' < e := by
  refine ⟨by simp [HoldSafe], id, (· + 999 / 1000), 0, 19 / 2, 19 / 2, 0, 0, 9001 / 1000,
    ?_, ?_, ?_, by norm_num, le_rfl, le_rfl, ?_, by norm_num⟩
  · intro a b _; simp
  · intro a b _; constructor <;> simp
  · have : ⌊(19 / 2 : ℝ)⌋ = 9 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    simp [this]
  · have h1 : ⌊(9001 / 1000 + 999 / 1000 : ℝ)⌋ = 10 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2 : ⌊(0 + 999 / 1000 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    simp only [h1, h2]; norm_num

end LockCore.Clocks
