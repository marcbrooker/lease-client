/-
Theorems about the Aeneas model of `crates/lock-core`.

The model in `LockCore.Generated` is extracted from the Rust source by Charon
and Aeneas; nothing in it is written by hand. Every theorem here is stated as an
Aeneas triple `f x ⦃ r => P r ⦄`, which says that `f x` returns `ok r` (it
does not panic, overflow or diverge) and that `P r` holds. So each theorem
proves panic freedom of the function it is about, as well as its property.

Spec references are to docs/spec.md.
-/
import LockCore.Generated

open Aeneas Aeneas.Std Result

set_option Aeneas.Deprecated.progressWarning false

namespace LockCore

/-! ## Helpers -/

/-- The deadline a state is working towards, if it is acquiring. -/
def State.deadline? : State → Option Std.U64
  | .Reading d _ _ => some d
  | .Waiting d _ _ => some d
  | .Writing d _ _ _ => some d
  | .Resolving d _ _ _ => some d
  | _ => none

/-- Send times of the writes a state is still tracking. -/
def State.sentTimes : State → List Std.U64
  | .Reading _ _ p => p.toList.map (·.at)
  | .Waiting _ _ p => p.toList.map (·.at)
  | .Writing _ _ c p => c.at :: p.toList.map (·.at)
  | .Resolving _ _ c p => c.at :: p.toList.map (·.at)
  | .Holding _ _ _ p => p.toList.map (·.at)
  | .Renewing _ _ _ c p _ => c.at :: p.toList.map (·.at)
  | .RenewResolving _ _ _ c p _ => c.at :: p.toList.map (·.at)
  | _ => []

/-- The lease start of a holder. -/
def State.leaseStart? : State → Option Std.U64
  | .Holding _ _ l _ => some l
  | .Renewing _ _ l _ _ _ => some l
  | .RenewResolving _ _ l _ _ _ => some l
  | _ => none

/-- The holder side of the life cycle, which has no deadline. -/
def State.holderSide : State → Prop
  | .Holding .. | .Renewing .. | .RenewResolving .. | .Releasing => True
  | _ => False

/-- P8, per step: while acquiring, a request (read or write) is only issued,
and a timer only set, while the state's deadline allows it. -/
def DeadlineOk (s' : State) (c : Command) (now : Std.U64) : Prop :=
  match c with
  | .Read => s'.holderSide ∨ ∃ d, s'.deadline? = some d ∧ now.val ≤ d.val
  | .Cas _ _ => s'.holderSide ∨ ∃ d, s'.deadline? = some d ∧ now.val ≤ d.val
  | .SleepUntil t => ∃ d, s'.deadline? = some d ∧ t.val ≤ d.val
  | _ => True

/-- The shape of every record this client writes (spec 3.1 step 2, 3.2,
3.3): it names this client, carries the fresh nonce, and has version
expected + 1. -/
def WriteOk (me nonce : Std.U64) (c : Command) : Prop :=
  match c with
  | .Cas e r =>
      r.owner = me ∧ r.writer = nonce ∧
      (match e with
       | none => r.version.val = 1
       | some x => r.version.val = x.val + 1)
  | _ => True

/-! ## Leaf functions -/

@[progress]
theorem may_write_spec (cfg : Config) (obs : Observation) (now : Std.U64) :
    may_write cfg obs now ⦃ b =>
      b = true ↔ (obs.released = true ∨
        (obs.at.val ≤ now.val ∧ cfg.lease.val ≤ now.val - obs.at.val)) ⦄ := by
  unfold may_write
  split
  · simp_all
  · split
    · progress as ⟨i, hi⟩
      simp_all
    · simp_all
      try scalar_tac

@[progress]
theorem next_version_spec (v : Option Std.U64) :
    next_version v ⦃ r =>
      ∀ x, r = some x →
        (match v with
         | none => x.val = 1
         | some y => x.val = y.val + 1) ⦄ := by
  unfold next_version
  split
  · simp
  · split
    · rename_i x hx
      have hx2 : x.val + 1 ≤ U64.max := by
        simp [core.num.U64.MAX, U64.rMax] at hx; scalar_tac
      progress as ⟨i, hi⟩
      simp_all
    · simp

/-- P7, waiter side: an observation's timer is the time the read response
arrived (`now`), unless the version is unchanged since the previous
observation, in which case the earlier timer is kept. -/
@[progress]
theorem observe_spec (r : Option Record) (prev : Option Observation) (now : Std.U64) :
    observe r prev now ⦃ o =>
      o.at = now ∨ (∃ p, prev = some p ∧ o.at = p.at ∧ p.version = o.version) ⦄ := by
  unfold observe
  split <;> split <;> (try simp) <;>
    (unfold same_version; split <;> simp_all <;> split <;> simp_all)

/-! ## The hold window (spec 3.2) -/

/-- Spec 3.2's condition on a hold window `h`, everything in whole
milliseconds and the clock rate error bound `ρ = r / 10^6`:
`(h + 1) / (1 - ρ) + δ ≤ (L - 1) / (1 + ρ)`, multiplied out by
`(1 - ρ)(1 + ρ) 10^12`. The left side bounds how long after a write is sent
its holder may still act; the right side, how soon after it lands a waiter
may take over (see `hold_window` in the Rust source). -/
def HoldSafe (L P r h : Nat) : Prop :=
  (h + 1) * ((1000000 + r) * 1000000) + P * (1000000 - r) * (1000000 + r) ≤
    (L - 1) * (1000000 - r) * 1000000

/-- `HoldSafe` holds exactly for the windows up to the quotient the code
computes. -/
theorem holdSafe_iff (L P r h : Nat) :
    HoldSafe L P r h ↔
      P * (1000000 - r) * (1000000 + r) ≤ (L - 1) * (1000000 - r) * 1000000 ∧
      h + 1 ≤ ((L - 1) * (1000000 - r) * 1000000 - P * (1000000 - r) * (1000000 + r)) /
        ((1000000 + r) * 1000000) := by
  have hd : 0 < (1000000 + r) * 1000000 := by positivity
  rw [Nat.le_div_iff_mul_le hd]
  unfold HoldSafe
  omega

/-- The hold window the code computes is the largest one spec 3.2 allows:
it satisfies `HoldSafe`, and one more millisecond would not. The code
returns `none` only for a clock bound of 100% or more, when no window
satisfies `HoldSafe`, or when the largest one does not fit a `u64`. -/
theorem hold_window_spec (lease pause : Std.U64) (ppm : Std.U32) :
    hold_window lease pause ppm ⦃ o =>
      (∀ h : Std.U64, o = some h →
        HoldSafe lease.val pause.val ppm.val h.val ∧
        ¬ HoldSafe lease.val pause.val ppm.val (h.val + 1)) ∧
      (o = none → 1000000 ≤ ppm.val ∨ (∀ h, ¬ HoldSafe lease.val pause.val ppm.val h) ∨
        HoldSafe lease.val pause.val ppm.val (U64.max + 1)) ⦄ := by
  have hL : lease.val < 2 ^ 64 := by have := lease.hBounds; scalar_tac
  have hP : pause.val < 2 ^ 64 := by have := pause.hBounds; scalar_tac
  unfold hold_window
  progress as ⟨r, hr⟩
  split
  · simp only [WP.spec_ok]
    exact ⟨by simp, fun _ => Or.inl (by scalar_tac)⟩
  · have hr1 : ppm.val < 1000000 := by scalar_tac
    split
    · simp only [WP.spec_ok]
      refine ⟨by simp, fun _ => Or.inr (Or.inl ?_)⟩
      intro h
      have : lease.val = 0 := by scalar_tac
      unfold HoldSafe
      rw [this]
      simp only [Nat.zero_sub, Nat.zero_mul, nonpos_iff_eq_zero, Nat.add_eq_zero_iff, mul_eq_zero]
      omega
    · have hL1 : 1 ≤ lease.val := by scalar_tac
      progress as ⟨i, hi⟩
      have hiv : i.val = lease.val := by scalar_tac
      have hrv : r.val = ppm.val := by scalar_tac
      progress as ⟨i1, hi1⟩
      progress as ⟨i2, hi2⟩
      have b3 : i1.val * i2.val ≤ 2 ^ 64 * 1000000 :=
        Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
      progress as ⟨i3, hi3⟩
      have bb : i3.val * 1000000 ≤ 2 ^ 64 * 1000000 * 1000000 := by
        rw [hi3]; exact Nat.mul_le_mul_right _ b3
      progress as ⟨budget, hbudget⟩
      progress as ⟨i4, hi4⟩
      have hi4v : i4.val = pause.val := by scalar_tac
      have b5 : i4.val * i2.val ≤ 2 ^ 64 * 1000000 :=
        Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
      progress as ⟨i5, hi5⟩
      progress as ⟨i6, hi6⟩
      have bp : i5.val * i6.val ≤ 2 ^ 64 * 1000000 * 2000000 := by
        rw [hi5]; exact Nat.mul_le_mul b5 (by scalar_tac)
      progress as ⟨pc, hpc⟩
      -- The quantities of `HoldSafe`, as the code computes them.
      have eB : budget.val = (lease.val - 1) * (1000000 - ppm.val) * 1000000 := by
        rw [hbudget, hi3, hi1, hi2, hiv, hrv]
      have eP : pc.val = pause.val * (1000000 - ppm.val) * (1000000 + ppm.val) := by
        rw [hpc, hi5, hi6, hi4v, hi2, hrv]
      split
      · simp only [WP.spec_ok]
        refine ⟨by simp, fun _ => Or.inr (Or.inl ?_)⟩
        intro h hs
        rw [holdSafe_iff] at hs
        have : budget.val < pc.val := by scalar_tac
        omega
      · progress as ⟨i7, hi7⟩
        progress as ⟨i8, hi8⟩
        have e8 : i8.val = (1000000 + ppm.val) * 1000000 := by rw [hi8, hi6, hrv]
        progress as ⟨n, hn⟩
        have eN : n.val = ((lease.val - 1) * (1000000 - ppm.val) * 1000000 -
            pause.val * (1000000 - ppm.val) * (1000000 + ppm.val)) /
            ((1000000 + ppm.val) * 1000000) := by
          rw [hn, hi7, e8, eB, eP]
        have hle : pc.val ≤ budget.val := by scalar_tac
        split
        · simp only [WP.spec_ok]
          refine ⟨by simp, fun _ => Or.inr (Or.inl ?_)⟩
          intro h hs
          rw [holdSafe_iff] at hs
          have : n.val = 0 := by scalar_tac
          omega
        · progress as ⟨i9, hi9⟩
          progress as ⟨i10, hi10⟩
          split
          · simp only [WP.spec_ok]
            refine ⟨by simp, fun _ => Or.inr (Or.inr ?_)⟩
            rw [holdSafe_iff]
            refine ⟨by rw [← eB, ← eP]; exact hle, ?_⟩
            rw [← eN]
            have : i10.val = U64.max := by rw [hi10]; simp [core.num.U64.MAX, U64.rMax, U64.max_eq]
            scalar_tac
          · progress as ⟨h, hh⟩
            try simp only [WP.spec_ok]
            refine ⟨fun h' hh' => ?_, fun hn' => by simp at hn'⟩
            simp only [Option.some.injEq] at hh'
            subst hh'
            have hv : h.val = n.val - 1 := by
              have : i10.val = U64.max := by rw [hi10]; simp [core.num.U64.MAX, U64.rMax, U64.max_eq]
              scalar_tac
            have hn0 : n.val ≠ 0 := by scalar_tac
            constructor
            · rw [holdSafe_iff]
              exact ⟨by rw [← eB, ← eP]; exact hle, by rw [← eN]; omega⟩
            · rw [holdSafe_iff]
              rintro ⟨-, h2⟩
              rw [← eN] at h2
              omega

/-- A window satisfying `HoldSafe` is shorter than the lease: the Veil
model's timing assumption `holdMax < waitMin`, with `holdMax` the hold
window and `waitMin` the lease (the refinement's `Good` and `is_valid_sim`
make exactly these identifications). -/
theorem holdSafe_lt_lease {L P r h : Nat} (hs : HoldSafe L P r h) : h < L := by
  unfold HoldSafe at hs
  have h1 : (h + 1) * ((1000000 + r) * 1000000) ≤ (L - 1) * (1000000 - r) * 1000000 :=
    le_trans (Nat.le_add_right _ _) hs
  have h2 : (L - 1) * (1000000 - r) * 1000000 ≤ (L - 1) * ((1000000 + r) * 1000000) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have h3 := le_trans h1 h2
  have hpos : 0 < (1000000 + r) * 1000000 := by positivity
  have := Nat.le_of_mul_le_mul_right h3 hpos
  omega

/-- The core's configuration, as the driver builds it (`Config::core`): the
lease as given, the largest safe hold window, which is below the lease, and
a poll interval equal to the heartbeat period (at least 1 ms), so a waiter
re-reads at the rate a live holder changes the version (P9). -/
theorem config_spec (lease pause : Std.U64) (ppm : Std.U32) (heartbeat : Std.U64) :
    config lease pause ppm heartbeat ⦃ o => ∀ c, o = some c →
      c.lease = lease ∧ c.poll.val = max heartbeat.val 1 ∧
      HoldSafe lease.val pause.val ppm.val c.hold.val ∧
      ¬ HoldSafe lease.val pause.val ppm.val (c.hold.val + 1) ∧
      c.hold.val < c.lease.val ⦄ := by
  unfold config
  progress with hold_window_spec as ⟨o, ho, _⟩
  cases o with
  | none => simp
  | some h =>
    obtain ⟨hs, hmax⟩ := ho h rfl
    have hlt := holdSafe_lt_lease hs
    simp only []
    split
    · rename_i h0
      simp only [WP.spec_ok, Option.some.injEq]
      rintro c rfl
      subst h0
      simp_all
    · rename_i h0
      have : heartbeat.val ≠ 0 := by intro hz; exact h0 (by scalar_tac)
      simp only [WP.spec_ok, Option.some.injEq]
      rintro c rfl
      refine ⟨rfl, ?_, hs, hmax, hlt⟩
      simp only
      omega

@[progress]
theorem max_duration_ns_spec :
    MAX_DURATION_NS ⦃ i => i.val = 18446744073709551615 * 1000000000 + 999999999 ⦄ := by
  unfold MAX_DURATION_NS
  progress as ⟨i, hi⟩
  have hiv : i.val = 18446744073709551615 := by
    subst hi; simp [core.num.U64.MAX, U64.rMax]
  progress as ⟨j, hj⟩
  progress as ⟨k, hk⟩
  scalar_tac

/-- Heartbeats keep the lease valid without a gap (spec 3.2): if
`heartbeat_fits` accepts a configuration, the clock rate error is below
100% and, in nanoseconds, `(max(heartbeat, rpc_timeout) + rpc_timeout) /
(1 - ρ) < hold`, written without division. The arithmetic does not
overflow. -/
theorem heartbeat_fits_spec (hb rpc : Std.U128) (ppm : Std.U32) (hold : Std.U64) :
    heartbeat_fits hb rpc ppm hold ⦃ b => b = true →
      ppm.val < 1000000 ∧
      (max hb.val rpc.val + rpc.val) * 1000000 < hold.val * 1000000 * (1000000 - ppm.val) ⦄ := by
  unfold heartbeat_fits
  progress as ⟨r, hr⟩
  have hrv : r.val = ppm.val := by simp [hr]
  split
  · simp
  · rename_i h0
    progress as ⟨mx, hmx⟩
    split
    · simp
    · rename_i h1
      split
      · simp
      · rename_i h2
        have hr0 : r.val < 1000000 := by scalar_tac
        have hb1 : hb.val ≤ 18446744073709551615 * 1000000000 + 999999999 := by scalar_tac
        have hr1 : rpc.val ≤ 18446744073709551615 * 1000000000 + 999999999 := by scalar_tac
        have hhold : hold.val ≤ 18446744073709551615 := by scalar_tac
        obtain ⟨sp, hsp, hspv⟩ : ∃ sp : Std.U128,
            (if hb > rpc then ok hb else ok rpc) = ok sp ∧ sp.val = max hb.val rpc.val := by
          split
          · exact ⟨hb, rfl, by scalar_tac⟩
          · exact ⟨rpc, rfl, by scalar_tac⟩
        have hsp1 : sp.val ≤ 18446744073709551615 * 1000000000 + 999999999 := by
          rw [hspv]; exact max_le hb1 hr1
        rw [hsp, bind_ok]
        progress as ⟨t, ht⟩
        have htb : t.val * 1000000 ≤ U128.max := by scalar_tac
        progress as ⟨i1, hi1⟩
        progress as ⟨d, hd⟩
        progress as ⟨i3, hi3⟩
        progress as ⟨i4, hi4⟩
        progress as ⟨q, hq⟩
        progress as ⟨i5, hi5⟩
        have hi5v : i5.val = hold.val := by simp [hi5]
        progress as ⟨i6, hi6⟩
        simp only [decide_eq_true_eq]
        intro hlt
        refine ⟨by scalar_tac, ?_⟩
        have hdpos : 0 < d.val := by scalar_tac
        have key : i4.val < i6.val * d.val :=
          (Nat.div_lt_iff_lt_mul hdpos).mp (by scalar_tac : i4.val / d.val < i6.val)
        have : t.val * 1000000 < i6.val * d.val := by scalar_tac
        rw [← hspv]
        calc (sp.val + rpc.val) * 1000000 = t.val * 1000000 := by rw [ht]
          _ < i6.val * d.val := this
          _ = hold.val * 1000000 * (1000000 - ppm.val) := by rw [hi6, hd, hi5v, hrv]
/-! ## `decide`: the waiter's choice -/

/-- A waiter's wake-up time is never past its deadline (P8), and never more
than one poll interval away (P9's poll cadence). -/
@[progress]
theorem wake_at_spec (cfg : Config) (obs : Observation) (deadline now : Std.U64) :
    wake_at cfg obs deadline now ⦃ w =>
      w.val ≤ deadline.val ∧ w.val ≤ now.val + cfg.poll.val ⦄ := by
  -- The lease's end is at most the deadline; a poll wakes before it.
  have tail : ∀ e : Std.U64, e.val ≤ deadline.val →
      (if now ≤ e then do
          let i ← e - now
          if i > cfg.poll then now + cfg.poll else ok e
        else ok e) ⦃ w => w.val ≤ deadline.val ∧ w.val ≤ now.val + cfg.poll.val ⦄ := by
    intro e he
    split
    · progress as ⟨k, hk⟩
      split
      · progress as ⟨w, hw⟩
        constructor <;> scalar_tac
      · simp only [WP.spec_ok]
        constructor <;> scalar_tac
    · simp only [WP.spec_ok]
      constructor <;> scalar_tac
  unfold wake_at
  split
  · progress as ⟨i, hi⟩
    split
    · progress as ⟨j, hj⟩
      exact tail j (by scalar_tac)
    · simp only [bind_ok]; exact tail deadline le_rfl
  · simp only [bind_ok]; exact tail deadline le_rfl

@[progress]
theorem decide_spec (cfg : Config) (me deadline : Std.U64) (obs : Observation)
    (pending : Option Sent) (now nonce : Std.U64) :
    decide cfg me deadline obs pending now nonce ⦃ res =>
      DeadlineOk res.1 res.2 now ∧ WriteOk me nonce res.2 ∧
      -- P7, waiter side: a write is only sent for a free lock, or once the
      -- observed version has been unchanged for the whole lease.
      (∀ e r, res.2 = .Cas e r →
        e = obs.version ∧
        (obs.released = true ∨
          (obs.at.val ≤ now.val ∧ cfg.lease.val ≤ now.val - obs.at.val))) ∧
      -- The write's send time is now, and older pending writes are kept.
      (∀ x ∈ res.1.sentTimes, x = now ∨ x ∈ pending.toList.map (·.at)) ∧
      res.1.leaseStart? = none ⦄ := by
  unfold decide
  split
  · simp [DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
  · progress as ⟨b, hb⟩
    split
    · progress as ⟨o, ho⟩
      split
      · simp [DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
      · simp_all [DeadlineOk, WriteOk, State.deadline?, State.sentTimes, State.leaseStart?, State.holderSide]
    · progress as ⟨w, hw⟩
      simp_all [DeadlineOk, WriteOk, State.deadline?, State.sentTimes, State.leaseStart?, State.holderSide]

/-- A command sets a timer no more than one poll interval past `now`. -/
def SleepPolls (cfg : Config) (now : Std.U64) (c : Command) : Prop :=
  ∀ t, c = .SleepUntil t → t.val ≤ now.val + cfg.poll.val

/-- A waiter that sleeps wakes within one poll interval (P9's poll cadence). -/
theorem decide_sleep_spec (cfg : Config) (me deadline : Std.U64) (obs : Observation)
    (pending : Option Sent) (now nonce : Std.U64) :
    decide cfg me deadline obs pending now nonce ⦃ res => SleepPolls cfg now res.2 ⦄ := by
  unfold decide
  split
  · simp [SleepPolls]
  · progress as ⟨b, hb⟩
    split
    · progress as ⟨o, ho⟩
      split <;> simp [SleepPolls]
    · progress as ⟨w, hw⟩
      simp_all [SleepPolls]

/-- If a write of this attempt produced the record, the lease start is that
write's send time (spec 3.4). -/
@[progress]
theorem own_write_spec (me : Std.U64) (r : Record) (cur : Sent) (pending : Option Sent) :
    own_write me r cur pending ⦃ o =>
      ∀ t, o = some t → t = cur.at ∨ (∃ p, pending = some p ∧ t = p.at) ⦄ := by
  unfold own_write written_by
  by_cases h1 : r.owner = me <;> by_cases h2 : r.released = true <;>
    by_cases h3 : r.writer = cur.nonce <;> simp_all <;>
    cases pending <;> simp_all <;> split <;> simp_all

/-- A poll read recognises only the attempt's pending write. -/
@[progress]
theorem landed_spec (me : Std.U64) (r : Record) (pending : Option Sent) :
    landed me r pending ⦃ o => ∀ t, o = some t → ∃ p, pending = some p ∧ t = p.at ⦄ := by
  unfold landed written_by
  cases pending with
  | none => simp
  | some p =>
    by_cases h1 : r.owner = me <;> by_cases h2 : r.released = true <;>
      by_cases h3 : r.writer = p.nonce <;> simp_all

/-! ## `step` -/

/-- What every transition of the core guarantees, from state `s` at time
`now` with fresh nonce `nonce`, for result `res`:

* requests are issued and timers set only within the deadline (P8);
* every record written has the right shape (spec 3.1);
* a lease starts only at the send time of a write the client was tracking, so
  never at a response time (P7);
* the client tracks only writes it already had, or one sent now. -/
def Post (me : Std.U64) (s : State) (now nonce : Std.U64) (res : State × Command) : Prop :=
  DeadlineOk res.1 res.2 now ∧ WriteOk me nonce res.2 ∧
  (∀ l, res.1.leaseStart? = some l → s.leaseStart? = some l ∨ l ∈ s.sentTimes) ∧
  (∀ x ∈ res.1.sentTimes, x = now ∨ x ∈ s.sentTimes)

set_option maxHeartbeats 1000000

/-- `decide`'s guarantees give `Post` for any state that was already tracking
the pending write `decide` was handed. -/
theorem post_of_decide {me now nonce : Std.U64} {s : State} {pending : Option Sent}
    {res : State × Command}
    (h1 : DeadlineOk res.1 res.2 now) (h2 : WriteOk me nonce res.2)
    (h4 : ∀ x ∈ res.1.sentTimes, x = now ∨ x ∈ pending.toList.map (·.at))
    (h5 : res.1.leaseStart? = none)
    (hsub : ∀ x ∈ pending.toList.map (·.at), x ∈ s.sentTimes) :
    Post me s now nonce res := by
  refine ⟨h1, h2, ?_, ?_⟩
  · intro l hl
    rw [h5] at hl; cases hl
  · intro x hx
    rcases h4 x hx with h | h
    · exact Or.inl h
    · exact Or.inr (hsub x h)


theorem step_idle (cfg : Config) (me : Std.U64) (ev : Event) (now nonce : Std.U64) :
    step cfg me .Idle ev now nonce ⦃ res => Post me .Idle now nonce res ⦄ := by
  unfold step
  cases ev <;> simp [read, Post, DeadlineOk, WriteOk, State.sentTimes, State.deadline?,
    State.leaseStart?]
  split <;> simp_all [DeadlineOk, WriteOk, State.sentTimes, State.deadline?, State.leaseStart?]

theorem step_reading (cfg : Config) (me d : Std.U64) (prev : Option Observation)
    (pending : Option Sent) (ev : Event) (now nonce : Std.U64) :
    step cfg me (.Reading d prev pending) ev now nonce ⦃ res =>
      Post me (.Reading d prev pending) now nonce res ⦄ := by
  unfold step
  cases ev <;> simp only [read, hold]
  case ReadDone r =>
    cases r with
    | none =>
      simp only []
      progress as ⟨obs, hobs⟩
      progress as ⟨res, h1, h2, h3, h4, h5⟩
      exact post_of_decide h1 h2 h4 h5 (by intro x hx; simpa [State.sentTimes] using hx)
    | some record =>
      simp only []
      progress as ⟨o, ho⟩
      cases o with
      | none =>
        simp only []
        progress as ⟨obs, hobs⟩
        progress as ⟨res, h1, h2, h3, h4, h5⟩
        exact post_of_decide h1 h2 h4 h5 (by intro x hx; simpa [State.sentTimes] using hx)
      | some t =>
        simp only []
        obtain ⟨p, hp, ht⟩ := ho t rfl
        subst hp ht
        simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
  case ReadFailed =>
    split <;> cases pending <;>
      simp_all [Post, DeadlineOk, WriteOk, State.sentTimes, State.deadline?, State.leaseStart?, State.holderSide]
  all_goals (cases pending <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide])

theorem step_waiting (cfg : Config) (me d : Std.U64) (obs : Observation)
    (pending : Option Sent) (ev : Event) (now nonce : Std.U64) :
    step cfg me (.Waiting d obs pending) ev now nonce ⦃ res =>
      Post me (.Waiting d obs pending) now nonce res ⦄ := by
  unfold step
  cases ev <;> simp only [read]
  case Wake =>
    progress as ⟨b, hb⟩
    split
    · progress as ⟨res, h1, h2, h3, h4, h5⟩
      exact post_of_decide h1 h2 h4 h5 (by intro x hx; simpa [State.sentTimes] using hx)
    · split
      · progress as ⟨res, h1, h2, h3, h4, h5⟩
        exact post_of_decide h1 h2 h4 h5 (by intro x hx; simpa [State.sentTimes] using hx)
      · cases pending <;> simp_all [Post, DeadlineOk, WriteOk, State.sentTimes, State.deadline?, State.leaseStart?, State.holderSide]
  all_goals (cases pending <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide])

theorem step_writing (cfg : Config) (me d fence : Std.U64) (cur : Sent)
    (pending : Option Sent) (ev : Event) (now nonce : Std.U64) :
    step cfg me (.Writing d fence cur pending) ev now nonce ⦃ res =>
      Post me (.Writing d fence cur pending) now nonce res ⦄ := by
  unfold step
  cases ev <;> simp only [hold]
  case CasOk => simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
  case CasConflict r =>
    cases r with
    | none =>
      simp only []
      progress as ⟨obs, hobs⟩
      progress as ⟨res, h1, h2, h3, h4, h5⟩
      exact post_of_decide h1 h2 h4 h5 (by intro x hx; simp_all [State.sentTimes])
    | some record =>
      simp only []
      progress as ⟨o, ho⟩
      cases o with
      | none =>
        simp only []
        progress as ⟨obs, hobs⟩
        progress as ⟨res, h1, h2, h3, h4, h5⟩
        exact post_of_decide h1 h2 h4 h5 (by intro x hx; simp_all [State.sentTimes])
      | some t =>
        simp only []
        have := ho t rfl
        cases pending <;> simp_all [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
  case CasUnknown =>
    split <;> cases pending <;>
      simp_all [Post, DeadlineOk, WriteOk, State.sentTimes, State.deadline?, State.leaseStart?, State.holderSide]
  all_goals (cases pending <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide])

theorem step_resolving (cfg : Config) (me d fence : Std.U64) (cur : Sent)
    (pending : Option Sent) (ev : Event) (now nonce : Std.U64) :
    step cfg me (.Resolving d fence cur pending) ev now nonce ⦃ res =>
      Post me (.Resolving d fence cur pending) now nonce res ⦄ := by
  unfold step
  cases ev <;> simp only [hold]
  case ReadDone r =>
    cases r with
    | none =>
      simp only []
      progress as ⟨obs, hobs⟩
      progress as ⟨res, h1, h2, h3, h4, h5⟩
      exact post_of_decide h1 h2 h4 h5 (by intro x hx; simp_all [State.sentTimes])
    | some record =>
      simp only []
      progress as ⟨o, ho⟩
      cases o with
      | none =>
        simp only []
        progress as ⟨obs, hobs⟩
        progress as ⟨res, h1, h2, h3, h4, h5⟩
        exact post_of_decide h1 h2 h4 h5 (by intro x hx; simp_all [State.sentTimes])
      | some t =>
        simp only []
        have := ho t rfl
        cases pending <;> simp_all [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
  case ReadFailed =>
    split <;> cases pending <;>
      simp_all [Post, DeadlineOk, WriteOk, State.sentTimes, State.deadline?, State.leaseStart?, State.holderSide]
  all_goals (cases pending <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide])

/-- A holder treats its lease as valid only within `hold` of the lease start
(spec 3.2). -/
theorem is_valid_spec (cfg : Config) (s : State) (now : Std.U64) :
    is_valid cfg s now ⦃ b =>
      b = true → ∃ l, s.leaseStart? = some l ∧
        l.val ≤ now.val ∧ now.val - l.val ≤ cfg.hold.val ⦄ := by
  unfold is_valid lease_start
  cases s <;> simp [State.leaseStart?] <;>
    (split <;> [progress as ⟨i, hi⟩; skip]) <;> simp_all

/-- A store adapter reports a write that did not apply as `Conflict` only
when `condition_holds` is false: exactly when the record read afterwards is
not at the expected version (absent for `none`). That is what the
refinement's event hypothesis `E` needs of a `CasConflict`: the model's
write failed its condition. -/
theorem condition_holds_spec (expect : Option Std.U64) (current : Option Record) :
    condition_holds expect current ⦃ b => b = true ↔ expect = current.map (·.version) ⦄ := by
  unfold condition_holds
  cases expect <;> cases current <;> simp [eq_comm]

/-! ### What a store call may report (spec 1.4) -/

/-- `settle` reports "not applied" only for a call that made one attempt,
whose answer was "not applied"; it reports "applied" exactly when the last
attempt was applied. -/
theorem settle_spec (n : Std.U32) (last : Attempt) :
    settle n last ⦃ r =>
      (r = .NotApplied ↔ last = .NotApplied ∧ n.val = 1) ∧
      (r = .Applied ↔ last = .Applied) ⦄ := by
  unfold settle
  cases last <;> simp
  split <;> simp_all

/-- `cas_outcome` reports `Ok` exactly for an applied write; `Conflict`
only for a write that did not apply, with a record read back that fails the
condition; and `Fatal` only for a write that certainly did not apply. -/
theorem cas_outcome_spec (expect : Option Std.U64) (write : WriteAnswer) (back : ReadBack) :
    cas_outcome expect write back ⦃ r =>
      (r = .Ok ↔ write = .Applied) ∧
      (r = .Conflict → (∃ c, write = .NotApplied c) ∧
        ∃ cur, back = .Record cur ∧ expect ≠ cur.map (·.version)) ∧
      (r = .Fatal → write = .Fatal ∨ (write = .NotApplied true ∧ back = .Fatal)) ⦄ := by
  unfold cas_outcome condition_holds
  cases write with
  | Applied => simp
  | Unknown => simp
  | Fatal => simp
  | NotApplied c =>
    cases back with
    | Record cur =>
      cases expect <;> cases cur <;> simp
      split <;> simp_all
    | Transient => simp
    | Fatal => cases c <;> simp

/-- What a write's answer promises about whether it took effect: "applied"
that it did, a certain "not applied" or `Fatal` that it did not. An
uncertain "not applied" and `Unknown` promise nothing. -/
def WriteAnswer.honest (w : WriteAnswer) (took : Bool) : Prop :=
  match w with
  | .Applied => took = true
  | .NotApplied true => took = false
  | .Fatal => took = false
  | _ => True

/-- **`cas_outcome` keeps the `cas` promises of spec 1.4,** given an
honest answer from the write, whatever the record read back says: `Ok`
means the write took effect, `Fatal` that it did not, and `Conflict` comes
with a record that fails the condition. -/
theorem cas_outcome_sound (expect : Option Std.U64) (write : WriteAnswer) (back : ReadBack)
    (took : Bool) (hw : write.honest took) :
    cas_outcome expect write back ⦃ r =>
      (r = .Ok → took = true) ∧ (r = .Fatal → took = false) ∧
      (r = .Conflict → ∃ cur, back = .Record cur ∧ expect ≠ cur.map (·.version)) ⦄ := by
  apply WP.spec_mono (cas_outcome_spec expect write back)
  rintro r ⟨hok, hc, hf⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => (hc h).2⟩
  · have := hok.mp h; subst this; exact hw
  · rcases hf h with h' | ⟨h', _⟩ <;> subst h' <;> exact hw

/-- One attempt of a store call: what the store answered, and whether the
write took effect in that attempt. -/
structure Try where
  shown : Attempt
  took : Bool

/-- An answer that does not lie: "applied" means the attempt took effect,
"not applied" that it did not. `Unknown` promises nothing. -/
def Try.honest (t : Try) : Prop :=
  (t.shown = .Applied → t.took = true) ∧ (t.shown = .NotApplied → t.took = false)

/-- **`settle` is sound.** Take any call: a list of attempts, of which only
the last answer is known to be honest. An earlier attempt was retried after
an error, and an error can come after the write took effect, so each earlier
attempt may or may not have taken effect, whatever it showed. Then if
`settle` says "not applied", no attempt took effect; and if it says
"applied", some attempt did. -/
theorem settle_sound (h : List Try) (hne : h ≠ []) (hlast : (h.getLast hne).honest)
    (n : Std.U32) (hn : n.val = h.length) :
    settle n (h.getLast hne).shown ⦃ r =>
      (r = .NotApplied → ∀ t ∈ h, t.took = false) ∧
      (r = .Applied → ∃ t ∈ h, t.took = true) ⦄ := by
  apply WP.spec_mono (settle_spec n _)
  rintro r ⟨hna, ha⟩
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨hshown, h1⟩ := hna.mp hr
    -- One attempt: the list is just the last one.
    match h, hne, hlast, hshown, h1, hn with
    | [t], _, hl, hs, _, _ =>
      intro t' ht'
      simp at ht'
      subst ht'
      exact hl.2 (by simpa using hs)
    | _ :: _ :: _, _, _, _, h1, hn => simp at hn; omega
  · exact ⟨h.getLast hne, List.getLast_mem hne, hlast.1 (ha.mp hr)⟩

/-! ### The holder: heartbeat and release -/

@[progress]
theorem bump_spec (v : Std.U64) : bump v ⦃ r => v.val < U64.max → r.val = v.val + 1 ⦄ := by
  unfold bump
  split
  · rename_i h
    have : v.val + 1 ≤ U64.max := by simp [core.num.U64.MAX, U64.rMax] at h; scalar_tac
    progress as ⟨i, hi⟩
    simp_all
  · rename_i h
    simp only [WP.spec_ok]
    intro h'
    simp [core.num.U64.MAX, U64.rMax, U64.max_eq] at h h'
    omega

/-- Below `u64::MAX`, the holder's next version does not overflow. -/
theorem succ_le_max {v : Std.U64} (h : v < core.num.U64.MAX) : v.val + 1 ≤ U64.max := by
  simp [core.num.U64.MAX, U64.rMax] at h; scalar_tac

/-- A holder step that keeps the lock and, with `release`, sends the release
at once has one of these two results. -/
def HeldRes (me f v l : Std.U64) (p : Option Sent) (nonce : Std.U64) (res : State × Command) :
    Prop :=
  res = (.Holding f v l p, .Nothing) ∨
  ∃ i : Std.U64, i.val = v.val + 1 ∧
    res = (.Releasing, .Cas (some v) ⟨me, f, i, true, nonce⟩)

@[progress]
theorem release_held_spec (me f v l : Std.U64) (p : Option Sent) (nonce : Std.U64) :
    release_held me f v l p nonce ⦃ res => HeldRes me f v l p nonce res ⦄ := by
  unfold release_held session_write
  split
  · rename_i h
    have := succ_le_max h
    progress as ⟨i, hi⟩
    exact Or.inr ⟨i, hi, rfl⟩
  · simp [HeldRes]

@[progress]
theorem held_spec (me f v l : Std.U64) (p : Option Sent) (r : Bool) (nonce : Std.U64) :
    held me f v l p r nonce ⦃ res => HeldRes me f v l p nonce res ⦄ := by
  unfold held
  split
  · exact release_held_spec me f v l p nonce
  · simp [HeldRes]

/-- `HeldRes` gives `Post` when the new lease start and pending write come
from the old state. -/
theorem post_of_held {me now nonce f v l : Std.U64} {p : Option Sent} {s : State}
    {res : State × Command} (h : HeldRes me f v l p nonce res)
    (hl : s.leaseStart? = some l ∨ l ∈ s.sentTimes)
    (hp : ∀ x ∈ p.toList.map (·.at), x ∈ s.sentTimes) :
    Post me s now nonce res := by
  rcases h with rfl | ⟨i, hi, rfl⟩
  · refine ⟨by simp [DeadlineOk], by simp [WriteOk], ?_, ?_⟩
    · intro l' hl'; simp only [State.leaseStart?, Option.some.injEq] at hl'; subst hl'; exact hl
    · intro x hx; exact Or.inr (hp x (by simpa [State.sentTimes] using hx))
  · exact ⟨by simp [DeadlineOk, State.holderSide], by simp [WriteOk, hi],
      by simp [State.leaseStart?], by simp [State.sentTimes]⟩

theorem step_holding (cfg : Config) (me f v l : Std.U64) (p : Option Sent) (ev : Event)
    (now nonce : Std.U64) :
    step cfg me (.Holding f v l p) ev now nonce ⦃ res => Post me (.Holding f v l p) now nonce res ⦄ := by
  cases ev <;> simp only [step, step_holder, session_write]
  case Renew =>
    split
    · rename_i h
      have := succ_le_max h
      progress as ⟨i, hi⟩
      cases p <;> simp_all [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
        State.holderSide]
    · cases p <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
        State.holderSide]
  case Release =>
    progress as ⟨res, hres⟩
    exact post_of_held hres (by simp [State.leaseStart?]) (by intro x hx; simpa [State.sentTimes] using hx)
  all_goals (cases p <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
    State.holderSide])

theorem step_renewing (cfg : Config) (me f v l : Std.U64) (cur : Sent) (p : Option Sent)
    (r : Bool) (ev : Event) (now nonce : Std.U64) :
    step cfg me (.Renewing f v l cur p r) ev now nonce ⦃ res =>
      Post me (.Renewing f v l cur p r) now nonce res ⦄ := by
  have hp : ∀ x ∈ p.toList.map (·.at), x ∈ (State.Renewing f v l cur p r).sentTimes := by
    intro x hx; simp [State.sentTimes] at hx ⊢; exact Or.inr hx
  cases ev <;> simp only [step, step_holder]
  case CasOk =>
    progress as ⟨i, hi⟩
    progress as ⟨res, hres⟩
    exact post_of_held hres (by simp [State.sentTimes]) hp
  case CasConflict rc =>
    cases rc with
    | none => simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
    | some record =>
      simp only []
      split
      · progress as ⟨o, ho⟩
        cases o with
        | none =>
          -- An untracked write of this session landed: hold at the old
          -- lease start, keeping the pending write.
          split
          · split
            · split
              · simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
                  State.holderSide]
              · progress as ⟨res, hres⟩
                exact post_of_held hres (by simp [State.leaseStart?]) hp
            · simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
                State.holderSide]
          · simp_all
        | some t =>
          have := ho t rfl
          progress as ⟨res, hres⟩
          refine post_of_held hres ?_ (by simp)
          right; cases p <;> simp_all [State.sentTimes]
      · simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
  case CasUnknown =>
    progress with is_valid_spec as ⟨b, hb⟩
    split
    · cases p <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
        State.holderSide]
    · unfold abandon
      split <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?]
  all_goals (cases p <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
    State.holderSide])

theorem step_renew_resolving (cfg : Config) (me f v l : Std.U64) (cur : Sent) (p : Option Sent)
    (r : Bool) (ev : Event) (now nonce : Std.U64) :
    step cfg me (.RenewResolving f v l cur p r) ev now nonce ⦃ res =>
      Post me (.RenewResolving f v l cur p r) now nonce res ⦄ := by
  have hp : ∀ x ∈ p.toList.map (·.at), x ∈ (State.RenewResolving f v l cur p r).sentTimes := by
    intro x hx; simp [State.sentTimes] at hx ⊢; exact Or.inr hx
  cases ev <;> simp only [step, step_holder]
  case ReadDone rc =>
    cases rc with
    | none => simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
    | some record =>
      simp only []
      split
      · split
        · split
          · simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
          · split
            · progress as ⟨res, hres⟩
              exact post_of_held hres (by simp [State.leaseStart?]) (by simp [State.sentTimes])
            · progress as ⟨o, ho⟩
              cases o with
              | none =>
                progress as ⟨res, hres⟩
                exact post_of_held hres (by simp [State.leaseStart?]) hp
              | some t =>
                have := ho t rfl
                progress as ⟨res, hres⟩
                refine post_of_held hres ?_ (by simp)
                right; cases p <;> simp_all [State.sentTimes]
        · simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
      · simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]
  case ReadFailed =>
    progress with is_valid_spec as ⟨b, hb⟩
    split
    · cases p <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
        State.holderSide]
    · unfold abandon
      split <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?]
  all_goals (cases p <;> simp [Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?,
    State.holderSide])

/-- Every transition of the core does not panic and satisfies `Post`. -/
theorem step_spec (cfg : Config) (me : Std.U64) (s : State) (ev : Event)
    (now nonce : Std.U64) :
    step cfg me s ev now nonce ⦃ res => Post me s now nonce res ⦄ := by
  cases s with
  | Idle => exact step_idle cfg me ev now nonce
  | Reading d prev pending => exact step_reading cfg me d prev pending ev now nonce
  | Waiting d obs pending => exact step_waiting cfg me d obs pending ev now nonce
  | Writing d fence cur pending => exact step_writing cfg me d fence cur pending ev now nonce
  | Resolving d fence cur pending => exact step_resolving cfg me d fence cur pending ev now nonce
  | Holding f v l p => exact step_holding cfg me f v l p ev now nonce
  | Renewing f v l cur p r => exact step_renewing cfg me f v l cur p r ev now nonce
  | RenewResolving f v l cur p r => exact step_renew_resolving cfg me f v l cur p r ev now nonce
  | Releasing =>
    cases ev <;> simp [step, step_holder, Post, DeadlineOk, WriteOk, State.sentTimes, State.leaseStart?, State.holderSide]

/-! ### Poll cadence -/

/-- A holder step that keeps the lock or releases it sets no timer. -/
theorem sleepPolls_of_held {cfg : Config} {now me f v l nonce : Std.U64} {p : Option Sent}
    {res : State × Command} (h : HeldRes me f v l p nonce res) : SleepPolls cfg now res.2 := by
  rcases h with rfl | ⟨i, hi, rfl⟩ <;> simp [SleepPolls]

/-- P9's poll cadence, per step: whatever the state and event, a timer the
core sets fires no more than one poll interval after `now`. Only `decide`
sets timers; the holder side never does. -/
theorem step_sleep_polls (cfg : Config) (me : Std.U64) (s : State) (ev : Event)
    (now nonce : Std.U64) :
    step cfg me s ev now nonce ⦃ res => SleepPolls cfg now res.2 ⦄ := by
  cases s <;> cases ev <;> simp only [step, step_holder, read, hold, abandon, session_write]
  all_goals
    repeat' (first
      | (simp [SleepPolls]; done)
      | exact succ_le_max ‹_›
      | with_reducible exact decide_sleep_spec _ _ _ _ _ _ _
      | progress with is_valid_spec as ⟨_, _⟩
      | (progress as ⟨_, h⟩; try exact sleepPolls_of_held h)
      | split)

/-- A waiter woken before its deadline, whose lock is neither released nor
past its lease, reads the record again: each wake is a poll. With
`step_sleep_polls`, a waiter reads at least once per poll interval for as
long as the driver delivers its wake-ups on time. -/
theorem waiting_wake_polls (cfg : Config) (me d : Std.U64) (obs : Observation)
    (pending : Option Sent) (now nonce : Std.U64)
    (hrel : obs.released = false)
    (hlease : ¬ (obs.at.val ≤ now.val ∧ cfg.lease.val ≤ now.val - obs.at.val))
    (hd : now.val ≤ d.val) :
    step cfg me (.Waiting d obs pending) .Wake now nonce ⦃ res =>
      res = (.Reading d (some obs) pending, .Read) ⦄ := by
  simp only [step, read]
  progress as ⟨b, hb⟩
  have hb' : b = false := by
    cases b
    · rfl
    · exact absurd ((hb.mp rfl).resolve_left (by simp [hrel])) hlease
  subst hb'
  have hnd : ¬ now > d := by scalar_tac
  simp [hnd]

/-! ### Release while a heartbeat is outstanding -/

/-- A heartbeat is outstanding. -/
def State.heartbeatOut : State → Bool
  | .Renewing .. | .RenewResolving .. => true
  | _ => false

/-- The caller asked to release while a heartbeat was outstanding. -/
def State.releasePending : State → Bool
  | .Renewing _ _ _ _ _ r => r
  | .RenewResolving _ _ _ _ _ r => r
  | _ => false

/-- What the core guarantees while a heartbeat is outstanding (spec 3.2-3.4),
for a step from `s` on `ev` at time `now`:

* a `Release` is remembered, and sends nothing while the heartbeat is out;
* the core issues a read to resolve the heartbeat only while the lease is
  still valid at `now`;
* while a release is pending, the only write the core sends is the release
  itself, never another heartbeat.

So once the lease has run out, no response leads to another read: the
heartbeat's resolution ends with the lock held again, the release write,
`Lost`, `Expired`, or (with a release pending) `NotReleased`. -/
def ReleaseOk (cfg : Config) (s : State) (ev : Event) (now : Std.U64) (res : State × Command) :
    Prop :=
  (s.heartbeatOut = true → ev = .Release →
    res.2 = .Nothing ∧ res.1.heartbeatOut = true ∧ res.1.releasePending = true) ∧
  (s.heartbeatOut = true → res.2 = .Read →
    ∃ l, s.leaseStart? = some l ∧ l.val ≤ now.val ∧ now.val - l.val ≤ cfg.hold.val) ∧
  (s.releasePending = true →
    (∀ e r, res.2 = .Cas e r → r.released = true) ∧
    (res.1.heartbeatOut = true → res.1.releasePending = true))

theorem relok_of_held {cfg : Config} {s : State} {ev : Event} {now me f v l nonce : Std.U64}
    {p : Option Sent} {res : State × Command} (hev : ev ≠ .Release)
    (h : HeldRes me f v l p nonce res) : ReleaseOk cfg s ev now res := by
  rcases h with rfl | ⟨i, hi, rfl⟩ <;> simp [ReleaseOk, State.heartbeatOut, hev]

/-- Every transition of the core satisfies `ReleaseOk`. -/
theorem step_release_spec (cfg : Config) (me : Std.U64) (s : State) (ev : Event)
    (now nonce : Std.U64) :
    step cfg me s ev now nonce ⦃ res => ReleaseOk cfg s ev now res ⦄ := by
  cases s
  case Renewing f v l cur p r =>
    cases ev <;> simp only [step, step_holder]
    case CasOk =>
      progress as ⟨i, hi⟩
      progress as ⟨res, hres⟩
      exact relok_of_held (by simp) hres
    case CasConflict rc =>
      cases rc with
      | none => simp [ReleaseOk, State.heartbeatOut, State.releasePending]
      | some record =>
        simp only []
        split
        · progress as ⟨o, ho⟩
          cases o with
          | none =>
            split
            · split
              · split
                · simp [ReleaseOk, State.heartbeatOut, State.releasePending]
                · progress as ⟨res, hres⟩
                  exact relok_of_held (by simp) hres
              · simp [ReleaseOk, State.heartbeatOut, State.releasePending]
            · simp_all
          | some t =>
            progress as ⟨res, hres⟩
            exact relok_of_held (by simp) hres
        · simp [ReleaseOk, State.heartbeatOut, State.releasePending]
    case CasUnknown =>
      progress with is_valid_spec as ⟨b, hb⟩
      split
      · rename_i hbt
        simp_all [ReleaseOk, State.heartbeatOut, State.releasePending]
      · unfold abandon
        split <;> simp [ReleaseOk, State.heartbeatOut, State.releasePending]
    all_goals simp [ReleaseOk, State.heartbeatOut, State.releasePending]
  case RenewResolving f v l cur p r =>
    cases ev <;> simp only [step, step_holder]
    case ReadDone rc =>
      cases rc with
      | none => simp [ReleaseOk, State.heartbeatOut, State.releasePending]
      | some record =>
        simp only []
        split
        · split
          · split
            · simp [ReleaseOk, State.heartbeatOut, State.releasePending]
            · split
              · progress as ⟨res, hres⟩
                exact relok_of_held (by simp) hres
              · progress as ⟨o, ho⟩
                cases o with
                | none =>
                  progress as ⟨res, hres⟩
                  exact relok_of_held (by simp) hres
                | some t =>
                  progress as ⟨res, hres⟩
                  exact relok_of_held (by simp) hres
          · simp [ReleaseOk, State.heartbeatOut, State.releasePending]
        · simp [ReleaseOk, State.heartbeatOut, State.releasePending]
    case ReadFailed =>
      progress with is_valid_spec as ⟨b, hb⟩
      split
      · rename_i hbt
        simp_all [ReleaseOk, State.heartbeatOut, State.releasePending]
      · unfold abandon
        split <;> simp [ReleaseOk, State.heartbeatOut, State.releasePending]
    all_goals simp [ReleaseOk, State.heartbeatOut, State.releasePending]
  all_goals
    apply WP.spec_mono (step_spec cfg me _ ev now nonce)
    intro _ _
    simp [ReleaseOk, State.heartbeatOut, State.releasePending]

/-! `ReleaseOk` is not vacuous: it rejects the behaviours of the core before
the lease bound on resolution reads (unveil driver-holder-task-lifecycle-bug2,
FINDINGS 2). -/

/-- Reading after the lease ran out (lease start 0, hold 80, now 81), with
no release asked for. -/
example : ¬ ReleaseOk { lease := 100#u64, hold := 80#u64, poll := 100#u64 }
    (.RenewResolving 3#u64 3#u64 0#u64 ⟨11#u64, 50#u64⟩ none false) .ReadFailed 81#u64
    (.RenewResolving 3#u64 3#u64 0#u64 ⟨11#u64, 50#u64⟩ none false, .Read) := by
  simp [ReleaseOk, State.heartbeatOut, State.leaseStart?]

/-- The same with a release pending. -/
example : ¬ ReleaseOk { lease := 100#u64, hold := 80#u64, poll := 100#u64 }
    (.RenewResolving 3#u64 3#u64 0#u64 ⟨11#u64, 50#u64⟩ none true) .ReadFailed 81#u64
    (.RenewResolving 3#u64 3#u64 0#u64 ⟨11#u64, 50#u64⟩ none true, .Read) := by
  simp [ReleaseOk, State.heartbeatOut, State.leaseStart?]

/-- A `Release` during a heartbeat that is dropped. -/
example : ¬ ReleaseOk { lease := 100#u64, hold := 80#u64, poll := 100#u64 }
    (.Renewing 3#u64 3#u64 0#u64 ⟨11#u64, 50#u64⟩ none false) .Release 60#u64
    (.Renewing 3#u64 3#u64 0#u64 ⟨11#u64, 50#u64⟩ none false, .Nothing) := by
  simp [ReleaseOk, State.releasePending, State.heartbeatOut]

/-! ### Release only when asked -/

/-- No release is pending, none is under way, and no write releases the
record. -/
def NoRelease (res : State × Command) : Prop :=
  res.1.releasePending = false ∧ res.1 ≠ .Releasing ∧
  ∀ e r, res.2 = .Cas e r → r.released = false

/-- The core releases only when asked (issue #18): from a state that holds
the lock with no release pending, a step on any event other than `Release`
leaves no release pending, does not enter `Releasing`, and sends no release
write. With `ReleaseOk`, a release write is sent only after a `Release`. -/
theorem step_release_asked (cfg : Config) (me : Std.U64) (s : State) (ev : Event)
    (now nonce : Std.U64) (hs : s.leaseStart?.isSome = true)
    (hr : s.releasePending = false) (hev : ev ≠ .Release) :
    step cfg me s ev now nonce ⦃ res => NoRelease res ⦄ := by
  cases s <;> simp only [State.leaseStart?, Option.isSome] at hs <;>
    simp only [State.releasePending] at hr <;> (try contradiction) <;> (try subst hr) <;>
    cases ev <;> (try contradiction) <;>
    simp only [step, step_holder, held, abandon, session_write]
  all_goals
    repeat' (first
      | (simp [NoRelease, State.releasePending]; done)
      | exact succ_le_max ‹_›
      | progress with is_valid_spec as ⟨_, _⟩
      | progress as ⟨_, _⟩
      | split)

/-- `fence`, which `Lease::guard` reads, names the session's fence while
the lock is held, and nothing otherwise (issue #18). -/
theorem fence_spec (s : State) :
    fence s ⦃ r => r = (match s with
      | .Holding f _ _ _ => some f
      | .Renewing f _ _ _ _ _ => some f
      | .RenewResolving f _ _ _ _ _ => some f
      | _ => none) ⦄ := by
  unfold fence
  cases s <;> simp

/-! ### Timing: when the driver acts

The driver keeps the clocks and the retry budget; these functions decide
the times. Issues #14, #20, #21 and #23 were in this code while it was the
driver's, where no proof reached it. -/

/-- `scalar_tac`, after unfolding `u64::MAX`. -/
macro "sat_tac" : tactic =>
  `(tactic| ((try simp only [core.num.U64.MAX, U64.rMax, U64.max_eq] at *) <;> scalar_tac))

@[progress]
theorem add_sat_spec (a b : Std.U64) :
    add_sat a b ⦃ r => r.val = min (a.val + b.val) U64.max ⦄ := by
  unfold add_sat
  progress as ⟨i, hi⟩
  · sat_tac
  split
  · have : a.val + b.val ≤ U64.max := by sat_tac
    progress as ⟨r, hr⟩
    rw [hr, Nat.min_eq_left this]
  · simp only [WP.spec_ok]
    sat_tac

@[progress]
theorem sub_sat_spec (a b : Std.U64) : sub_sat a b ⦃ r => r.val = a.val - b.val ⦄ := by
  unfold sub_sat
  split
  · progress as ⟨r, hr⟩
    sat_tac
  · simp only [WP.spec_ok]
    sat_tac

/-- A retry waits at most the heartbeat period (issue #14), and the full
period once the budget has no token. -/
theorem retry_delay_spec (cfg : Config) (doubled : Std.U64) (has_token : Bool) :
    retry_delay cfg doubled has_token ⦃ r =>
      r.val ≤ cfg.poll.val ∧
      (has_token = false → r = cfg.poll) ∧
      (has_token = true → doubled.val ≤ cfg.poll.val → r = doubled) ⦄ := by
  unfold retry_delay
  cases has_token
  · simp
  · simp only [↓reduceIte]
    split
    · simp only [WP.spec_ok]
      refine ⟨le_rfl, by simp, fun h => ?_⟩
      sat_tac
    · simp only [WP.spec_ok]
      refine ⟨by sat_tac, by simp, fun _ _ => trivial⟩

/-- The first heartbeat of a lease goes a period after its start, or at
once if that has passed. -/
theorem first_heartbeat_spec (cfg : Config) (l now : Std.U64) :
    first_heartbeat cfg l now ⦃ r =>
      r.val = max (min (l.val + cfg.poll.val) U64.max) now.val ⦄ := by
  unfold first_heartbeat
  progress as ⟨due, hd⟩
  split
  · simp only [WP.spec_ok]; sat_tac
  · simp only [WP.spec_ok]; sat_tac

/-- The heartbeat after one sent at `now`, which was due at `slot`: a
period after `now` if that one was overdue (issue #21), and otherwise the
next slot if it is still ahead. Either way it is after `now`. -/
theorem next_heartbeat_spec (cfg : Config) (slot now : Std.U64) (overdue : Bool) :
    next_heartbeat cfg slot now overdue ⦃ r =>
      (overdue = true → r.val = min (now.val + cfg.poll.val) U64.max) ∧
      (overdue = false → now.val < min (slot.val + cfg.poll.val) U64.max →
        r.val = min (slot.val + cfg.poll.val) U64.max) ∧
      (now.val < U64.max → 0 < cfg.poll.val → now.val < r.val) ⦄ := by
  unfold next_heartbeat
  progress as ⟨n, hn⟩
  split
  · progress as ⟨r, hr⟩
    refine ⟨fun _ => hr, fun h1 h2 => ?_, fun _ _ => ?_⟩ <;> simp_all <;> sat_tac
  · split
    · progress as ⟨r, hr⟩
      refine ⟨fun _ => hr, fun _ h2 => ?_, fun _ _ => ?_⟩ <;> sat_tac
    · simp only [WP.spec_ok]
      refine ⟨fun h => ?_, fun _ _ => hn, fun _ _ => ?_⟩ <;> simp_all <;> sat_tac

/-- When a failed read is retried (spec P8; issues #20, #23). With no
deadline, after the delay. With one: past it, nothing is waited for; a
retry is never in the past, never past the deadline and never later than
the delay asks; if a read sent now could still be answered before the
deadline, the retry goes out early enough to be answered before it too; and
nothing is retried only when the delay ends past the deadline and no read
could be answered before it anyway. -/
theorem retry_at_spec (now delay : Std.U64) (deadline : Option Std.U64) (rpc : Std.U64) :
    retry_at now delay deadline rpc ⦃ r =>
      (deadline = none → ∃ t, r = .At t ∧ t.val = min (now.val + delay.val) U64.max) ∧
      ∀ d, deadline = some d →
        (d.val < now.val → r = .GiveUp now) ∧
        (now.val ≤ d.val →
          (∀ t, r = .At t →
            now.val ≤ t.val ∧ t.val ≤ d.val ∧ t.val ≤ now.val + delay.val ∧
            (now.val + rpc.val < d.val → t.val + rpc.val ≤ d.val)) ∧
          (∀ t, r = .GiveUp t →
            t.val = min (d.val + 1) U64.max ∧ d.val < now.val + delay.val ∧
            d.val ≤ now.val + rpc.val)) ⦄ := by
  unfold retry_at
  progress as ⟨a, ha⟩
  cases deadline with
  | none => simp [ha]
  | some d =>
    simp only []
    split
    · simp only [WP.spec_ok]
      refine ⟨by simp, fun d' hd => ?_⟩
      simp only [Option.some.injEq] at hd; subst hd
      refine ⟨fun _ => ?_, fun h => ?_⟩ <;> simp_all <;> sat_tac
    · progress as ⟨last, hl⟩
      split
      · simp only [WP.spec_ok]
        refine ⟨by simp, fun d' hd => ?_⟩
        simp only [Option.some.injEq] at hd; subst hd
        refine ⟨fun h => by sat_tac, fun _ => ⟨fun t ht => ?_, fun t ht => by simp at ht⟩⟩
        simp only [Retry.At.injEq] at ht; subst ht
        refine ⟨?_, ?_, ?_, fun _ => ?_⟩ <;> sat_tac
      · split
        · simp only [WP.spec_ok]
          refine ⟨by simp, fun d' hd => ?_⟩
          simp only [Option.some.injEq] at hd; subst hd
          refine ⟨fun h => by sat_tac, fun _ => ⟨fun t ht => ?_, fun t ht => by simp at ht⟩⟩
          simp only [Retry.At.injEq] at ht; subst ht
          refine ⟨?_, ?_, ?_, fun _ => ?_⟩ <;> sat_tac
        · split
          · simp only [WP.spec_ok]
            refine ⟨by simp, fun d' hd => ?_⟩
            simp only [Option.some.injEq] at hd; subst hd
            refine ⟨fun h => by sat_tac, fun _ => ⟨fun t ht => ?_, fun t ht => by simp at ht⟩⟩
            simp only [Retry.At.injEq] at ht; subst ht
            refine ⟨?_, ?_, ?_, fun _ => ?_⟩ <;> sat_tac
          · progress as ⟨g, hg⟩
            refine ⟨by simp, fun d' hd => ?_⟩
            simp only [Option.some.injEq] at hd; subst hd
            refine ⟨fun h => by sat_tac, fun _ => ⟨fun t ht => by simp at ht, fun t ht => ?_⟩⟩
            simp only [Retry.GiveUp.injEq] at ht; subst ht
            refine ⟨hg, ?_, ?_⟩ <;> sat_tac

/-- The driver stops waiting at an acquiring state's deadline and, while a
heartbeat is out, at the end of the lease: the lease is valid at no later
time. Other states have no limit. -/
theorem give_up_at_spec (cfg : Config) (s : State) :
    give_up_at cfg s ⦃ r =>
      (s.deadline?.isSome = true → r = s.deadline?) ∧
      (s.heartbeatOut = true → ∀ l, s.leaseStart? = some l →
        ∃ t, r = some t ∧ t.val = min (l.val + cfg.hold.val) U64.max ∧ ∀ now : Std.U64,
          l.val ≤ now.val → now.val - l.val ≤ cfg.hold.val → now.val ≤ t.val) ∧
      (s.deadline?.isSome = false → s.heartbeatOut = false → r = none) ⦄ := by
  unfold give_up_at
  cases s
  case Renewing f v l cur p rel =>
    simp only []
    progress as ⟨t, ht⟩
    refine ⟨by simp [State.deadline?], ?_, by simp [State.heartbeatOut]⟩
    intro _ l' hl'
    simp only [State.leaseStart?, Option.some.injEq] at hl'
    subst hl'
    exact ⟨t, rfl, ht, fun now h1 h2 => by sat_tac⟩
  case RenewResolving f v l cur p rel =>
    simp only []
    progress as ⟨t, ht⟩
    refine ⟨by simp [State.deadline?], ?_, by simp [State.heartbeatOut]⟩
    intro _ l' hl'
    simp only [State.leaseStart?, Option.some.injEq] at hl'
    subst hl'
    exact ⟨t, rfl, ht, fun now h1 h2 => by sat_tac⟩
  all_goals simp [State.deadline?, State.heartbeatOut]

end LockCore
