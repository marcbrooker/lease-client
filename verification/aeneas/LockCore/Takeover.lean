/-
P9 for one waiter: a waiter takes over from a crashed holder within a bounded
time and a bounded number of steps.

The setting (`Takeover.Frozen`): the store's record is unreleased, written by
another client, and no longer changes, because its holder crashed. The
environment (`Takeover.Allowed`) answers every read with that record within
`rpc` milliseconds of the read being sent, lets every write expecting its
version succeed within `rpc`, and fires every timer on time. The waiter has
observed the record at `obs.at`; `T = obs.at + lease`.

`takeover_step` shows that each step on an allowed event keeps the waiter in
`Takeover.Inv` and lowers a measure, or acquires the lock, and that every
event happens by `T + 2 * rpc`. `takeover_path` turns that into runs: within
`μ ≤ 3 * (T + 2 * rpc + 1) + 2` events the waiter acquires, by
`T + 2 * rpc`. `takeover_entry` shows how a waiter gets there: the first read
after the crash that returns the record puts it in `Inv`, or makes it write
at once.

Time is the core's local clock in whole milliseconds. That the driver
answers within `rpc_timeout` and fires timers on time, and how local time
relates to real time (`LockCore.Clocks`), are outside this file.
-/
import LockCore.Proofs

open Aeneas Aeneas.Std Result

set_option Aeneas.Deprecated.progressWarning false

namespace LockCore

theorem wake_at_window (cfg : Config) (obs : Observation) (deadline now : Std.U64)
    (hpoll : 1 ≤ cfg.poll.val) (hd : obs.at.val + cfg.lease.val ≤ deadline.val)
    (hnow : now.val < obs.at.val + cfg.lease.val) :
    wake_at cfg obs deadline now ⦃ w =>
      now.val < w.val ∧ w.val ≤ obs.at.val + cfg.lease.val ⦄ := by
  unfold wake_at
  have h1 : obs.at ≤ deadline := by scalar_tac
  simp only [h1, ↓reduceIte]
  progress as ⟨i, hi⟩
  have h2 : i ≥ cfg.lease := by scalar_tac
  simp only [h2, ↓reduceIte]
  progress as ⟨j, hj⟩
  have h3 : now ≤ j := by scalar_tac
  simp only [h3, ↓reduceIte]
  progress as ⟨k, hk⟩
  split
  · progress as ⟨w, hw⟩
    constructor <;> scalar_tac
  · simp only [WP.spec_ok]
    constructor <;> scalar_tac

/-- A record written by another client is never this client's own write. -/
theorem landed_other (me : Std.U64) (r : Record) (p : Option Sent) (h : r.owner ≠ me) :
    landed me r p = ok none := by
  unfold landed written_by
  cases p <;> simp [h]

/-- Observing a record: its version and released flag, timed from now unless
it is the version already observed. -/
theorem observe_some (r : Record) (prev : Option Observation) (now : Std.U64) :
    observe (some r) prev now ⦃ o =>
      o.version = some r.version ∧ o.released = r.released ∧
      (o.at = now ∨ ∃ p, prev = some p ∧ p.version = some r.version ∧ o.at = p.at) ⦄ := by
  unfold observe
  cases prev with
  | none => simp
  | some p =>
    simp only []
    unfold same_version
    cases hv : p.version with
    | none => simp
    | some x =>
      simp only []
      by_cases hx : x = r.version
      · subst hx; simp [hv]
      · simp [hx]

/-- Observing the version already observed changes nothing. -/
theorem observe_same (r : Record) (obs : Observation) (now : Std.U64)
    (hv : obs.version = some r.version) (hr : obs.released = r.released) :
    observe (some r) (some obs) now = ok obs := by
  unfold observe same_version
  simp [hv]
  cases obs; simp_all

/-- `decide` for a waiter that has observed an unreleased record at
`obs.at`, before its deadline: at or after the lease's end `T` it writes,
expecting that record's version; before `T` it sleeps until some time in
`(now, T]`. -/
theorem decide_frozen (cfg : Config) (me d : Std.U64) (obs : Observation) (p : Option Sent)
    (now nonce v : Std.U64) (hpoll : 1 ≤ cfg.poll.val) (hv : obs.version = some v)
    (hrel : obs.released = false) (hroom : v.val < U64.max)
    (hd : obs.at.val + cfg.lease.val ≤ d.val) (hnd : now.val ≤ d.val) :
    decide cfg me d obs p now nonce ⦃ res =>
      (obs.at.val + cfg.lease.val ≤ now.val ∧ ∃ f cur r, res = (.Writing d f cur p, .Cas (some v) r)) ∨
      (now.val < obs.at.val + cfg.lease.val ∧ ∃ w : Std.U64,
        res = (.Waiting d obs p, .SleepUntil w) ∧ now.val < w.val ∧
        w.val ≤ obs.at.val + cfg.lease.val) ⦄ := by
  unfold decide
  have h1 : ¬ now > d := by scalar_tac
  simp only [h1, ↓reduceIte]
  progress as ⟨b, hb⟩
  split
  · rename_i hbt
    have hT : obs.at.val + cfg.lease.val ≤ now.val := by
      have := hb.mp hbt; simp [hrel] at this; omega
    unfold next_version
    simp only [hv]
    have h2 : v < core.num.U64.MAX := by simp [core.num.U64.MAX, U64.rMax]; scalar_tac
    simp only [h2, ↓reduceIte]
    progress as ⟨x, hx⟩
    exact Or.inl ⟨hT, _, _, _, rfl, rfl⟩
  · rename_i hbf
    have hT : now.val < obs.at.val + cfg.lease.val := by
      by_contra hc
      exact hbf (hb.mpr (Or.inr ⟨by omega, by omega⟩))
    progress with wake_at_window as ⟨w, hw1, hw2⟩
    exact Or.inr ⟨hT, w, rfl, hw1, hw2⟩

/-- What a waiter's `decide` leads to while the record stays put: a write at
or after `T`, or a sleep to some time in `(now, T]`. -/
def NextDecide (d : Std.U64) (v : Std.U64) (obs : Observation) (p : Option Sent) (T : Nat)
    (now : Nat) (res : State × Command) : Prop :=
  (T ≤ now ∧ ∃ f cur r, res = (.Writing d f cur p, .Cas (some v) r)) ∨
  (now < T ∧ ∃ w : Std.U64, res = (.Waiting d obs p, .SleepUntil w) ∧ now < w.val ∧ w.val ≤ T)

/-- What a waiter's step can lead to: `NextDecide`, or a read before `T`. -/
def Next (d : Std.U64) (v : Std.U64) (obs : Observation) (p : Option Sent) (T : Nat)
    (now : Nat) (res : State × Command) : Prop :=
  NextDecide d v obs p T now res ∨ (now < T ∧ res = (.Reading d (some obs) p, .Read))

/-- A waiter woken at or before the end `T` of the lease it waits out reads
again, or, at `T`, writes. -/
theorem wake_frozen (cfg : Config) (me d : Std.U64) (obs : Observation) (p : Option Sent)
    (now nonce v : Std.U64) (hpoll : 1 ≤ cfg.poll.val) (hv : obs.version = some v)
    (hrel : obs.released = false) (hroom : v.val < U64.max)
    (hd : obs.at.val + cfg.lease.val ≤ d.val)
    (hle : now.val ≤ obs.at.val + cfg.lease.val) :
    step cfg me (.Waiting d obs p) .Wake now nonce ⦃ res =>
      Next d v obs p (obs.at.val + cfg.lease.val) now.val res ⦄ := by
  rcases Nat.lt_or_ge now.val (obs.at.val + cfg.lease.val) with hlt | hge
  · apply WP.spec_mono (waiting_wake_polls cfg me d obs p now nonce hrel (by omega) (by omega))
    intro res hres; subst hres
    exact Or.inr ⟨hlt, rfl⟩
  · unfold step
    simp only []
    progress as ⟨b, hb⟩
    have hbt : b = true := hb.mpr (Or.inr ⟨by omega, by omega⟩)
    simp only [hbt, ↓reduceIte]
    apply WP.spec_mono (decide_frozen cfg me d obs p now nonce v hpoll hv hrel hroom hd (by omega))
    intro res hres
    rcases hres with h | ⟨h, -⟩
    · exact Or.inl (Or.inl h)
    · omega

/-- A waiter's read answered with the record it already observed, by
another client, before its deadline: it writes once the lease has run out,
and otherwise sleeps until some time before then. -/
theorem readdone_frozen (cfg : Config) (me d : Std.U64) (obs : Observation) (p : Option Sent)
    (rec : Record) (now nonce : Std.U64) (hpoll : 1 ≤ cfg.poll.val)
    (hv : obs.version = some rec.version) (hrel : obs.released = false)
    (hrrel : rec.released = false) (hown : rec.owner ≠ me) (hroom : rec.version.val < U64.max)
    (hd : obs.at.val + cfg.lease.val ≤ d.val) (hnd : now.val ≤ d.val) :
    step cfg me (.Reading d (some obs) p) (.ReadDone (some rec)) now nonce ⦃ res =>
      NextDecide d rec.version obs p (obs.at.val + cfg.lease.val) now.val res ⦄ := by
  unfold step
  simp only [landed_other me rec p hown, bind_ok, observe_same rec obs now hv (by rw [hrel, hrrel])]
  exact decide_frozen cfg me d obs p now nonce rec.version hpoll hv hrel hroom hd hnd

/-- A write that succeeds acquires the lock. -/
theorem casok_writing (cfg : Config) (me d f : Std.U64) (cur : Sent) (p : Option Sent)
    (now nonce : Std.U64) :
    step cfg me (.Writing d f cur p) .CasOk now nonce = ok (.Holding f f cur.at none, .Acquired f) := by
  simp [step]

/-! ### Runs against a crashed holder -/

namespace Takeover

/-- The setting: the store's record is `rec`, written by another client,
not released, and it no longer changes (its holder crashed). The waiter
observed it at `obs.at`, polls (`poll ≥ 1`), and its deadline leaves room
for the lease, plus one answer, after that observation. -/
structure Frozen (cfg : Config) (me d : Std.U64) (rec : Record) (obs : Observation)
    (rpc : Nat) : Prop where
  poll : 1 ≤ cfg.poll.val
  version : obs.version = some rec.version
  released : obs.released = false
  rec_released : rec.released = false
  other : rec.owner ≠ me
  room : rec.version.val < U64.max
  deadline : obs.at.val + cfg.lease.val + rpc ≤ d.val

/-- What the waiter is waiting for: the answer to a read or a write sent at
`ts`, or a timer set for `w`. -/
inductive Out
  | read (ts : Nat)
  | sleep (w : Nat)
  | cas (ts : Nat)

/-- What the waiter waits for after a command, issued at `t`. -/
def outOf : Command → Nat → Out
  | .SleepUntil w, _ => .sleep w.val
  | .Cas _ _, t => .cas t
  | _, t => .read t

/-- The environment after the crash: every read is answered with `rec`
within `rpc` of being sent, every write (expecting `rec`'s version) succeeds
within `rpc`, and every timer fires on time. -/
inductive Allowed (rec : Record) (rpc : Nat) : Out → Event → Nat → Prop
  | read {ts t : Nat} : ts ≤ t → t ≤ ts + rpc → Allowed rec rpc (.read ts) (.ReadDone (some rec)) t
  | wake {w : Nat} : Allowed rec rpc (.sleep w) .Wake w
  | casOk {ts t : Nat} : ts ≤ t → t ≤ ts + rpc → Allowed rec rpc (.cas ts) .CasOk t

section
variable (cfg : Config) (d : Std.U64) (obs : Observation) (p : Option Sent) (rpc : Nat)

/-- The end of the lease the waiter waits out. -/
def T : Nat := obs.at.val + cfg.lease.val

/-- The bound: the lease's end plus two answers. -/
def B : Nat := T cfg obs + 2 * rpc

/-- The waiter's possible configurations: waiting for a timer at or before
`T`, for the answer to a read sent at or before `T`, or for the answer to a
write sent at most one answer after `T`. -/
def Inv : State → Out → Prop
  | .Waiting d' o p', .sleep w => d' = d ∧ o = obs ∧ p' = p ∧ w ≤ T cfg obs
  | .Reading d' (some o) p', .read ts => d' = d ∧ o = obs ∧ p' = p ∧ ts ≤ T cfg obs
  | .Writing d' _ _ _, .cas ts => d' = d ∧ ts ≤ T cfg obs + rpc
  | _, _ => False

def time : Out → Nat
  | .read t => t
  | .sleep w => w
  | .cas t => t

def rank : Out → Nat
  | .read _ => 1
  | .sleep _ => 2
  | .cas _ => 0

/-- A measure that every step lowers. -/
def μ (o : Out) : Nat := 3 * (B cfg obs rpc + 1 - time o) + rank o

end

variable {cfg : Config} {me d : Std.U64} {rec : Record} {obs : Observation} {p : Option Sent}
  {rpc : Nat}

set_option maxHeartbeats 1000000 in
/-- **One step against a crashed holder.** From any configuration in `Inv`,
on any event the environment allows at time `t`, the core's step succeeds,
`t` is at most `B`, and the step either acquires the lock or reaches another
configuration in `Inv` with a smaller measure. -/
theorem takeover_step (hf : Frozen cfg me d rec obs rpc) {s : State} {o : Out} {ev : Event}
    {t : Nat} (hi : Inv cfg d obs p rpc s o) (ha : Allowed rec rpc o ev t) (now nonce : Std.U64)
    (hnow : now.val = t) :
    step cfg me s ev now nonce ⦃ res => t ≤ B cfg obs rpc ∧
      ((∃ f, res.2 = .Acquired f) ∨
        (Inv cfg d obs p rpc res.1 (outOf res.2 t) ∧
          μ cfg obs rpc (outOf res.2 t) < μ cfg obs rpc o)) ⦄ := by
  have hd := hf.deadline
  cases ha with
  | read hts htr =>
    subst hnow
    cases s <;> simp only [Inv] at hi
    case Reading d' po p' =>
      cases po with
      | none => simp only [Inv] at hi
      | some o' =>
        simp only [Inv] at hi
        obtain ⟨rfl, rfl, rfl, hts'⟩ := hi
        apply WP.spec_mono (readdone_frozen cfg me d' o' p' rec now nonce hf.poll hf.version
          hf.released hf.rec_released hf.other hf.room (by omega) (by simp only [T] at hts'; omega))
        intro res hres
        simp only [T] at hts'
        refine ⟨by simp only [B, T]; omega, Or.inr ?_⟩
        rcases hres with ⟨hT, f, cur, r, rfl⟩ | ⟨hT, w, rfl, hw1, hw2⟩
        · simp only [outOf, Inv, μ, B, T, time, rank, true_and]; omega
        · simp only [outOf, Inv, μ, B, T, time, rank, true_and]; omega
  | wake =>
    subst hnow
    cases s <;> simp only [Inv] at hi
    case Waiting d' o' p' =>
      obtain ⟨rfl, rfl, rfl, hw⟩ := hi
      simp only [T] at hw
      apply WP.spec_mono (wake_frozen cfg me d' o' p' now nonce rec.version hf.poll hf.version
        hf.released hf.room (by omega) (by omega))
      intro res hres
      refine ⟨by simp only [B, T]; omega, Or.inr ?_⟩
      rcases hres with (⟨hT, f, cur, r, rfl⟩ | ⟨hT, w', rfl, hw1, hw2⟩) | ⟨hT, rfl⟩
      · simp only [outOf, Inv, μ, B, T, time, rank, true_and]; omega
      · simp only [outOf, Inv, μ, B, T, time, rank, true_and]; omega
      · simp only [outOf, Inv, μ, B, T, time, rank, true_and]; omega
  | casOk hts htr =>
    subst hnow
    cases s <;> simp only [Inv] at hi
    case Writing d' f cur p' =>
      obtain ⟨rfl, hts'⟩ := hi
      rw [casok_writing]
      simp only [WP.spec_ok]
      exact ⟨by simp only [B, T] at hts' ⊢; omega, Or.inl ⟨f, rfl⟩⟩

/-- A run of `n` steps from `(s₀, o₀)`, each on an event the environment
allows, none of which acquires the lock. -/
inductive Path (cfg : Config) (me : Std.U64) (rec : Record) (rpc : Nat) (s₀ : State) (o₀ : Out) :
    State → Out → Nat → Prop
  | refl : Path cfg me rec rpc s₀ o₀ s₀ o₀ 0
  | step {s o n ev t s' cmd} {now nonce : Std.U64} :
      Path cfg me rec rpc s₀ o₀ s o n → Allowed rec rpc o ev t → now.val = t →
      step cfg me s ev now nonce = ok (s', cmd) → (∀ f, cmd ≠ .Acquired f) →
      Path cfg me rec rpc s₀ o₀ s' (outOf cmd t) (n + 1)

/-- **A waiter takes over from a crashed holder, within a bounded number of
steps and by `T + 2 * rpc`.** Every run from a configuration in `Inv` stays
in `Inv` and is shorter than the starting measure, so within
`μ o₀ ≤ 3 * (B + 1) + 2` events the waiter acquires the lock (each
configuration in `Inv` has an event the environment allows, and
`takeover_step` shows the core takes it); and every event, the acquiring
one included, happens by `B = obs.at + lease + 2 * rpc`. -/
theorem takeover_path (hf : Frozen cfg me d rec obs rpc) {s₀ s : State} {o₀ o : Out} {n : Nat}
    (h0 : Inv cfg d obs p rpc s₀ o₀) (h : Path cfg me rec rpc s₀ o₀ s o n) :
    Inv cfg d obs p rpc s o ∧ μ cfg obs rpc o + n ≤ μ cfg obs rpc o₀ := by
  induction h with
  | refl => exact ⟨h0, by omega⟩
  | @step _ _ _ _ _ _ _ now nonce _ ha hnow hst hna ih =>
    obtain ⟨hi, hm⟩ := ih
    have := takeover_step (p := p) hf hi ha now nonce hnow
    rw [hst] at this
    simp only [WP.spec_ok] at this
    obtain ⟨-, hacq | ⟨hi', hlt⟩⟩ := this
    · obtain ⟨f, hf'⟩ := hacq; exact absurd hf' (hna f)
    · exact ⟨hi', by omega⟩

/-- Every configuration in `Inv` has an event the environment allows. -/
theorem allowed_exists (o : Out) : ∃ ev t, Allowed rec rpc o ev t := by
  cases o with
  | read ts => exact ⟨_, ts, .read le_rfl (by omega)⟩
  | sleep w => exact ⟨_, w, .wake⟩
  | cas ts => exact ⟨_, ts, .casOk le_rfl (by omega)⟩

/-- **How a waiter gets there.** A waiter reading, with any earlier
observation `prev`, whose read is answered at `t` with the crashed holder's
record, either writes at once (its earlier observation of the same record
is a lease old) or enters `Inv` for an observation at or before `t` (later
reads of the same record keep that time). This needs the deadline to leave
room for the lease and one answer after `t`, and the earlier observation not
to be in the future. Either way it acquires by `t + lease + 2 * rpc`. -/
theorem takeover_entry (cfg : Config) (me d : Std.U64) (prev : Option Observation)
    (p : Option Sent) (rec : Record) (rpc : Nat) (now nonce : Std.U64)
    (hpoll : 1 ≤ cfg.poll.val) (hrrel : rec.released = false) (hown : rec.owner ≠ me)
    (hroom : rec.version.val < U64.max) (hd : now.val + cfg.lease.val + rpc ≤ d.val)
    (hprev : ∀ q, prev = some q → q.at.val ≤ now.val) :
    step cfg me (.Reading d prev p) (.ReadDone (some rec)) now nonce ⦃ res =>
      ∃ o : Observation, o.at.val ≤ now.val ∧ Frozen cfg me d rec o rpc ∧
        (Inv cfg d o p rpc res.1 (outOf res.2 now.val) ∨
          ∃ f cur r, res = (.Writing d f cur p, .Cas (some rec.version) r)) ⦄ := by
  unfold step
  simp only [landed_other me rec p hown, bind_ok]
  progress with observe_some as ⟨o, hov, hor, hoat⟩
  have hoat' : o.at.val ≤ now.val := by
    rcases hoat with h | ⟨q, hq, -, h⟩
    · rw [h]
    · rw [h]; exact hprev q hq
  have hf : Frozen cfg me d rec o rpc :=
    ⟨hpoll, hov, by rw [hor, hrrel], hrrel, hown, hroom, by omega⟩
  apply WP.spec_mono (decide_frozen cfg me d o p now nonce rec.version hpoll hov
    (by rw [hor, hrrel]) hroom (by omega) (by omega))
  intro res hres
  refine ⟨o, hoat', hf, ?_⟩
  rcases hres with ⟨hT, f, cur, r, rfl⟩ | ⟨hT, w, rfl, hw1, hw2⟩
  · exact Or.inr ⟨f, cur, r, rfl⟩
  · left; simp only [outOf, Inv, T, true_and]; omega

/-- A record written by another client is not this attempt's own write. -/
theorem own_write_other (me : Std.U64) (r : Record) (cur : Sent) (p : Option Sent)
    (h : r.owner ≠ me) : own_write me r cur p = ok none := by
  unfold own_write written_by
  cases p <;> simp [h]

/-- A takeover write answered `Unknown` before the deadline is resolved by a
read; nothing else happens. -/
theorem takeover_cas_unknown (cfg : Config) (me d f : Std.U64) (cur : Sent) (p : Option Sent)
    (now nonce : Std.U64) (hd : now.val ≤ d.val) :
    step cfg me (.Writing d f cur p) .CasUnknown now nonce =
      ok (.Resolving d f cur p, .Read) := by
  have : ¬ now > d := by scalar_tac
  simp [step, this]

/-- **A takeover write answered `Unknown` costs at most one more lease
(spec P9; issue #6).** When the read that resolves it finds the crashed
holder's record unchanged (the write did not land), the waiter starts the
takeover again, as `takeover_entry` does, from an observation made at the
read's answer `now`: it writes at once, or enters `Inv`, and with
`takeover_path` acquires by `now + lease + 2 * rpc`. The write it gave up on
stays pending, so if it lands later it is still recognised. So each
`Unknown` that did not land adds at most one lease and three answers to the
takeover. -/
theorem takeover_unknown (cfg : Config) (me d f : Std.U64) (cur : Sent) (p : Option Sent)
    (rec : Record) (rpc : Nat) (now nonce : Std.U64)
    (hpoll : 1 ≤ cfg.poll.val) (hrrel : rec.released = false) (hown : rec.owner ≠ me)
    (hroom : rec.version.val < U64.max) (hd : now.val + cfg.lease.val + rpc ≤ d.val) :
    step cfg me (.Resolving d f cur p) (.ReadDone (some rec)) now nonce ⦃ res =>
      ∃ o : Observation, o.at = now ∧ Frozen cfg me d rec o rpc ∧
        (Inv cfg d o (some cur) rpc res.1 (outOf res.2 now.val) ∨
          ∃ f' cur' r, res = (.Writing d f' cur' (some cur), .Cas (some rec.version) r)) ⦄ := by
  unfold step
  simp only [own_write_other me rec cur p hown, bind_ok]
  progress with observe_some as ⟨o, hov, hor, hoat⟩
  have hoat' : o.at = now := by
    rcases hoat with h | ⟨q, hq, -, -⟩
    · exact h
    · simp at hq
  have hf : Frozen cfg me d rec o rpc :=
    ⟨hpoll, hov, by rw [hor, hrrel], hrrel, hown, hroom, by rw [hoat']; omega⟩
  apply WP.spec_mono (decide_frozen cfg me d o (some cur) now nonce rec.version hpoll hov
    (by rw [hor, hrrel]) hroom (by rw [hoat']; omega) (by omega))
  intro res hres
  refine ⟨o, hoat', hf, ?_⟩
  rcases hres with ⟨hT, f, cur, r, rfl⟩ | ⟨hT, w, rfl, hw1, hw2⟩
  · exact Or.inr ⟨f, cur, r, rfl⟩
  · left; simp only [outOf, Inv, T, true_and]; rw [hoat'] at *; omega

end Takeover

end LockCore
