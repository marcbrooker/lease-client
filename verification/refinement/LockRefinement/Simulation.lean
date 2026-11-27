/-
The refinement theorem: every step of the extracted Rust core is matched by
zero, one or two steps of the same client in the Veil protocol model.

`step_sim` is stated for every core state, event, time and nonce. Its
hypotheses are the abstraction relation `R`, the event relation `E` (the
model's response slot holds what the event carries), the model's clock and
nonce counter agreeing with the core's arguments, and the protocol flags
being set as the core implements them (`Good`).
-/
import LockRefinement.Relation

open Aeneas Aeneas.Std Result
open LockProtocol

namespace LockRefinement

set_option maxHeartbeats 2000000
set_option Aeneas.Deprecated.progressWarning false

section
variable {cfg : LockCore.Config} {th : VT} {c : Client} {s : VS}

theorem u64_val_ne {a b : Std.U64} (h : a ≠ b) : a.val ≠ b.val := by
  intro h'; apply h; scalar_tac

theorem u64_eq_of_val {a b : Std.U64} (h : a.val = b.val) : a = b := by scalar_tac

/-- Fields an action that ends in `becomeHolder … |>.clearReq` leaves as the
core's `Holding` needs them. -/
theorem R_holding {v : View} {f ver l : Std.U64}
    (hph : v.phase = .holding) (hh : v.holds = true) (hf : v.myFence = f.val)
    (hv : v.myVer = ver.val) (hl : v.stamp = l.val) (hrq : v.rq = .empty) (hrd : v.rd = .empty)
    (hov : v.obsValid = false) (hpv : v.pendValid = false) :
    R (.Holding f ver l none) v := ⟨hph, hh, hf, hv, hl, hrq, hrd, hov, hpv⟩

theorem verN_lt (hg : Good th cfg) (o : Option Std.U64) : verN o < th.maxVer := by
  cases o with
  | none => have := hg.maxVer 0#u64; simp [verN]; omega
  | some x => have := hg.maxVer x; simp [verN]; omega

/-- Giving up from any acquiring phase lands in the core's `Idle`. -/
theorem giveUp_idle (hph : s.phase c = .reading ∨ s.phase c = .waiting ∨ s.phase c = .acquiring)
    (hh : s.holds c = false) : Sim th c s (.Idle, .NotAcquired) := by
  obtain ⟨s', ha, hv, hnw, -⟩ := giveUp_sim (th := th) (c := c) (s := s) hph
  refine Sim.single ha ?_ ?_ hnw <;> rw [hv] <;>
    simp [R, CmdR, view, View.clearReq, View.clearResp, View.clearRead, View.clearObs,
      View.clearPend, hh]

/-- The waiter's decision (`decide`) is simulated by giving up, sending the
conditional write, or (for a sleep) no step at all. -/
theorem decide_sim (hg : Good th cfg) {deadline : Std.U64} {obs : LockCore.Observation}
    {pending : Option LockCore.Sent} {now nonce : Std.U64}
    (hR : R (.Waiting deadline obs pending) (view s c))
    (hnow : s.now = now.val) (hn : s.nonceCtr = nonce.val) (hn1 : 1 ≤ nonce.val) :
    LockCore.decide cfg c deadline obs pending now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR
  simp only [R, ObsR, view] at hR'
  obtain ⟨hph, hrq, hrd, ⟨hov, hver, hrel, htime, hpos⟩, hpend, hholds⟩ := hR'
  unfold LockCore.decide
  split
  · simp only [WP.spec_ok]
    exact giveUp_idle (Or.inr (Or.inl hph)) hholds
  · progress as ⟨b, hb⟩
    split
    · progress as ⟨o, ho⟩
      rcases o with _ | v
      · simp only [WP.spec_ok]
        exact giveUp_idle (Or.inr (Or.inl hph)) hholds
      · have hv' := ho v rfl
        simp only [WP.spec_ok]
        have h5 : s.obsRel c = true ∨ s.obsTime c + th.waitMin ≤ s.now := by
          rw [hg.waitMin, htime, hnow, hrel]
          rcases (hb.mp (by assumption)) with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr (by omega)
        have h6 : s.obsVer c < th.maxVer := by rw [hver]; exact verN_lt hg _
        obtain ⟨s', ha, hview, hnw, hnc⟩ :=
          sendAcquire_sim (th := th) (c := c) (s := s) hph hrq hrd hov h5 h6
        refine Sim.single ha ?_ ?_ hnw <;> rw [hview]
        · cases hp : obs.version <;> cases pending <;>
            simp_all [R, PendR, verN, view, View.clearObs]
        · cases hp : obs.version <;>
            simp_all [CmdR, verN, view, View.clearObs]
    · -- Not yet: sleep until the next poll, the lease's end, or the
      -- deadline. Sleeping takes no model step.
      progress as ⟨w, hw⟩
      exact Sim.stutter hR (by simp [CmdR])

/-! ## The observe-then-decide pattern -/

def relOf : Option LockCore.Record → Bool
  | none => true
  | some x => x.released

theorem verN_inj {a b : Option Std.U64} (ha : ∀ x, a = some x → 1 ≤ x.val)
    (hb : ∀ x, b = some x → 1 ≤ x.val) : verN a = verN b ↔ a = b := by
  cases a <;> cases b <;> simp_all [verN]
  · omega
  · omega
  · rename_i x y; constructor
    · intro h; scalar_tac
    · intro h; subst h; rfl

/-- What a response slot holding `r` says about versions and the released
flag. -/
theorem RecR.facts {r : Option LockCore.Record} {mine fence ver rel writer}
    (h : RecR c r mine fence ver rel writer) :
    ver = verN (r.map (·.version)) ∧ rel = relOf r ∧ (∀ x, r = some x → 1 ≤ x.version.val) := by
  cases r <;> simp_all [RecR, verN, relOf]

/-- The model's wait-timer rule (`observe`) and the core's agree. -/
theorem obs_time {v : View} {prev : Option LockCore.Observation} (hprev : ObsR prev v)
    {r : Option LockCore.Record} (hr : ∀ x, r = some x → 1 ≤ x.version.val) (now : Std.U64) :
    (if (v.obsValid = true → ¬ v.obsVer = verN (r.map (·.version))) then now.val else v.obsTime) =
      (observeP r prev now).at.val := by
  cases prev with
  | none => simp_all [ObsR, observeP]
  | some p =>
    simp only [ObsR] at hprev
    obtain ⟨hov, hver, -, htime, hpos⟩ := hprev
    have hr' : ∀ x, r.map (·.version) = some x → 1 ≤ x.val := by
      intro x hx; cases r <;> simp_all
    by_cases heq : p.version = r.map (·.version)
    · simp [hov, hver, heq, htime, observeP]
    · have : ¬ verN p.version = verN (r.map (·.version)) := by rwa [verN_inj hpos hr']
      simp [hov, hver, heq, this, observeP]

theorem R_waiting {v : View} {deadline : Std.U64} {r : Option LockCore.Record}
    {prev : Option LockCore.Observation} {pending : Option LockCore.Sent} {now : Std.U64}
    (hph : v.phase = .waiting) (hrq : v.rq = .empty) (hrd : v.rd = .empty)
    (hov : v.obsValid = true) (hver : v.obsVer = verN (r.map (·.version)))
    (hrel : v.obsRel = relOf r) (htime : v.obsTime = (observeP r prev now).at.val)
    (hpos : ∀ x, r = some x → 1 ≤ x.version.val)
    (hpend : PendR pending v) (hh : v.holds = false) :
    R (.Waiting deadline (observeP r prev now) pending) v := by
  refine ⟨hph, hrq, hrd, ⟨hov, ?_, ?_, htime, ?_⟩, hpend, hh⟩
  · simpa [observeP] using hver
  · cases r <;> simpa [observeP, relOf] using hrel
  · intro x hx; cases r <;> simp_all [observeP]

theorem PendR.congr {p : Option LockCore.Sent} {v w : View} (h : PendR p v)
    (h1 : w.pendValid = v.pendValid) (h2 : w.pendNonce = v.pendNonce) (h3 : w.pendSend = v.pendSend) :
    PendR p w := by
  cases p <;> simp_all [PendR]

theorem ObsR.congr {o : Option LockCore.Observation} {v w : View} (h : ObsR o v)
    (h1 : w.obsValid = v.obsValid) (h2 : w.obsVer = v.obsVer) (h3 : w.obsRel = v.obsRel)
    (h4 : w.obsTime = v.obsTime) : ObsR o w := by
  cases o <;> simp_all [ObsR]

/-! ## One lemma per core state -/

theorem step_idle_sim {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R .Idle (view s c)) :
    LockCore.step cfg c .Idle ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R, view] at hR'
  obtain ⟨hph, hrq, hrd, hov, hpv, hh⟩ := hR'
  cases ev with
  | Acquire d =>
    simp only [LockCore.step, LockCore.read]
    split
    · simp only [WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR, view, hph])
    · simp only [WP.spec_ok]
      obtain ⟨s', ha, hv, hnw, -⟩ := startAcquire_sim (th := th) hph hrq hrd
      refine Sim.single ha ?_ ?_ hnw <;> rw [hv] <;>
        simp_all [R, ObsR, PendR, CmdR, view, View.sendRead, Frame]
  | _ => simp only [LockCore.step, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

theorem step_reading_sim (hg : Good th cfg) {d : Std.U64} {prev : Option LockCore.Observation}
    {pending : Option LockCore.Sent} {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R (.Reading d prev pending) (view s c)) (hE : E c ev (view s c))
    (hnow : s.now = now.val) (hn : s.nonceCtr = nonce.val) (hn1 : 1 ≤ nonce.val) :
    LockCore.step cfg c (.Reading d prev pending) ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R] at hR'
  obtain ⟨hph, hrq, hrd, hobs, hpend, hh⟩ := hR'
  cases ev with
  | ReadDone r =>
    simp only [E] at hE
    obtain ⟨hans, hrec⟩ := hE
    obtain ⟨hver, hrel, hpos⟩ := RecR.facts hrec
    -- Not the attempt's pending write: observe, then the waiter's decision.
    have foreign : ¬ (s.rdMine c = true ∧ s.rdRel c = false ∧ s.pendValid c = true ∧
          s.rdWriter c = s.pendNonce c ∧ s.rdWriter c ≠ 0) →
        LockCore.decide cfg c d (observeP r prev now) pending now nonce ⦃ res => Sim th c s res ⦄ := by
      intro hno
      obtain ⟨s₁, ha, hv, hnw, hnc⟩ :=
        recvAcquireRead_sim (th := th) (c := c) (s := s) hg.waitFromReceive hph hans hno
      have hW : R (.Waiting d (observeP r prev now) pending) (view s₁ c) := by
        rw [hv]
        have ht := obs_time hobs hpos now
        apply R_waiting <;> simp_all [View.observe, View.clearRead, view]
        · exact PendR.congr hpend (by simp [View.observe, View.clearRead])
            (by simp [View.observe, View.clearRead]) (by simp [View.observe, View.clearRead])
      exact WP.spec_mono (decide_sim hg hW (by rw [hnw, hnow]) (by rw [hnc, hn]) hn1)
        (fun res h => Sim.cons ha hnw h)
    cases r with
    | none =>
      simp only [LockCore.step, observe_eq, bind_ok]
      apply foreign
      simp only [RecR] at hrec
      intro ⟨_, h2, _⟩
      simp only [view] at hrec; simp_all
    | some x =>
      simp only [LockCore.step, landed_eq, bind_ok]
      cases hl : landedP c x pending with
      | none =>
        simp only [observe_eq, bind_ok]
        apply foreign
        rintro ⟨hm, hrl, hpv, hwr, hw0⟩
        simp only [RecR] at hrec
        obtain ⟨hmine, -, -, hrel', hw, -⟩ := hrec
        cases pending with
        | none => simp [PendR, view] at hpend; simp_all
        | some p =>
          simp only [PendR] at hpend
          obtain ⟨-, hpn, -, -⟩ := hpend
          simp only [view] at hmine hrel' hw hpn
          have ho : x.owner = c := by simpa [hm] using hmine.symm
          have hxr : x.released = false := by rw [← hrel', hrl]
          have hwp : x.writer = p.nonce := u64_eq_of_val (by rw [← hw, hwr, hpn])
          simp [landedP, writtenByP, ho, hxr, hwp] at hl
      | some t =>
        simp only [LockCore.hold, WP.spec_ok]
        cases pending with
        | none => simp [landedP] at hl
        | some p =>
          simp only [landedP, writtenByP] at hl
          by_cases hw : x.owner = c ∧ x.released = false ∧ x.writer = p.nonce
          · obtain ⟨ho, hxr, hwp⟩ := hw
            have ht : p.at = t := by simpa [ho, hxr, hwp] using hl
            subst ht
            simp only [PendR] at hpend
            obtain ⟨hpv, hpn, hps, hp1⟩ := hpend
            simp only [RecR] at hrec
            obtain ⟨hmine, hfe, hve, hrel', hwr, -⟩ := hrec
            simp only [view] at hmine hfe hve hrel' hwr hpv hpn hps hrq
            obtain ⟨s', ha, hv, hnw, -⟩ :=
              recvAcquireRead_own_sim (th := th) (c := c) (s := s) hph hans
                (by simp [hmine, ho]) (by rw [hrel', hxr]) hpv (by rw [hwr, hwp, hpn])
                (by rw [hwr, hwp]; omega)
            refine Sim.single ha ?_ ?_ hnw <;> rw [hv]
            · apply R_holding <;>
                simp [View.becomeHolder, View.clearRead, View.clearObs, View.clearPend, view,
                  hfe, hve, hps, hrq]
            · simp [CmdR, View.becomeHolder, View.clearRead, View.clearObs, View.clearPend, view, hfe]
          · simp [hw] at hl
  | ReadFailed =>
    simp only [E] at hE
    simp only [LockCore.step, LockCore.read]
    split
    · simp only [WP.spec_ok]
      exact giveUp_idle (Or.inl hph) hh
    · simp only [WP.spec_ok]
      obtain ⟨s', ha, hv, hnw, -⟩ := retryRead_sim (th := th) (c := c) (s := s) (Or.inl hph) hE
      refine Sim.single ha ?_ ?_ hnw <;> rw [hv]
      · refine ⟨by simpa [View.sendRead, View.clearRead] using hph,
          by simpa [View.sendRead, View.clearRead] using hrq, by simp [View.sendRead],
          ObsR.congr hobs (by simp [View.sendRead, View.clearRead]) (by simp [View.sendRead, View.clearRead])
            (by simp [View.sendRead, View.clearRead]) (by simp [View.sendRead, View.clearRead]),
          PendR.congr hpend (by simp [View.sendRead, View.clearRead]) (by simp [View.sendRead, View.clearRead])
            (by simp [View.sendRead, View.clearRead]),
          by simpa [View.sendRead, View.clearRead] using hh⟩
      · simp [CmdR, View.sendRead, hnw]
  | _ => simp only [LockCore.step, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

theorem step_waiting_sim (hg : Good th cfg) {d : Std.U64} {obs : LockCore.Observation}
    {pending : Option LockCore.Sent} {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R (.Waiting d obs pending) (view s c))
    (hnow : s.now = now.val) (hn : s.nonceCtr = nonce.val) (hn1 : 1 ≤ nonce.val) :
    LockCore.step cfg c (.Waiting d obs pending) ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R] at hR'
  obtain ⟨hph, hrq, hrd, hobs, hpend, hh⟩ := hR'
  cases ev with
  | Wake =>
    simp only [LockCore.step]
    progress as ⟨b, hb⟩
    split
    · exact decide_sim hg hR hnow hn hn1
    · split
      · exact decide_sim hg hR hnow hn hn1
      · simp only [LockCore.read]
        split
        · contradiction
        · simp only [WP.spec_ok]
          obtain ⟨s', ha, hv, hnw, -⟩ := poll_sim (th := th) (c := c) (s := s) hph hrd hrq
          refine Sim.single ha ?_ ?_ hnw <;> rw [hv]
          · refine ⟨by simp [View.sendRead], by simpa [View.sendRead] using hrq,
              by simp [View.sendRead],
              ObsR.congr hobs (by simp [View.sendRead]) (by simp [View.sendRead])
                (by simp [View.sendRead]) (by simp [View.sendRead]),
              PendR.congr hpend (by simp [View.sendRead]) (by simp [View.sendRead])
                (by simp [View.sendRead]),
              by simpa [View.sendRead] using hh⟩
          · simp [CmdR, View.sendRead, hnw]
  | _ => simp only [LockCore.step, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

/-! ## The core's own-write check and the model's tracked-nonce check -/

/-- When the core recognises a record as its own write, so does the model,
and both date the lease from the same send time. -/
theorem own_case {v : View} {x : LockCore.Record} {cur : LockCore.Sent}
    {pending : Option LockCore.Sent} {t : Std.U64} {mine : Bool} {fence ver : Nat} {rel : Bool}
    {writer : Nat}
    (hrec : RecR c (some x) mine fence ver rel writer)
    (hnonce : v.rqNonce = cur.nonce.val) (hsend : v.rqSend = cur.at.val) (hcur1 : 1 ≤ cur.nonce.val)
    (hpend : PendR pending v) (hown : ownWriteP c x cur pending = some t) :
    mine = true ∧ rel = false ∧ v.Tracked writer ∧ v.sendTimeOf writer = t.val := by
  simp only [RecR] at hrec
  obtain ⟨hm, -, -, hrl, hw, -⟩ := hrec
  simp only [ownWriteP, writtenByP, decide_eq_true_eq] at hown
  by_cases hc : x.owner = c ∧ x.released = false ∧ x.writer = cur.nonce
  · rw [if_pos hc] at hown
    obtain ⟨ho, hr, hwc⟩ := hc
    have hwv : writer = v.rqNonce := by rw [hw, hwc, hnonce]
    refine ⟨by simp [hm, ho], by simp [hrl, hr], ⟨by omega, Or.inl hwv⟩, ?_⟩
    simp only [View.sendTimeOf, hwv, ne_eq, not_true_eq_false, if_false]
    simp_all
  · rw [if_neg hc] at hown
    cases pending with
    | none => simp at hown
    | some p =>
      simp only at hown
      by_cases hp : x.owner = c ∧ x.released = false ∧ x.writer = p.nonce
      · rw [if_pos hp] at hown
        obtain ⟨ho, hr, hwp⟩ := hp
        simp only [PendR] at hpend
        obtain ⟨hpv, hpn, hps, hp1⟩ := hpend
        have hne : x.writer.val ≠ cur.nonce.val := by
          intro h; exact hc ⟨ho, hr, u64_eq_of_val h⟩
        have hwn : writer ≠ v.rqNonce := by rw [hw, hnonce]; exact hne
        refine ⟨by simp [hm, ho], by simp [hrl, hr], ⟨by rw [hw, hwp]; omega,
          Or.inr ⟨hpv, by rw [hw, hwp, hpn]⟩⟩, ?_⟩
        simp only [View.sendTimeOf, if_pos hwn]
        simp_all
      · rw [if_neg hp] at hown; simp at hown

/-- When the core does not recognise a response as its own write, neither does
the model. -/
theorem lost_case {v : View} {r : Option LockCore.Record} {cur : LockCore.Sent}
    {pending : Option LockCore.Sent} {mine : Bool} {fence ver : Nat} {rel : Bool} {writer : Nat}
    (hrec : RecR c r mine fence ver rel writer)
    (hnonce : v.rqNonce = cur.nonce.val) (hpend : PendR pending v)
    (hown : ∀ x, r = some x → ownWriteP c x cur pending = none) :
    ¬ (mine = true ∧ rel = false ∧ v.Tracked writer) := by
  rintro ⟨hm, hr, hw0, ht⟩
  cases r with
  | none => simp [RecR] at hrec; simp_all
  | some x =>
    have hx := hown x rfl
    simp only [RecR] at hrec
    obtain ⟨hmine, -, -, hrl, hw, -⟩ := hrec
    have ho : x.owner = c := by simpa [hm] using hmine.symm
    have hxr : x.released = false := by rw [← hrl, hr]
    simp only [ownWriteP, writtenByP, decide_eq_true_eq] at hx
    rcases ht with h | ⟨hpv, h⟩
    · have : x.writer = cur.nonce := u64_eq_of_val (by rw [← hw, h, hnonce])
      rw [if_pos ⟨ho, hxr, this⟩] at hx; simp at hx
    · cases pending with
      | none => simp [PendR] at hpend; simp_all
      | some p =>
        simp only [PendR] at hpend
        obtain ⟨-, hpn, -, -⟩ := hpend
        have : x.writer = p.nonce := u64_eq_of_val (by rw [← hw, h, hpn])
        by_cases hc : x.owner = c ∧ x.released = false ∧ x.writer = cur.nonce
        · rw [if_pos hc] at hx; simp at hx
        · rw [if_neg hc] at hx; simp only at hx; rw [if_pos ⟨ho, hxr, this⟩] at hx; simp at hx

theorem step_writing_sim (hg : Good th cfg) {d fence : Std.U64} {cur : LockCore.Sent}
    {pending : Option LockCore.Sent} {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R (.Writing d fence cur pending) (view s c)) (hE : E c ev (view s c))
    (hnow : s.now = now.val) (hn : s.nonceCtr = nonce.val) (hn1 : 1 ≤ nonce.val) :
    LockCore.step cfg c (.Writing d fence cur pending) ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R] at hR'
  obtain ⟨hph, hrq, hrd, hexp, hfen, hsend, hnon, hcur1, hov, hpend, hh⟩ := hR'
  simp only [view] at hph hrq hrd hexp hfen hsend hnon hov hh
  cases ev with
  | CasOk =>
    simp only [E, view] at hE
    obtain ⟨hans, hok⟩ := hE
    simp only [LockCore.step, WP.spec_ok]
    obtain ⟨s', ha, hv, hnw, -⟩ :=
      recvAcquire_ok_sim (th := th) (c := c) (s := s) hg.stampAtSend hph hans hok
    refine Sim.single ha ?_ ?_ hnw <;> rw [hv]
    · apply R_holding <;>
        simp [View.becomeHolder, View.clearReq, View.clearResp, View.clearObs, View.clearPend, view,
          hfen, hexp, hsend, hrd]
    · simp [CmdR, View.becomeHolder, View.clearReq, View.clearResp, View.clearObs, View.clearPend,
        view, hfen]
  | CasConflict r =>
    simp only [E] at hE
    obtain ⟨hans, hok, hrec⟩ := hE
    obtain ⟨hver, hrel, hpos⟩ := RecR.facts hrec
    simp only [view] at hans hok
    cases r with
    | none =>
      simp only [LockCore.step, observe_eq, bind_ok]
      have hlost := lost_case (v := view s c) (cur := cur) (pending := pending) hrec
        (by simpa [view] using hnon) hpend (by simp)
      obtain ⟨s₁, ha, hv, hnw, hnc⟩ :=
        recvAcquire_lost_sim (th := th) (c := c) (s := s) hg.checkWriter hph hans hok hlost
      have hW : R (.Waiting d (observeP none none now) pending) (view s₁ c) := by
        rw [hv]
        have ht := obs_time (show ObsR none (view s c) from hov) hpos now
        apply R_waiting <;> simp_all [View.observe, View.clearReq, View.clearResp, view]
        · exact PendR.congr hpend (by simp [View.observe, View.clearReq, View.clearResp])
            (by simp [View.observe, View.clearReq, View.clearResp])
            (by simp [View.observe, View.clearReq, View.clearResp])
      exact WP.spec_mono (decide_sim hg hW (by rw [hnw, hnow]) (by rw [hnc, hn]) hn1)
        (fun res h => Sim.cons ha hnw h)
    | some x =>
      simp only [LockCore.step, own_write_eq, bind_ok]
      cases hown : ownWriteP c x cur pending with
      | some t =>
        simp only [LockCore.hold, WP.spec_ok]
        obtain ⟨hm, hrl, htr, hst⟩ := own_case (v := view s c) hrec (by simpa [view] using hnon)
          (by simpa [view] using hsend) hcur1 hpend hown
        obtain ⟨s', ha, hv, hnw, -⟩ :=
          recvAcquire_own_sim (th := th) (c := c) (s := s) hg.checkWriter hg.resolveByWriter
            hph hans hok hm hrl htr
        simp only [RecR] at hrec
        obtain ⟨-, hf, hvr, -, -, -⟩ := hrec
        simp only [view] at hf hvr hst
        refine Sim.single ha ?_ ?_ hnw <;> rw [hv]
        · apply R_holding <;>
            simp [View.becomeHolder, View.clearReq, View.clearResp, View.clearObs, View.clearPend,
              view, hf, hvr, hrd] <;> simpa [View.sendTimeOf, view] using hst
        · simp [CmdR, View.becomeHolder, View.clearReq, View.clearResp, View.clearObs,
            View.clearPend, view, hf]
      | none =>
        simp only [observe_eq, bind_ok]
        have hlost := lost_case (v := view s c) (r := some x) (cur := cur) (pending := pending) hrec
          (by simpa [view] using hnon) hpend (by intro y hy; cases hy; exact hown)
        obtain ⟨s₁, ha, hv, hnw, hnc⟩ :=
          recvAcquire_lost_sim (th := th) (c := c) (s := s) hg.checkWriter hph hans hok hlost
        have hW : R (.Waiting d (observeP (some x) none now) pending) (view s₁ c) := by
          rw [hv]
          have ht := obs_time (show ObsR none (view s c) from hov) hpos now
          apply R_waiting <;> simp_all [View.observe, View.clearReq, View.clearResp, view]
          · exact PendR.congr hpend (by simp [View.observe, View.clearReq, View.clearResp])
              (by simp [View.observe, View.clearReq, View.clearResp])
              (by simp [View.observe, View.clearReq, View.clearResp])
        exact WP.spec_mono (decide_sim hg hW (by rw [hnw, hnow]) (by rw [hnc, hn]) hn1)
          (fun res h => Sim.cons ha hnw h)
  | CasUnknown =>
    simp only [LockCore.step]
    split
    · simp only [WP.spec_ok]; exact giveUp_idle (Or.inr (Or.inr hph)) hh
    · simp only [WP.spec_ok]
      obtain ⟨s', ha, hv, hnw, -⟩ := acquireTimeout_sim (th := th) (c := c) (s := s) hph hrq hrd
      refine Sim.single ha ?_ ?_ hnw <;> rw [hv]
      · refine ⟨by simpa [View.sendRead, View.clearResp, view] using hph, by simp [View.sendRead],
          by simp [View.sendRead], by simpa [View.sendRead, View.clearResp, view] using hfen,
          by simpa [View.sendRead, View.clearResp, view] using hsend,
          by simpa [View.sendRead, View.clearResp, view] using hnon, hcur1,
          by simpa [View.sendRead, View.clearResp, view] using hov,
          PendR.congr hpend (by simp [View.sendRead, View.clearResp])
            (by simp [View.sendRead, View.clearResp]) (by simp [View.sendRead, View.clearResp]),
          by simpa [View.sendRead, View.clearResp, view] using hh⟩
      · simp [CmdR, View.sendRead, hnw]
  | _ => simp only [LockCore.step, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

theorem step_resolving_sim (hg : Good th cfg) {d fence : Std.U64} {cur : LockCore.Sent}
    {pending : Option LockCore.Sent} {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R (.Resolving d fence cur pending) (view s c)) (hE : E c ev (view s c))
    (hnow : s.now = now.val) (hn : s.nonceCtr = nonce.val) (hn1 : 1 ≤ nonce.val) :
    LockCore.step cfg c (.Resolving d fence cur pending) ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R] at hR'
  obtain ⟨hph, hrq, hrd, hfen, hsend, hnon, hcur1, hov, hpend, hh⟩ := hR'
  simp only [view] at hph hrq hfen hsend hnon hov hh
  have hpendCur : PendR (some cur) (view s c).trackPending := by
    simp [PendR, View.trackPending, view, hnon, hsend, hcur1]
  cases ev with
  | ReadDone r =>
    simp only [E] at hE
    obtain ⟨hans, hrec⟩ := hE
    obtain ⟨hver, hrel, hpos⟩ := RecR.facts hrec
    simp only [view] at hans
    cases r with
    | none =>
      simp only [LockCore.step, observe_eq, bind_ok]
      have hlost := lost_case (v := view s c) (cur := cur) (pending := pending) hrec
        (by simpa [view] using hnon) hpend (by simp)
      obtain ⟨s₁, ha, hv, hnw, hnc⟩ :=
        recvAcquireResolve_lost_sim (th := th) (c := c) (s := s) hg.waitFromReceive hph hrq hans hlost
      have hW : R (.Waiting d (observeP none none now) (some cur)) (view s₁ c) := by
        rw [hv]
        have ht := obs_time (show ObsR none (view s c).trackPending.clearObs by
          simp [ObsR, View.clearObs]) hpos now
        apply R_waiting <;>
          simp_all [View.observe, View.clearReq, View.clearResp, View.clearRead, View.clearObs,
            View.trackPending, view]
        · exact PendR.congr hpendCur (by simp [View.observe, View.clearReq, View.clearResp,
              View.clearRead, View.clearObs])
            (by simp [View.observe, View.clearReq, View.clearResp, View.clearRead, View.clearObs])
            (by simp [View.observe, View.clearReq, View.clearResp, View.clearRead, View.clearObs])
      exact WP.spec_mono (decide_sim hg hW (by rw [hnw, hnow]) (by rw [hnc, hn]) hn1)
        (fun res h => Sim.cons ha hnw h)
    | some x =>
      simp only [LockCore.step, own_write_eq, bind_ok]
      cases hown : ownWriteP c x cur pending with
      | some t =>
        simp only [LockCore.hold, WP.spec_ok]
        obtain ⟨hm, hrl, htr, hst⟩ := own_case (v := view s c) hrec (by simpa [view] using hnon)
          (by simpa [view] using hsend) hcur1 hpend hown
        obtain ⟨s', ha, hv, hnw, -⟩ :=
          recvAcquireResolve_own_sim (th := th) (c := c) (s := s) hg.resolveByWriter
            hph hrq hans hm hrl htr
        simp only [RecR] at hrec
        obtain ⟨-, hf, hvr, -, -, -⟩ := hrec
        simp only [view] at hf hvr hst
        refine Sim.single ha ?_ ?_ hnw <;> rw [hv]
        · apply R_holding <;>
            simp [View.becomeHolder, View.clearReq, View.clearResp, View.clearRead, View.clearObs,
              View.clearPend, view, hf, hvr] <;> simpa [View.sendTimeOf, view] using hst
        · simp [CmdR, View.becomeHolder, View.clearReq, View.clearResp, View.clearRead,
            View.clearObs, View.clearPend, view, hf]
      | none =>
        simp only [observe_eq, bind_ok]
        have hlost := lost_case (v := view s c) (r := some x) (cur := cur) (pending := pending) hrec
          (by simpa [view] using hnon) hpend (by intro y hy; cases hy; exact hown)
        obtain ⟨s₁, ha, hv, hnw, hnc⟩ :=
          recvAcquireResolve_lost_sim (th := th) (c := c) (s := s) hg.waitFromReceive hph hrq hans
            hlost
        have hW : R (.Waiting d (observeP (some x) none now) (some cur)) (view s₁ c) := by
          rw [hv]
          have ht := obs_time (show ObsR none (view s c).trackPending.clearObs by
            simp [ObsR, View.clearObs]) hpos now
          apply R_waiting <;>
            simp_all [View.observe, View.clearReq, View.clearResp, View.clearRead, View.clearObs,
              View.trackPending, view]
          · exact PendR.congr hpendCur (by simp [View.observe, View.clearReq, View.clearResp,
                View.clearRead, View.clearObs])
              (by simp [View.observe, View.clearReq, View.clearResp, View.clearRead, View.clearObs])
              (by simp [View.observe, View.clearReq, View.clearResp, View.clearRead, View.clearObs])
        exact WP.spec_mono (decide_sim hg hW (by rw [hnw, hnow]) (by rw [hnc, hn]) hn1)
          (fun res h => Sim.cons ha hnw h)
  | ReadFailed =>
    simp only [E] at hE
    simp only [LockCore.step]
    split
    · simp only [WP.spec_ok]; exact giveUp_idle (Or.inr (Or.inr hph)) hh
    · simp only [WP.spec_ok]
      obtain ⟨s', ha, hv, hnw, -⟩ :=
        retryRead_sim (th := th) (c := c) (s := s) (Or.inr ⟨Or.inl hph, hrq⟩) hE
      refine Sim.single ha ?_ ?_ hnw <;> rw [hv]
      · refine ⟨by simpa [View.sendRead, View.clearRead, view] using hph,
          by simpa [View.sendRead, View.clearRead, view] using hrq, by simp [View.sendRead],
          by simpa [View.sendRead, View.clearRead, view] using hfen,
          by simpa [View.sendRead, View.clearRead, view] using hsend,
          by simpa [View.sendRead, View.clearRead, view] using hnon, hcur1,
          by simpa [View.sendRead, View.clearRead, view] using hov,
          PendR.congr hpend (by simp [View.sendRead, View.clearRead])
            (by simp [View.sendRead, View.clearRead]) (by simp [View.sendRead, View.clearRead]),
          by simpa [View.sendRead, View.clearRead, view] using hh⟩
      · simp [CmdR, View.sendRead, hnw]
  | _ => simp only [LockCore.step, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

/-! ## The holder: heartbeat and release -/

theorem PendR.congr' {p : Option LockCore.Sent} {v w : View} (h : PendR p v)
    (h1 : w.pendValid = v.pendValid ∧ w.pendNonce = v.pendNonce ∧ w.pendSend = v.pendSend) :
    PendR p w := PendR.congr h h1.1 h1.2.1 h1.2.2

/-- Closes the `R`/`CmdR` goals of a holder step from the hypotheses. -/
macro "hsimp" : tactic => `(tactic|
  (simp_all [R, CmdR, PendR, view, View.clearReq, View.clearResp, View.clearRead, View.clearObs,
    View.clearPend, View.clearHold, View.sendRead, View.trackPending, verN] <;>
   (try (cases ‹Option LockCore.Sent› <;> simp_all [PendR]))))

/-- Releasing from `Holding` (spec 3.3): the model's `sendRelease`. -/
theorem release_held_sim (hg : Good th cfg) {f v l : Std.U64} {p : Option LockCore.Sent}
    {nonce : Std.U64} (hR : R (.Holding f v l p) (view s c)) (hn : s.nonceCtr = nonce.val) :
    LockCore.release_held c f v l p nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R] at hR'
  obtain ⟨hph, hh, hf, hv, hl, hrq, hrd, hov, hpend⟩ := hR'
  simp only [view] at hph hh hf hv hl hrq hrd hov
  have hmax : s.myVer c < th.maxVer := by have := hg.maxVer v; omega
  unfold LockCore.release_held
  simp only [LockCore.session_write]
  split
  · rename_i hlt
    have := LockCore.succ_le_max hlt
    progress as ⟨i, hi⟩
    obtain ⟨s', ha, hview, hnw, hnc⟩ :=
      sendRelease_sim (th := th) (c := c) (s := s) hph hrq hrd hmax
    refine Sim.single ha ?_ ?_ hnw <;> rw [hview]
    · exact ⟨by simp, by simp [View.clearHold, View.clearPend],
        by simpa [View.clearHold, View.clearPend, view] using hrd,
        by simp [View.clearHold, View.clearPend], by simpa [View.clearHold, View.clearPend, view] using hov,
        by simp [View.clearHold, View.clearPend]⟩
    · simp [CmdR, view, verN, View.clearHold, View.clearPend, hv, hf, hn, hnw]
  · simp only [WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

/-- A heartbeat resolved with the lock still held: stay in `Holding`, or send
a release asked for meanwhile. -/
theorem held_sim (hg : Good th cfg) {f v l : Std.U64} {p : Option LockCore.Sent} {r : Bool}
    {nonce : Std.U64} (hR : R (.Holding f v l p) (view s c)) (hn : s.nonceCtr = nonce.val) :
    LockCore.held c f v l p r nonce ⦃ res => Sim th c s res ⦄ := by
  unfold LockCore.held
  split
  · exact release_held_sim hg hR hn
  · simp only [WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

/-- `held_sim` after one model step that resolved the heartbeat. -/
theorem held_after (hg : Good th cfg) {s₁ : VS} {f v l : Std.U64} {p : Option LockCore.Sent}
    {r : Bool} {nonce : Std.U64} (ha : ClientAct th c s s₁) (hnw : s₁.now = s.now)
    (hnc : s₁.nonceCtr = s.nonceCtr) (hR : R (.Holding f v l p) (view s₁ c))
    (hn : s.nonceCtr = nonce.val) :
    LockCore.held c f v l p r nonce ⦃ res => Sim th c s res ⦄ := by
  apply WP.spec_mono (held_sim hg hR (hnc.trans hn))
  intro res h
  exact Sim.cons ha hnw h

/-- Abandoning the session without writing (`NotReleased` or `Expired`):
the model's `crash`. -/
theorem crash_idle {cmd : LockCore.Command} (hph : s.phase c = .holding)
    (hcmd : cmd = .NotReleased ∨ cmd = .Expired) : Sim th c s (.Idle, cmd) := by
  obtain ⟨s', ha, hview, hnw, -⟩ := crash_sim (th := th) (c := c) (s := s) (by rw [hph]; simp)
  refine Sim.single ha ?_ ?_ hnw <;> rw [hview]
  · simp [R, View.clearReq, View.clearResp, View.clearRead, View.clearObs, View.clearHold,
      View.clearPend]
  · rcases hcmd with rfl | rfl <;> simp [CmdR]

theorem abandon_sim {r : Bool} (hph : s.phase c = .holding) :
    LockCore.abandon r ⦃ res => Sim th c s res ⦄ := by
  unfold LockCore.abandon
  split <;> simp only [WP.spec_ok] <;> exact crash_idle hph (by simp)

theorem step_holding_sim (hg : Good th cfg) {f v l : Std.U64} {p : Option LockCore.Sent}
    {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R (.Holding f v l p) (view s c))
    (hnow : s.now = now.val) (hn : s.nonceCtr = nonce.val) (hn1 : 1 ≤ nonce.val) :
    LockCore.step cfg c (.Holding f v l p) ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R] at hR'
  obtain ⟨hph, hh, hf, hv, hl, hrq, hrd, hov, hpend⟩ := hR'
  simp only [view] at hph hh hf hv hl hrq hrd hov
  have hmax : s.myVer c < th.maxVer := by have := hg.maxVer v; omega
  cases ev with
  | Renew =>
    simp only [LockCore.step, LockCore.step_holder, LockCore.session_write]
    split
    · rename_i hlt
      have := LockCore.succ_le_max hlt
      progress as ⟨i, hi⟩
      obtain ⟨s', ha, hview, hnw, hnc⟩ :=
        sendHeartbeat_sim (th := th) (c := c) (s := s) hph hrq hrd hmax
      refine Sim.single ha ?_ ?_ hnw <;> rw [hview]
      · refine ⟨hph, hh, hf, hv, hl, by simp, hrd, by simp [view, hv], by simp [view, hnow],
          by simp [view, hn], hn1, ?_, hov, PendR.congr' hpend (by simp [view])⟩
        simp [core.num.U64.MAX, U64.rMax, U64.max_eq] at hlt ⊢; omega
      · simp [CmdR, view, verN, hv, hf, hn, hnw, hi]
    · simp only [WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])
  | Release =>
    simp only [LockCore.step, LockCore.step_holder]
    exact release_held_sim hg hR hn
  | _ =>
    simp only [LockCore.step, LockCore.step_holder, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

theorem step_renewing_sim (hg : Good th cfg) {f v l : Std.U64} {cur : LockCore.Sent}
    {p : Option LockCore.Sent} {r : Bool} {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R (.Renewing f v l cur p r) (view s c)) (hE : E c ev (view s c))
    (hn : s.nonceCtr = nonce.val) :
    LockCore.step cfg c (.Renewing f v l cur p r) ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R] at hR'
  obtain ⟨hph, hh, hf, hv, hl, hrq, hrd, hexp, hsend, hnon, hcur1, hlt, hov, hpend⟩ := hR'
  simp only [view] at hph hh hf hv hl hrq hrd hexp hsend hnon hov
  have hlost : ∀ (h : ¬ (s.rsMine c = true ∧ s.rsFence c = s.myFence c ∧ s.rsRel c = false))
      (_ : s.rq c = .answered) (_ : s.rsOk c = false),
      Sim th c s (.Idle, .Lost) := by
    intro h ha hok
    obtain ⟨s', hac, hview, hnw, -⟩ :=
      recvHeartbeat_lost_sim (th := th) (c := c) (s := s) hg.checkWriter hph ha hok h
    refine Sim.single hac ?_ ?_ hnw <;> rw [hview] <;> hsimp
  cases ev with
  | CasOk =>
    simp only [E, view] at hE
    obtain ⟨hans, hok⟩ := hE
    simp only [LockCore.step, LockCore.step_holder]
    progress as ⟨i, hi⟩
    obtain ⟨s', ha, hview, hnw, hnc⟩ :=
      recvHeartbeat_ok_sim (th := th) (c := c) (s := s) hg.stampAtSend hph hans hok
    have hR1 : R (.Holding f i cur.at p) (view s' c) := by
      rw [hview]
      exact ⟨by simpa [View.clearReq, View.clearResp, view] using hph,
        by simpa [View.clearReq, View.clearResp, view] using hh,
        by simpa [View.clearReq, View.clearResp, view] using hf,
        by simp [View.clearReq, View.clearResp, view, hexp, hi hlt],
        by simp [View.clearReq, View.clearResp, view, hsend], by simp [View.clearReq],
        by simpa [View.clearReq, View.clearResp, view] using hrd,
        by simpa [View.clearReq, View.clearResp, view] using hov,
        PendR.congr' hpend (by simp [View.clearReq, View.clearResp])⟩
    exact held_after hg ha hnw hnc hR1 hn
  | CasConflict rc =>
    simp only [E] at hE
    obtain ⟨hans, hok, hrec⟩ := hE
    simp only [view] at hans hok
    cases rc with
    | none =>
      simp only [LockCore.step, LockCore.step_holder, WP.spec_ok]
      simp only [RecR, view] at hrec
      exact hlost (by simp_all) hans hok
    | some x =>
      simp only [LockCore.step, LockCore.step_holder]
      split
      · rename_i hfx
        simp only [own_write_eq, bind_ok]
        cases hown : LockRefinement.ownWriteP c x cur p with
        | some t =>
          try simp only []
          obtain ⟨hm, hrl, htr, hst⟩ := own_case (v := view s c) hrec (by simpa [view] using hnon)
            (by simpa [view] using hsend) hcur1 hpend hown
          have hrecc := hrec
          simp only [RecR] at hrecc
          obtain ⟨-, hfe, hve, -, -, -⟩ := hrecc
          simp only [view] at hfe hve hst hm hrl
          have h5 : s.rsFence c = s.myFence c := by rw [hfe, hf, hfx]
          obtain ⟨s', ha, hview, hnw, hnc⟩ :=
            recvHeartbeat_own_sim (th := th) (c := c) (s := s) hg.checkWriter hg.resolveByWriter
              hph hans hok hm h5 hrl htr
          have hR1 : R (.Holding f x.version t none) (view s' c) := by
            rw [hview]
            apply R_holding <;> simp [View.clearReq, View.clearResp, View.clearPend, view, hph, hh, hf,
              hve, hrd, hov] <;> simpa [View.sendTimeOf, view] using hst
          exact held_after hg ha hnw hnc hR1 hn
        | none =>
          try simp only []
          have hrecc := hrec
          simp only [RecR, view] at hrecc
          obtain ⟨hmine, hfe, hve, hrl, -, -⟩ := hrecc
          by_cases ho : x.owner = c
          · by_cases hxr : x.released = true
            · simp only [ho, hxr, if_true, WP.spec_ok]
              apply hlost _ hans hok
              rintro ⟨-, -, h3⟩; rw [hrl, hxr] at h3; exact Bool.noConfusion h3
            · have hxr' : x.released = false := by simpa using hxr
              simp only [ho, hxr', if_true, Bool.false_eq_true, if_false]
              -- An untracked write of this session landed: keep holding.
              have hm : s.rsMine c = true := by simp [hmine, ho]
              have h5 : s.rsFence c = s.myFence c := by rw [hfe, hf, hfx]
              have h6 : s.rsRel c = false := by rw [hrl, hxr']
              have hnt := lost_case (v := view s c) (r := some x) (cur := cur) (pending := p) hrec
                (by simpa [view] using hnon) hpend (by intro y hy; cases hy; exact hown)
              have htr : ¬ (view s c).Tracked (s.rsWriter c) := by
                intro ht; exact hnt ⟨by simpa [view] using hm, by simpa [view] using h6, ht⟩
              obtain ⟨s', ha, hview, hnw, hnc⟩ :=
                recvHeartbeat_untracked_sim (th := th) (c := c) (s := s) hg.checkWriter hph hans hok
                  hm h5 h6 htr
              have hR1 : R (.Holding f x.version l p) (view s' c) := by
                rw [hview]
                exact ⟨by simpa [View.clearReq, View.clearResp, view] using hph,
                  by simpa [View.clearReq, View.clearResp, view] using hh,
                  by simpa [View.clearReq, View.clearResp, view] using hf,
                  by simp [View.clearReq, View.clearResp, view, hve],
                  by simpa [View.clearReq, View.clearResp, view] using hl,
                  by simp [View.clearReq], by simpa [View.clearReq, View.clearResp, view] using hrd,
                  by simpa [View.clearReq, View.clearResp, view] using hov,
                  PendR.congr' hpend (by simp [View.clearReq, View.clearResp])⟩
              exact held_after hg ha hnw hnc hR1 hn
          · simp only [ho, if_false, WP.spec_ok]
            apply hlost _ hans hok
            rintro ⟨h1, -, -⟩; simp [hmine, ho] at h1
      · simp only [WP.spec_ok]
        rename_i hfx
        apply hlost _ hans hok
        simp only [RecR] at hrec
        obtain ⟨-, hfe, -⟩ := hrec
        intro ⟨_, h2, _⟩
        apply hfx; apply u64_eq_of_val; simp only [view] at hfe; omega
  | CasUnknown =>
    simp only [LockCore.step, LockCore.step_holder]
    have hto : Sim th c s (.RenewResolving f v l cur p r, .Read) := by
      obtain ⟨s', ha, hview, hnw, -⟩ := heartbeatTimeout_sim (th := th) (c := c) (s := s) hph hrq hrd
      refine Sim.single ha ?_ ?_ hnw <;> rw [hview]
      · exact ⟨by simpa [View.sendRead, View.clearResp, view] using hph,
          by simpa [View.sendRead, View.clearResp, view] using hh,
          by simpa [View.sendRead, View.clearResp, view] using hf,
          by simpa [View.sendRead, View.clearResp, view] using hv,
          by simpa [View.sendRead, View.clearResp, view] using hl, by simp [View.sendRead],
          by simp [View.sendRead], by simpa [View.sendRead, View.clearResp, view] using hsend,
          by simpa [View.sendRead, View.clearResp, view] using hnon, hcur1,
          by simpa [View.sendRead, View.clearResp, view] using hov,
          PendR.congr' hpend (by simp [View.sendRead, View.clearResp])⟩
      · simp [CmdR, View.sendRead, hnw]
    progress with LockCore.is_valid_spec as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok]; exact hto
    · exact abandon_sim hph
  | Release =>
    simp only [LockCore.step, LockCore.step_holder, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])
  | _ =>
    simp only [LockCore.step, LockCore.step_holder, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])


theorem step_renew_resolving_sim (hg : Good th cfg) {f v l : Std.U64} {cur : LockCore.Sent}
    {p : Option LockCore.Sent} {r : Bool} {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R (.RenewResolving f v l cur p r) (view s c)) (hE : E c ev (view s c))
    (hn : s.nonceCtr = nonce.val) :
    LockCore.step cfg c (.RenewResolving f v l cur p r) ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R] at hR'
  obtain ⟨hph, hh, hf, hv, hl, hrq, hrd, hsend, hnon, hcur1, hov, hpend⟩ := hR'
  simp only [view] at hph hh hf hv hl hrq hsend hnon hov
  cases ev with
  | ReadDone rc =>
    simp only [E] at hE
    obtain ⟨hans, hrec⟩ := hE
    simp only [view] at hans
    have hlost : ∀ (_ : ¬ (s.rdMine c = true ∧ s.rdFence c = s.myFence c ∧ s.rdRel c = false)),
        Sim th c s (.Idle, .Lost) := by
      intro h
      obtain ⟨s', hac, hview, hnw, -⟩ :=
        recvHeartbeatResolve_lost_sim (th := th) (c := c) (s := s) hph hrq hans h
      refine Sim.single hac ?_ ?_ hnw <;> rw [hview] <;> hsimp
    cases rc with
    | none =>
      simp only [LockCore.step, LockCore.step_holder, WP.spec_ok]
      simp only [RecR, view] at hrec
      exact hlost (by simp_all)
    | some x =>
      have hrecc := hrec
      simp only [RecR, view] at hrecc
      obtain ⟨hmine, hfe, hve, hrl, hw, hv1⟩ := hrecc
      simp only [LockCore.step, LockCore.step_holder]
      by_cases hok : x.owner = c ∧ x.fence = f ∧ x.released = false
      · obtain ⟨ho, hfx, hxr⟩ := hok
        simp only [ho, hfx, hxr, if_true, Bool.false_eq_true, if_false]
        have hm : s.rdMine c = true := by simp [hmine, ho]
        have h5 : s.rdFence c = s.myFence c := by rw [hfe, hf, hfx]
        have h6 : s.rdRel c = false := by rw [hrl, hxr]
        split
        · rename_i hxv
          obtain ⟨s', ha, hview, hnw, hnc⟩ :=
            recvHeartbeatResolve_pending_sim (th := th) (c := c) (s := s) hph hrq hans hm h5 h6
              (by rw [hve, hv, hxv])
          have hR1 : R (.Holding f v l (some cur)) (view s' c) := by
            rw [hview]
            exact ⟨by simpa [View.trackPending, View.clearRead, View.clearReq, View.clearResp, view]
                using hph, by simpa [View.trackPending, View.clearRead, View.clearReq, View.clearResp,
                view] using hh, by simpa [View.trackPending, View.clearRead, View.clearReq,
                View.clearResp, view] using hf, by simpa [View.trackPending, View.clearRead,
                View.clearReq, View.clearResp, view] using hv, by simpa [View.trackPending,
                View.clearRead, View.clearReq, View.clearResp, view] using hl,
              by simp [View.clearReq, View.clearResp],
              by simp [View.clearReq, View.clearResp, View.clearRead],
              by simpa [View.trackPending, View.clearRead, View.clearReq, View.clearResp, view]
                using hov,
              by simp [PendR, View.trackPending, View.clearRead, View.clearReq, View.clearResp, view,
                hnon, hsend, hcur1]⟩
          exact held_after hg ha hnw hnc hR1 hn
        · rename_i hxv
          have hne : s.rdVer c ≠ s.myVer c := by
            rw [hve, hv]; intro h; exact hxv (u64_eq_of_val h)
          simp only [own_write_eq, bind_ok]
          cases hown : LockRefinement.ownWriteP c x cur p with
          | some t =>
            try simp only []
            obtain ⟨-, -, htr, hst⟩ := own_case (v := view s c) hrec (by simpa [view] using hnon)
              (by simpa [view] using hsend) hcur1 hpend hown
            simp only [view] at hst
            obtain ⟨s', ha, hview, hnw, hnc⟩ :=
              recvHeartbeatResolve_landed_sim (th := th) (c := c) (s := s) hg.resolveByWriter
                hph hrq hans hm h5 h6 hne htr
            have hR1 : R (.Holding f x.version t none) (view s' c) := by
              rw [hview]
              apply R_holding <;> simp [View.clearReq, View.clearResp, View.clearRead, View.clearPend,
                view, hph, hh, hf, hve, hov] <;> simpa [View.sendTimeOf, view] using hst
            exact held_after hg ha hnw hnc hR1 hn
          | none =>
            try simp only []
            have hnt := lost_case (v := view s c) (r := some x) (cur := cur) (pending := p) hrec
              (by simpa [view] using hnon) hpend (by intro y hy; cases hy; exact hown)
            have htr : ¬ (view s c).Tracked (s.rdWriter c) := by
              intro ht; exact hnt ⟨by simpa [view] using hm, by simpa [view] using h6, ht⟩
            obtain ⟨s', ha, hview, hnw, hnc⟩ :=
              recvHeartbeatResolve_untracked_sim (th := th) (c := c) (s := s) hph hrq hans hm h5 h6
                hne htr
            have hR1 : R (.Holding f x.version l p) (view s' c) := by
              rw [hview]
              exact ⟨by simpa [View.clearRead, View.clearReq, View.clearResp, view] using hph,
                by simpa [View.clearRead, View.clearReq, View.clearResp, view] using hh,
                by simpa [View.clearRead, View.clearReq, View.clearResp, view] using hf,
                by simp [View.clearRead, View.clearReq, View.clearResp, view, hve],
                by simpa [View.clearRead, View.clearReq, View.clearResp, view] using hl,
                by simp [View.clearReq, View.clearResp], by simp [View.clearReq, View.clearResp, View.clearRead],
                by simpa [View.clearRead, View.clearReq, View.clearResp, view] using hov,
                PendR.congr' hpend (by simp [View.clearRead, View.clearReq, View.clearResp])⟩
            exact held_after hg ha hnw hnc hR1 hn
      · have hbad : ¬ (s.rdMine c = true ∧ s.rdFence c = s.myFence c ∧ s.rdRel c = false) := by
          rintro ⟨h1, h2, h3⟩
          apply hok
          refine ⟨by simpa [hmine] using h1, ?_, by rw [← hrl, h3]⟩
          apply u64_eq_of_val; rw [← hfe, h2, hf]
        by_cases ho : x.owner = c
        · simp only [ho, if_true]
          by_cases hfx : x.fence = f
          · have hxr : x.released = true := by
              by_contra h; exact hok ⟨ho, hfx, by simpa using h⟩
            simp only [hfx, hxr, if_true, WP.spec_ok]; exact hlost hbad
          · simp only [hfx, if_false, WP.spec_ok]; exact hlost hbad
        · simp only [ho, if_false, WP.spec_ok]; exact hlost hbad
  | ReadFailed =>
    simp only [E] at hE
    simp only [LockCore.step, LockCore.step_holder]
    have hre : Sim th c s (.RenewResolving f v l cur p r, .Read) := by
      obtain ⟨s', ha, hview, hnw, -⟩ :=
        retryRead_sim (th := th) (c := c) (s := s) (Or.inr ⟨Or.inr hph, hrq⟩) hE
      refine Sim.single ha ?_ ?_ hnw <;> rw [hview]
      · exact ⟨by simpa [View.sendRead, View.clearRead, view] using hph,
          by simpa [View.sendRead, View.clearRead, view] using hh,
          by simpa [View.sendRead, View.clearRead, view] using hf,
          by simpa [View.sendRead, View.clearRead, view] using hv,
          by simpa [View.sendRead, View.clearRead, view] using hl,
          by simpa [View.sendRead, View.clearRead, view] using hrq, by simp [View.sendRead],
          by simpa [View.sendRead, View.clearRead, view] using hsend,
          by simpa [View.sendRead, View.clearRead, view] using hnon, hcur1,
          by simpa [View.sendRead, View.clearRead, view] using hov,
          PendR.congr' hpend (by simp [View.sendRead, View.clearRead])⟩
      · simp [CmdR, View.sendRead, hnw]
    progress with LockCore.is_valid_spec as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok]; exact hre
    · exact abandon_sim hph
  | Release =>
    simp only [LockCore.step, LockCore.step_holder, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])
  | _ =>
    simp only [LockCore.step, LockCore.step_holder, WP.spec_ok]; exact Sim.stutter hR (by simp [CmdR])

theorem step_releasing_sim {ev : LockCore.Event} {now nonce : Std.U64}
    (hR : R .Releasing (view s c)) :
    LockCore.step cfg c .Releasing ev now nonce ⦃ res => Sim th c s res ⦄ := by
  have hR' := hR; simp only [R, view] at hR'
  obtain ⟨hph, hrq, hrd, hh, hov, hpv⟩ := hR'
  have fin : Sim th c s (.Idle, .Released) := by
    obtain ⟨s', ha, hview, hnw, -⟩ := finishRelease_sim (th := th) (c := c) (s := s) hph hrq
    refine Sim.single ha ?_ ?_ hnw <;> rw [hview] <;>
      simp [R, CmdR, View.clearReq, View.clearResp, view, hrd, hh, hov, hpv]
  cases ev <;> simp only [LockCore.step, LockCore.step_holder, WP.spec_ok] <;>
    first | exact fin | exact Sim.stutter hR (by simp [CmdR])

/-! ## The refinement theorem -/

/-- **Refinement.** Every step of the Rust core (as extracted by Aeneas) from
a state related to client `c` of the Veil model, on an event the model's
response slots agree with, at the model's time and with the model's next
nonce, returns without panicking, and its result is reached from the model
state by zero or more of client `c`'s Veil actions, related again by `R`,
with the core's command carried out. -/
theorem step_sim (hg : Good th cfg) {rs : LockCore.State} {ev : LockCore.Event}
    {now nonce : Std.U64} (hR : R rs (view s c)) (hE : E c ev (view s c))
    (hnow : s.now = now.val) (hn : s.nonceCtr = nonce.val) (hn1 : 1 ≤ nonce.val) :
    LockCore.step cfg c rs ev now nonce ⦃ res => Sim th c s res ⦄ := by
  cases rs with
  | Idle => exact step_idle_sim hR
  | Reading d prev pending => exact step_reading_sim hg hR hE hnow hn hn1
  | Waiting d obs pending => exact step_waiting_sim hg hR hnow hn hn1
  | Writing d fence cur pending => exact step_writing_sim hg hR hE hnow hn hn1
  | Resolving d fence cur pending => exact step_resolving_sim hg hR hE hnow hn hn1
  | Holding f v l p => exact step_holding_sim hg hR hnow hn hn1
  | Renewing f v l cur p r => exact step_renewing_sim hg hR hE hn
  | RenewResolving f v l cur p r => exact step_renew_resolving_sim hg hR hE hn
  | Releasing => exact step_releasing_sim hR

/-- The core's lease check implies the model's `valid` for the same client,
which is what the model's `mutual_exclusion` property (spec P1) is about. -/
theorem is_valid_sim (hhold : th.holdMax = cfg.hold.val) {rs : LockCore.State} {now : Std.U64}
    (hR : R rs (view s c)) (hnow : s.now = now.val) :
    LockCore.is_valid cfg rs now ⦃ b => b = true → s.holds c = true ∧ s.now ≤ s.stamp c + th.holdMax ⦄ := by
  apply WP.spec_mono (LockCore.is_valid_spec cfg rs now)
  intro b hb hbt
  obtain ⟨l, hrs, h1, h2⟩ := hb hbt
  have key : s.holds c = true ∧ s.stamp c = l.val := by
    cases rs <;> simp only [LockCore.State.leaseStart?, Option.some.injEq, reduceCtorEq] at hrs <;>
      subst hrs <;> simp only [R, view] at hR <;> exact ⟨hR.2.1, hR.2.2.2.2.1⟩
  refine ⟨key.1, ?_⟩
  rw [hnow, key.2, hhold]
  exact Nat.sub_le_iff_le_add'.mp h2

end

end LockRefinement
