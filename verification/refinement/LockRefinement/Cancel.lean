/-
Cancellation: dropping the driver's future at any await point is a restart.

The Rust driver (`Driver::drive` in crates/lock-client/src/client.rs) is a
loop: step the core on an event, then await the store call or timer that the
command asks for, and step again on its outcome. `acquire` runs that loop in
the caller's future; a `Lease` runs it in its holder task. Either can stop at
any of its awaits and never resume: the caller drops `acquire` (a timeout, a
`select!` that took another branch), the `Lease` is dropped (its task is
aborted), or the future is simply never polled again.

`DRun` is the joint system of `Run` with those await points made explicit.
A driver is `ready` with the core state between awaits, or `awaiting` with
the core state and command while a store call or timer is outstanding.
Besides the moves of `Run`, it can:

* `resume`: the await returns and the driver is ready to step on its outcome;
* `cancel`: the future is dropped. Whatever the core was doing is gone, and
  a later `acquire` by the same client starts from a fresh core. The model
  takes `crash`, which parks a request in flight as one that may still land
  (or never land: the store call was dropped before it was sent);
* `cancelIdle`: the same with nothing in progress.

A driver that is never polled again is one that stays `awaiting` while the
environment (the clock, the store, other clients) keeps moving, which `env`
allows in every state. So starvation needs no move of its own.

`drun_run` shows every driver run is a `Run`, with the dropped future as a
restart. Every theorem about runs then holds with cancellation at any await
point: the relation `R`, reachability, P2 to P4, and (trusting cvc5, like
`run_mutex`) P1 and P5. `drun_cancel` shows a cancel is always possible.

What this rests on, and is argued rather than proved, since the driver
itself is not translated to Lean:

1. The driver keeps no protocol state outside the core state across an
   await. (`Claim`, the key-in-use set, is local to the client process, and
   `Shared` only mirrors the core state for `is_valid` and `guard`.)
2. Dropping the driver's future sends nothing. A request already handed to
   the store may still land; one that was not never will. The model's
   zombie slot allows both.
3. `acquire` discarding a lease that expired before the caller polled it
   (`Command::Acquired` past the hold window), to return `None` or to
   acquire again while `wait` remains, drops a `Holding` core: a cancel in
   this sense.
-/
import LockRefinement.Trusted

open Aeneas Aeneas.Std Result
open Veil LockProtocol

namespace LockRefinement

/-- Where the driver is: between awaits, or at one. -/
inductive DState
  /-- Between awaits, about to step the core. -/
  | ready (rs : LockCore.State)
  /-- At an await: the core has issued `cmd` and the store call or timer it
  asks for is outstanding. -/
  | awaiting (rs : LockCore.State) (cmd : LockCore.Command)

/-- The core state a driver holds. -/
def DState.core : DState → LockCore.State
  | .ready rs => rs
  | .awaiting rs _ => rs

/-- The driver as client `c`, with the Veil model as everything else. -/
inductive DRun (th : VT) (cfg : LockCore.Config) (c : Client) : DState → VS → Prop
  | init {s : VS} : Sys.init th s → DRun th cfg c (.ready .Idle) s
  | env {d : DState} {s s' : VS} : DRun th cfg c d s → EnvAct th c s s' → DRun th cfg c d s'
  | step {rs rs' : LockCore.State} {cmd : LockCore.Command} {s s' : VS} {ev : LockCore.Event}
      {now nonce : Std.U64} :
      DRun th cfg c (.ready rs) s → E c ev (view s c) → s.now = now.val → s.nonceCtr = nonce.val →
      LockCore.step cfg c rs ev now nonce = ok (rs', cmd) →
      Steps th c s s' → R rs' (view s' c) → CmdR cmd (view s' c) s'.now → s'.now = s.now →
      DRun th cfg c (.awaiting rs' cmd) s'
  | resume {rs : LockCore.State} {cmd : LockCore.Command} {s : VS} :
      DRun th cfg c (.awaiting rs cmd) s → DRun th cfg c (.ready rs) s
  | cancel {d : DState} {s s' : VS} :
      DRun th cfg c d s → Crash th c s s' → DRun th cfg c (.ready .Idle) s'
  | cancelIdle {d : DState} {s : VS} :
      DRun th cfg c d s → d.core = .Idle → DRun th cfg c (.ready .Idle) s

section
variable {th : VT} {cfg : LockCore.Config} {c : Client}

/-- **Cancellation is a restart.** Every driver run, with futures dropped at
any await, is a run of the core in which each drop is a restart. -/
theorem drun_run {d : DState} {s : VS} (h : DRun th cfg c d s) : Run th cfg c d.core s := by
  induction h with
  | init hi => exact .init hi
  | env _ ha ih => exact .env ih ha
  | step _ hE hnow hn hok hs hR hC hnw ih => exact .core ih hE hnow hn hok hs hR hC hnw
  | resume _ ih => exact ih
  | cancel _ hc ih => exact .restart ih hc
  | cancelIdle _ hi ih => exact hi ▸ ih

/-- At every await, and between them, the driver can be cancelled. -/
theorem drun_cancel {d : DState} {s : VS} (h : DRun th cfg c d s) :
    ∃ s', Steps th c s s' ∧ DRun th cfg c (.ready .Idle) s' := by
  by_cases hi : d.core = .Idle
  · exact ⟨s, .refl, .cancelIdle h hi⟩
  · have ⟨s', hs'⟩ : ∃ s', Crash th c s s' := by
      have hph := R_not_idle (run_R (drun_run h)) hi
      simp only [view] at hph
      unfold Crash crash.ext.tr; vsimp; (try simp [*])
      all_goals (try split_ifs) <;> exact ⟨_, rfl⟩
    exact ⟨s', .single (ClientAct.ofCrash th c hs'), .cancel h hs'⟩

/-- A cancelled driver starts again from a fresh core, related to the
model: a later `acquire` by the same client is a new session. -/
theorem drun_R {d : DState} {s : VS} (h : DRun th cfg c d s) : R d.core (view s c) :=
  run_R (drun_run h)

theorem drun_reachable {d : DState} {s : VS} (hA : Sys.assumptions th) (h : DRun th cfg c d s) :
    Sys.reachable th s :=
  run_reachable hA (drun_run h)

/-- **P1 with cancellation** (trusting cvc5, as `run_mutex`). If the driver's
core judges its lease valid, at any await or between them, after any number
of cancelled sessions, no other client holds a lease it judges valid. -/
theorem drun_mutex {d : DState} {s : VS} (hg : Good th cfg) (hrow : th.fencedLocksRow = true)
    (hhold : th.holdMax = cfg.hold.val) (hlt : cfg.hold.val < cfg.lease.val)
    (h : DRun th cfg c d s) {now : Std.U64} (hnow : s.now = now.val) :
    LockCore.is_valid cfg d.core now ⦃ b => b = true →
      ∀ D : Client, s.holds D = true ∧ s.now ≤ s.stamp D + th.holdMax → D = c ⦄ :=
  run_mutex hg hrow hhold hlt (drun_run h) hnow

/-- **P5 with cancellation** (trusting cvc5). -/
theorem drun_no_spurious_loss {d : DState} {s : VS} (hg : Good th cfg)
    (hrow : th.fencedLocksRow = true) (h : DRun th cfg c d s) : s.lostWrongly = false :=
  run_no_spurious_loss hg hrow (drun_run h)

end

end LockRefinement
