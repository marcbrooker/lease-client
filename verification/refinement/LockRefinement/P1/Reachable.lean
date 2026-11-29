/-
The P1 and P5 invariant holds in every reachable state of the model.

Induction over the transition system `Sys`: the invariant holds in the
initial state, and each action preserves it (`<action>_p1` in
LockRefinement/P1/Steps), given the base clauses, which `reachable_inv`
proves of the same state. Every action of `Sys` is a client action or an
environment action (`next_split`).
-/
import LockRefinement.P1.Steps.StoreApply
import LockRefinement.P1.Steps.SdkRetry
import LockRefinement.P1.Steps.ApplyZombie
import LockRefinement.P1.Steps.StoreRead
import LockRefinement.P1.Steps.Tick
import LockRefinement.P1.Steps.StartAcquire
import LockRefinement.P1.Steps.RecvAcquireRead
import LockRefinement.P1.Steps.RetryRead
import LockRefinement.P1.Steps.Poll
import LockRefinement.P1.Steps.SendAcquire
import LockRefinement.P1.Steps.RecvAcquire
import LockRefinement.P1.Steps.AcquireTimeout
import LockRefinement.P1.Steps.RecvAcquireResolve
import LockRefinement.P1.Steps.GiveUp
import LockRefinement.P1.Steps.SendHeartbeat
import LockRefinement.P1.Steps.RecvHeartbeat
import LockRefinement.P1.Steps.HeartbeatTimeout
import LockRefinement.P1.Steps.RecvHeartbeatResolve
import LockRefinement.P1.Steps.SendRelease
import LockRefinement.P1.Steps.FinishRelease
import LockRefinement.P1.Steps.Crash
import LockRefinement.P1.Steps.FencedBegin
import LockRefinement.P1.Steps.FencedCommit

open Veil LockProtocol

namespace LockRefinement

variable {th : VT}

/-- Every client action preserves the invariant. -/
theorem clientAct_p1 {d : Client} {s s' : VS} (hp : P1Inv th s) (hb : Base th s)
    (h : ClientAct th d s s') : P1Inv th s' := by
  unfold ClientAct at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact startAcquire_p1 hp hb h
  · exact recvAcquireRead_p1 hp hb h
  · exact retryRead_p1 hp hb h
  · exact poll_p1 hp hb h
  · exact sendAcquire_p1 hp hb h
  · exact recvAcquire_p1 hp hb h
  · exact acquireTimeout_p1 hp hb h
  · exact recvAcquireResolve_p1 hp hb h
  · exact giveUp_p1 hp hb h
  · exact sendHeartbeat_p1 hp hb h
  · exact recvHeartbeat_p1 hp hb h
  · exact heartbeatTimeout_p1 hp hb h
  · exact recvHeartbeatResolve_p1 hp hb h
  · exact sendRelease_p1 hp hb h
  · exact finishRelease_p1 hp hb h
  · exact crash_p1 hp hb h

/-- Every action of the model preserves the invariant. -/
theorem next_p1 {s s' : VS} (hp : P1Inv th s) (hb : Base th s) (h : Sys.next th s s') :
    P1Inv th s' := by
  rcases next_split (c := default) h with h | h
  · exact clientAct_p1 hp hb h
  · rcases h with ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ | h | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, -, h⟩
    · exact storeApply_p1 hp hb h
    · exact sdkRetry_p1 hp hb h
    · exact applyZombie_p1 hp hb h
    · exact storeRead_p1 hp hb h
    · exact tick_p1 (d := default) hp hb h
    · exact fencedBegin_p1 hp hb h
    · exact fencedCommit_p1 hp hb h
    · exact clientAct_p1 hp hb h

/-- **The P1 and P5 invariant holds in every reachable state.** -/
theorem reachable_p1 {s : VS} (h : Sys.reachable th s) : P1Inv th s := by
  induction h with
  | init s hA hi =>
    simp only [Sys, relationalTransitionSystem, Init] at hi
    unfold initializer.ext.tr at hi
    vsimp
    subst hi
    constructor <;> simp
  | step s s' hr hn ih =>
    exact next_p1 ih (base_of_inv (reachable_inv hr)) hn

end LockRefinement
