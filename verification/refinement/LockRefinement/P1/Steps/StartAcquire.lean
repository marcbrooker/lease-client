/-
The P1 and P5 clauses after `startAcquire`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem startAcquire_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : StartAcquire th d s s') : P1Inv th s' := by
  p1_invert StartAcquire startAcquire.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan "0000000000000000001100000000"

end LockRefinement
