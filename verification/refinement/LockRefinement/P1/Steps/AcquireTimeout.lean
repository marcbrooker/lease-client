/-
The P1 and P5 clauses after `acquireTimeout`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem acquireTimeout_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : AcquireTimeout th d s s') : P1Inv th s' := by
  p1_invert AcquireTimeout acquireTimeout.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan "101101100100000001000000001100000011000001010011121000000000000000414010000000000000000000000000000000000000000000000"

end LockRefinement
