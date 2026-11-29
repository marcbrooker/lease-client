/-
The P1 and P5 clauses after `sendAcquire`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem sendAcquire_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : SendAcquire th d s s') : P1Inv th s' := by
  p1_invert SendAcquire sendAcquire.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan "000001011111110000000000000000010010000041004430000000000001111010"

end LockRefinement
