/-
The P1 and P5 clauses after `giveUp`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem giveUp_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : GiveUp th d s s') : P1Inv th s' := by
  p1_invert GiveUp giveUp.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan "0100010010100000000000000000100000000110001000000000000100001100000000000000000000041400000000000000000000000000000000000000001000000000000000000000000000000000000000000"

end LockRefinement
