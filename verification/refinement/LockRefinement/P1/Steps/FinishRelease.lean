/-
The P1 and P5 clauses after `finishRelease`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem finishRelease_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : FinishRelease th d s s') : P1Inv th s' := by
  p1_invert FinishRelease finishRelease.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan "010100101000100100000000100000110001000110001011011000000000000000001110000000000000100000000000000001000000000000000000000000000"

end LockRefinement
