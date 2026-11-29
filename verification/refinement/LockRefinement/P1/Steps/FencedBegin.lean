/-
The P1 and P5 clauses after `fencedBegin`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem fencedBegin_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : FencedBegin th d s s') : P1Inv th s' := by
  p1_invert FencedBegin fencedBegin.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan ""

end LockRefinement
