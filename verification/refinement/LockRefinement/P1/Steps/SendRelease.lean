/-
The P1 and P5 clauses after `sendRelease`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem sendRelease_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : SendRelease th d s s') : P1Inv th s' := by
  p1_invert SendRelease sendRelease.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan "0000010011111100000000000004000004410010000000000004000000000000000000000010010010"

end LockRefinement
