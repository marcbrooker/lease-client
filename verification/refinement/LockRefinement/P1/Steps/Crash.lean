/-
The P1 and P5 clauses after `crash`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem crash_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : Crash th d s s') : P1Inv th s' := by
  p1_invert Crash crash.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan "01000100101000000000000000000100000000001100010000000000001000000000000000000000000000004140000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000"

end LockRefinement
