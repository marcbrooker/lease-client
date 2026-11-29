/-
The P1 and P5 clauses after `sendHeartbeat`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem sendHeartbeat_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : SendHeartbeat th d s s') : P1Inv th s' := by
  p1_invert SendHeartbeat sendHeartbeat.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan "0000010111111100000000400044100100000040000000000000001011"

end LockRefinement
