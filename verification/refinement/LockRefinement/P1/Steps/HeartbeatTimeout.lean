/-
The P1 and P5 clauses after `heartbeatTimeout`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem heartbeatTimeout_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : HeartbeatTimeout th d s s') : P1Inv th s' := by
  p1_invert HeartbeatTimeout heartbeatTimeout.ext.tr
  all_goals p1_split hp
  p1_auto hp for d * with
    zb_le_my [holding_request, holding_req_kept],
    zb_rel_not_mine [holding_request, holding_req_kept],
    zb_rel_older_than_pend [holding_request, holding_req_kept]
    plan "101101100000000001000000001100000011000001010000200000000000000000414010000000000000000000000000000000000000000000000"

end LockRefinement
