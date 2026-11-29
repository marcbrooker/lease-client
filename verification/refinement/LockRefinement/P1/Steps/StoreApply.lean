/-
The P1 and P5 clauses after `storeApply`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem storeApply_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : StoreApply th d s s') : P1Inv th s' := by
  p1_invert StoreApply storeApply.ext.tr
  all_goals p1_split hp
  p1_auto hp for d * with
    conflict_newer [acq_expect_le, session_request, acquiring_request, holding_request, releasing_request],
    zb_le_rs [zb_acq_expect_le, session_zombie],
    lease_gone [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, session_owner, session_request_owner, session_request, acquire_request, holding_request, acq_rq_cur, acq_rq_rq, acq_rq_pend, rqsend_le_now],
    ok_gone [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, session_owner, session_request_owner, session_request, acquire_request, holding_request, acq_rq_cur, acq_rq_rq, acq_rq_pend, rqsend_le_now],
    conflict_own_gone_pend [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, session_owner, session_request_owner, session_request, acquire_request, holding_request, acq_rq_cur, acq_rq_rq, acq_rq_pend, rqsend_le_now],
    conflict_own_gone_rq [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, session_owner, session_request_owner, session_request, acquire_request, holding_request, acq_rq_cur, acq_rq_rq, acq_rq_pend, rqsend_le_now],
    read_own_gone_pend [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, session_owner, session_request_owner, session_request, acquire_request, holding_request, acq_rq_cur, acq_rq_rq, acq_rq_pend, rqsend_le_now, holder_pend_rd, holder_pend_newer_rd, holder_pend_store, holder_pend_newer_store, holder_view],
    read_own_gone_rq [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, session_owner, session_request_owner, session_request, acquire_request, holding_request, acq_rq_cur, acq_rq_rq, acq_rq_pend, rqsend_le_now, read_own_is_rq, holding_req_kept, acquiring_req_kept, store_is_rq, holder_view, read_own_gone_rq_acq]
    plan "1000010000111111001000000001101000001000000000003330000001000010000331212002000000001202000001022223200021111112221000010000441434001000000001303000001040003300003330000001000010000441414002000000001303000001034333300031111114430000000000041100100110021013200000"

end LockRefinement
