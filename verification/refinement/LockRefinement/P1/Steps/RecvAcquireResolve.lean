/-
The P1 and P5 clauses after `recvAcquireResolve`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem recvAcquireResolve_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : RecvAcquireResolve th d s s') : P1Inv th s' := by
  p1_invert RecvAcquireResolve recvAcquireResolve.ext.tr
  all_goals p1_split hp
  p1_auto hp for d * with
    acq_rq_cur [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, acq_rq_rq, acq_rq_pend],
    acq_zb_cur [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, acq_zb_rq, acq_zb_pend],
    obs_cur [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, obs_rq, obs_pend],
    holder_owner [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest],
    holder_fence_pos [rs_fence_pos, rd_fence_pos, acquire_request, acquiring_req_kept],
    obs_view [conflict_response, read_response, conflict_view, read_view],
    zb_rel_not_mine [zb_old_lt_rs, zb_old_lt_rd, zb_old_lt_rq, zb_rel_lt_rq, zb_old_lt_store, acquiring_req_kept],
    attempt_pend_zb [zb_same_rq, acquiring_req_kept],
    zb_rel_older_than_pend [zb_le_rq_nonce, zb_same_rq, acquiring_req_kept],
    fence_le_myver [holding_req_kept, rs_fence_le_ver, rd_fence_le_ver],
    holder_pend_newer_store [holder_pend_rs, holder_pend_newer_rs, holder_pend_rd, holder_pend_newer_rd, conflict_view, conflict_own_latest, read_view, read_own_latest],
    lease_gone [ok_gone, conflict_own_gone_rq, conflict_own_gone_pend, read_own_gone_rq, read_own_gone_pend, hb_conflict_displaced, hb_resolve_displaced]
    plan "000000000000000000000000000000000040000010000000000000000100000010000000000000030010010000000000000000000000000000000000004000001000000000000000011000001000000000000003001001000101000000001000000000000000000000000100011100100001000010001000000000003010131101010000000010000000000000000000000001000111001000010000100011000000000030000300"

end LockRefinement
