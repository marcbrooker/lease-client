/-
The P1 and P5 clauses after `applyZombie`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem applyZombie_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : ApplyZombie th d s s') : P1Inv th s' := by
  p1_invert ApplyZombie applyZombie.ext.tr
  all_goals p1_split hp
  p1_auto hp for d * with
    ok_gone [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, zombie_owner, session_zombie_owner, session_zombie, acquire_zombie, zb_same_rq, zb_old_lt_store, zb_rel_lt_rq, acq_zb_rq, acq_zb_pend, acq_zb_cur],
    conflict_own_gone_pend [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, zombie_owner, session_zombie_owner, session_zombie, acquire_zombie, zb_same_rq, zb_old_lt_store, zb_rel_lt_rq, acq_zb_rq, acq_zb_pend, acq_zb_cur, conflict_view, conflict_response, zb_le_rs, zb_same_rq, store_is_rq, conflict_own_is_rq, holder_pend_zb, attempt_pend_zb, holder_pend_store, holder_pend_newer_store, zb_old_lt_rs, zb_old_lt_store, holder_pend_rs, conflict_newer],
    conflict_own_gone_rq [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, zombie_owner, session_zombie_owner, session_zombie, acquire_zombie, zb_same_rq, zb_old_lt_store, zb_rel_lt_rq, acq_zb_rq, acq_zb_pend, acq_zb_cur],
    read_own_gone_pend [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, zombie_owner, session_zombie_owner, session_zombie, acquire_zombie, zb_same_rq, zb_old_lt_store, zb_rel_lt_rq, acq_zb_rq, acq_zb_pend, acq_zb_cur, read_view, read_response, zb_le_rd, zb_same_rq, store_is_rq, read_own_is_rq, holder_pend_zb, attempt_pend_zb, holder_pend_store, holder_pend_newer_store, rq_rd_exclusive, resolve_nonce, zb_old_lt_rd, zb_old_lt_store, holder_pend_rd, zombie_read_own_gone_pend],
    read_own_gone_rq [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, zombie_owner, session_zombie_owner, session_zombie, acquire_zombie, zb_same_rq, zb_old_lt_store, zb_rel_lt_rq, acq_zb_rq, acq_zb_pend, acq_zb_cur, read_view, read_response, zb_le_rd, zb_same_rq, store_is_rq, read_own_is_rq, holder_pend_zb, attempt_pend_zb, holder_pend_store, holder_pend_newer_store, rq_rd_exclusive, resolve_nonce, zb_old_lt_rd, zb_old_lt_store, holder_pend_rd, zombie_read_own_gone_rq],
    read_own_latest [applied_view, applied_latest, store_is_rq, conflict_view, conflict_own_latest, read_view, read_own_latest, zombie_owner, session_zombie_owner, session_zombie, acquire_zombie, zb_same_rq, zb_old_lt_store, zb_rel_lt_rq, acq_zb_rq, acq_zb_pend, acq_zb_cur, read_view, read_response, zb_le_rd, zb_same_rq, store_is_rq, read_own_is_rq, holder_pend_zb, attempt_pend_zb, holder_pend_store, holder_pend_newer_store, rq_rd_exclusive, resolve_nonce, zb_old_lt_rd, zb_old_lt_store, holder_pend_rd, zombie_read_own_latest, read_rq_not_held],
    hb_conflict_displaced [zombie_owner, session_zombie_owner, session_zombie, acquire_zombie, zb_same_rq, zb_old_lt_store, zb_rel_lt_rq, acquire_zombie, fence_le_myver, holder_view, holds_iff_holding, zb_le_my, zb_le_rs, zb_le_rd, conflict_response, read_response],
    hb_resolve_displaced [zombie_owner, session_zombie_owner, session_zombie, acquire_zombie, zb_same_rq, zb_old_lt_store, zb_rel_lt_rq, acquire_zombie, fence_le_myver, holder_view, holds_iff_holding, zb_le_my, zb_le_rs, zb_le_rd, conflict_response, read_response]
    plan "100001000111111010010110001100000000000001000000000003330001000010004422210200201220022000000000000022222222211111122210000100044444301004014*003300000000000003444**00000033300010000100044444102004014*003400000000000003433**433111111444000000000000000000000000000"

end LockRefinement
