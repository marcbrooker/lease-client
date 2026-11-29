/-
The P1 and P5 clauses after `storeRead`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem storeRead_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : StoreRead th d s s') : P1Inv th s' := by
  p1_invert StoreRead storeRead.ext.tr
  all_goals p1_split hp
  p1_auto hp for d * with
    zb_le_rd [zb_acq_expect_le, session_zombie]
    plan "0000411101121330"

end LockRefinement
