/-
The P1 and P5 clauses after `sdkRetry`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem sdkRetry_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : SdkRetry th d s s') : P1Inv th s' := by
  p1_invert SdkRetry sdkRetry.ext.tr
  all_goals p1_split hp
  p1_auto hp for d * with
    zb_le_rs [zb_acq_expect_le, session_zombie],
    conflict_newer [applied_response]
    plan "000000000000000000004111001121033000"

end LockRefinement
