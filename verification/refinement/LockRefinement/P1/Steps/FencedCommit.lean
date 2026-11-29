/-
The P1 and P5 clauses after `fencedCommit`.
-/
import LockRefinement.P1.Tactics

open Veil LockProtocol

namespace LockRefinement

set_option maxHeartbeats 0 in
theorem fencedCommit_p1 {th : VT} {s s' : VS} {d : Client} (hp : P1Inv th s) (hb : Base th s)
    (hl : FencedCommit th d s s') : P1Inv th s' := by
  p1_invert FencedCommit fencedCommit.ext.tr
  all_goals p1_split hp
  p1_auto hp for d *
    plan ""

end LockRefinement
