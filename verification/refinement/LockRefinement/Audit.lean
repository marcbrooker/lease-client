/-
Axiom audit. scripts/check-refinement.sh fails if any theorem below depends
on `sorryAx`, or if any theorem other than the four P1 and P5 run theorems
depends on the trusted `p1_p5_invariant` (Trusted.lean). The expected axioms
are `propext`, `Classical.choice` and `Quot.sound`, and for those four also
`LockRefinement.p1_p5_invariant`.
-/
import LockRefinement.Simulation
import LockRefinement.Runs
import LockRefinement.Invariants
import LockRefinement.MultiRuns
import LockRefinement.Trusted
import LockRefinement.Cancel
import LockRefinement.Adapter

#print axioms LockRefinement.step_sim
#print axioms LockRefinement.decide_sim
#print axioms LockRefinement.own_case
#print axioms LockRefinement.lost_case
#print axioms LockRefinement.is_valid_sim
#print axioms LockRefinement.env_same
#print axioms LockRefinement.next_split
#print axioms LockRefinement.run_R
#print axioms LockRefinement.run_reachable
#print axioms LockRefinement.run_core
#print axioms LockRefinement.run_restart
#print axioms LockRefinement.run_is_valid
#print axioms LockRefinement.reachable_inv
#print axioms LockRefinement.reachable_fencing
#print axioms LockRefinement.run_fencing
#print axioms LockRefinement.reachable_owner_only
#print axioms LockRefinement.run_owner_only
#print axioms LockRefinement.multiRun_run
#print axioms LockRefinement.multiRun_reachable
#print axioms LockRefinement.multiRun_fencing
#print axioms LockRefinement.multiRun_owner_only
#print axioms LockRefinement.multiRun_is_valid
#print axioms LockRefinement.run_mutex
#print axioms LockRefinement.run_no_spurious_loss
#print axioms LockRefinement.multiRun_mutex
#print axioms LockRefinement.multiRun_no_spurious_loss
#print axioms LockRefinement.drun_run
#print axioms LockRefinement.drun_cancel
#print axioms LockRefinement.drun_R
#print axioms LockRefinement.drun_reachable
#print axioms LockRefinement.drun_mutex
#print axioms LockRefinement.drun_no_spurious_loss
#print axioms LockRefinement.cas_outcome_E
