/-
Axiom audit. `scripts/verify-aeneas.sh` fails if any theorem below depends on
`sorryAx`. The expected axioms are `propext`, `Classical.choice` and
`Quot.sound`.
-/
import LockCore.Proofs
import LockCore.Clocks
import LockCore.Takeover
import LockCore.Liveness

#print axioms LockCore.step_spec
#print axioms LockCore.step_release_spec
#print axioms LockCore.step_release_asked
#print axioms LockCore.fence_spec
#print axioms LockCore.give_up_at_spec
#print axioms LockCore.retry_delay_spec
#print axioms LockCore.retry_at_spec
#print axioms LockCore.first_heartbeat_spec
#print axioms LockCore.next_heartbeat_spec
#print axioms LockCore.step_sleep_polls
#print axioms LockCore.waiting_wake_polls
#print axioms LockCore.Takeover.takeover_step
#print axioms LockCore.Takeover.takeover_path
#print axioms LockCore.Takeover.takeover_entry
#print axioms LockCore.hold_window_spec
#print axioms LockCore.holdSafe_lt_lease
#print axioms LockCore.config_spec
#print axioms LockCore.heartbeat_fits_spec
#print axioms LockCore.Clocks.holder_acts_before_takeover
#print axioms LockCore.decide_spec
#print axioms LockCore.is_valid_spec
#print axioms LockCore.condition_holds_spec
#print axioms LockCore.observe_spec
#print axioms LockCore.own_write_spec
#print axioms LockCore.settle_spec
#print axioms LockCore.settle_sound
#print axioms LockCore.cas_outcome_spec
#print axioms LockCore.cas_outcome_sound
#print axioms LockCore.Takeover.takeover_unknown
#print axioms LockCore.Takeover.takeover_cas_unknown
#print axioms LockCore.Liveness.store_back_seen
