import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P6_update_timestamp_validation
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P6_update_timestamp_validation := by
  intro tr adm θ _ msg_vid _ msg_ppid_new _ msg_kk_new _ time_i seen
  exact (Theory.no_action_of_rule adm.1 "UpdateComplete" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[30],sourceTheory.rules[30].actions[1])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) (noUpdateComplete adm) seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P6_update_timestamp_validation
