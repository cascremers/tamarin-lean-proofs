import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P6_key_exchange_authenticity
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P6_key_exchange_authenticity := by
  intro tr adm θ _ msg_ppid _ msg_rta _ msg_ki _ time_i seen
  exact (Theory.no_action_of_rule adm.1 "VehicleUpdateKeyGen" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[28],sourceTheory.rules[28].actions[0])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) (noUpdateKey adm) seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P6_key_exchange_authenticity
