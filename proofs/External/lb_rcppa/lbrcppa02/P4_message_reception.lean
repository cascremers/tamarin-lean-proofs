import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P4_message_reception
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P4_message_reception := by
  intro tr adm θ _ msg_ppid_r _ msg_rsu_id _ msg_msg_package _ time_i seen
  exact (Theory.no_action_of_rule adm.1 "ReceiveMessage" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[16],sourceTheory.rules[16].actions[0])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) noVerify seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P4_message_reception
