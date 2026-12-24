import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P3_message_binding
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P3_message_binding := by
  intro tr adm θ _ msg_mu _ msg_mpk_sig _ msg_sum_pv11 _ msg_sum_pv12 _ msg_msg1 _ msg_msg2 _ msg_y1 _ msg_y2 _ time_i time_j ⟨seen,_⟩
  exact (Theory.no_action_of_rule adm.1 "MuConstruction" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[14],sourceTheory.rules[14].actions[4])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) noGenerate seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P3_message_binding
