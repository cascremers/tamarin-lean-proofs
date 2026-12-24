import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P3_signer_binding
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P3_signer_binding := by
  intro tr adm θ _ msg_Z _ msg_sv1 _ msg_sv2 _ msg_mu1 _ msg_mu2 _ msg_R1 _ msg_R2 _ msg_y1 _ msg_y2 _ msg_b1 _ msg_b2 _ time_i time_j ⟨seen,_⟩
  exact (Theory.no_action_of_rule adm.1 "ZConstruction" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[14],sourceTheory.rules[14].actions[5])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) noGenerate seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P3_signer_binding
