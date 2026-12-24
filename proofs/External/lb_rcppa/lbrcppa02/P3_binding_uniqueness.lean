import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P3_binding_uniqueness
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P3_binding_uniqueness := by
  intro tr adm θ _ msg_B _ msg_dv1 _ msg_dv2 _ msg_ppid1 _ msg_ppid2 _ msg_ts1 _ msg_ts2 _ time_i time_j ⟨seen,_⟩
  exact (Theory.no_action_of_rule adm.1 "BConstruction" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[14],sourceTheory.rules[14].actions[7])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) noGenerate seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P3_binding_uniqueness
