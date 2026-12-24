import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P6_updated_ppid_uniqueness
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P6_updated_ppid_uniqueness := by
  intro tr adm θ _ msg_vid1 _ msg_vid2 _ msg_ppid_new _ msg_kk_new1 _ msg_kk_new2 _ time_i time_j ⟨seen,_⟩
  exact (Theory.no_action_of_rule adm.1 "UpdateComplete" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[30],sourceTheory.rules[30].actions[1])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) (noUpdateComplete adm) seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P6_updated_ppid_uniqueness
