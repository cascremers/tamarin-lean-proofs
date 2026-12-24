import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P4_authentication_soundness
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P4_authentication_soundness := by
  intro tr adm θ _ msg_ppid _ msg_msg _ msg_ring_pairs _ msg_ts _ time_i seen
  exact (Theory.no_action_of_rule adm.1 "MessageAuthenticated" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[16],sourceTheory.rules[16].actions[6])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) noVerify seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P4_authentication_soundness
