import External.lb_rcppa.lbrcppa02.Reachability

namespace LB_RCPPA.P3_signature_generation_order
open Tamarin.Semantics Reachability

theorem proof : LB_RCPPA.P3_signature_generation_order := by
  intro tr adm θ _ msg_ppid _ msg_ring _ msg_msg _ msg_sig _ msg_ts _ time_i seen
  exact (Theory.no_action_of_rule adm.1 "MessagePackage" rfl
    (by intro ep he; change ep ∈ [(sourceTheory.rules[14],sourceTheory.rules[14].actions[8])] at he
        obtain rfl := List.mem_singleton.mp he; rfl) noGenerate seen).elim

#tamarin_check_axioms proof
end LB_RCPPA.P3_signature_generation_order
