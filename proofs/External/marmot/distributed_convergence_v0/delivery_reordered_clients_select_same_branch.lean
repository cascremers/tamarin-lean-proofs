import External.marmot.distributed_convergence_v0.FixtureQueries

namespace distributed_convergence_v0.delivery_reordered_clients_select_same_branch
open Tamarin.Semantics FiniteRows Fixtures

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def antecedent : List (Fact TheoryTerm) :=
  [⟨"Scenario", false, [(.var ⟨"run", .msg⟩), (.pub "delivery_order_robustness")]⟩,
   ⟨"SameInputSet", false, [(.var ⟨"run", .msg⟩), (.pub "carol")]⟩,
   ⟨"SameInputSet", false, [(.var ⟨"run", .msg⟩), (.pub "frank")]⟩,
   ⟨"PolicyLoaded", false, [(.var ⟨"run", .msg⟩), (.var ⟨"group", .msg⟩), (.var ⟨"policy", .msg⟩)]⟩,
   ⟨"Selected", false, [(.var ⟨"run", .msg⟩), (.pub "carol"), (.var ⟨"branch_a", .msg⟩), (.var ⟨"reason_a", .msg⟩)]⟩,
   ⟨"Selected", false, [(.var ⟨"run", .msg⟩), (.pub "frank"), (.var ⟨"branch_b", .msg⟩), (.var ⟨"reason_b", .msg⟩)]⟩]

private theorem checked : allMatches antecedent (fun _ => sameLabel (.var ⟨"branch_a", .msg⟩) (.var ⟨"branch_b", .msg⟩)) = true := by decide +kernel

theorem proof : distributed_convergence_v0.delivery_reordered_clients_select_same_branch := by
  intro tr valid θ _ msg_run _ msg_branch_a _ msg_branch_b _ msg_reason_a _ msg_reason_b _ msg_group _ msg_policy _ time_s time_inputs_carol time_inputs_frank time_policy time_i time_j
  rintro ⟨h0, ⟨h1, ⟨h2, ⟨h3, ⟨h4, h5⟩⟩⟩⟩⟩
  let subst (x : Var) : Msg FV PV :=
    match x.name with
    | "run" => msg_run
    | "branch_a" => msg_branch_a
    | "branch_b" => msg_branch_b
    | "reason_a" => msg_reason_a
    | "reason_b" => msg_reason_b
    | "group" => msg_group
    | "policy" => msg_policy
    | _ => .pub "".toUTF8
  obtain ⟨c, hc, init, b, hb, agree⟩ := matchObserved valid.1 subst antecedent (by decide +kernel) (by
    intro p hp
    simp only [antecedent, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨time_s, h0⟩
    · exact ⟨time_inputs_carol, h1⟩
    · exact ⟨time_inputs_frank, h2⟩
    · exact ⟨time_policy, h3⟩
    · exact ⟨time_i, h4⟩
    · exact ⟨time_j, h5⟩)
  have result := ofMatches checked hc hb
  exact sameLabel_sound agree (.var ⟨"branch_a", .msg⟩) (.var ⟨"branch_b", .msg⟩) result

#tamarin_check_axioms proof
end distributed_convergence_v0.delivery_reordered_clients_select_same_branch
