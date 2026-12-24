import External.marmot.distributed_convergence_v0.FixtureQueries

namespace distributed_convergence_v0.generated_bounded_case_selection_matches_expected_reason
open Tamarin.Semantics FiniteRows Fixtures

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def antecedent : List (Fact TheoryTerm) :=
  [⟨"GeneratedExpectedSelection", false, [(.var ⟨"run", .msg⟩), (.var ⟨"branch", .msg⟩), (.var ⟨"expected_reason", .msg⟩)]⟩,
   ⟨"Selected", false, [(.var ⟨"run", .msg⟩), (.var ⟨"client", .msg⟩), (.var ⟨"branch", .msg⟩), (.var ⟨"selected_reason", .msg⟩)]⟩]

private theorem checked : allMatches antecedent (fun _ => sameLabel (.var ⟨"selected_reason", .msg⟩) (.var ⟨"expected_reason", .msg⟩)) = true := by decide +kernel

theorem proof : distributed_convergence_v0.generated_bounded_case_selection_matches_expected_reason := by
  intro tr valid θ _ msg_run _ msg_client _ msg_branch _ msg_expected_reason _ msg_selected_reason _ time_i time_j
  rintro ⟨h0, h1⟩
  let subst (x : Var) : Msg FV PV :=
    match x.name with
    | "run" => msg_run
    | "client" => msg_client
    | "branch" => msg_branch
    | "expected_reason" => msg_expected_reason
    | "selected_reason" => msg_selected_reason
    | _ => .pub "".toUTF8
  obtain ⟨c, hc, init, b, hb, agree⟩ := matchObserved valid.1 subst antecedent (by decide +kernel) (by
    intro p hp
    simp only [antecedent, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨time_i, h0⟩
    · exact ⟨time_j, h1⟩)
  have result := ofMatches checked hc hb
  exact sameLabel_sound agree (.var ⟨"selected_reason", .msg⟩) (.var ⟨"expected_reason", .msg⟩) result

#tamarin_check_axioms proof
end distributed_convergence_v0.generated_bounded_case_selection_matches_expected_reason
