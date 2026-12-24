import External.marmot.distributed_convergence_v0.FixtureQueries

namespace distributed_convergence_v0.no_conflicting_better_for_same_run
open Tamarin.Semantics FiniteRows Fixtures

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def antecedent : List (Fact TheoryTerm) :=
  [⟨"DerivedBetter", false, [(.var ⟨"run", .msg⟩), (.var ⟨"left", .msg⟩), (.var ⟨"right", .msg⟩), (.var ⟨"reason_a", .msg⟩)]⟩,
   ⟨"DerivedBetter", false, [(.var ⟨"run", .msg⟩), (.var ⟨"right", .msg⟩), (.var ⟨"left", .msg⟩), (.var ⟨"reason_b", .msg⟩)]⟩]

private theorem checked : allMatches antecedent (fun _ _ => false) = true := by decide +kernel

theorem proof : distributed_convergence_v0.no_conflicting_better_for_same_run := by
  intro tr valid θ _ msg_run _ msg_left _ msg_right _ msg_reason_a _ msg_reason_b _ time_i time_j
  rintro ⟨h0, h1⟩
  let subst (x : Var) : Msg FV PV :=
    match x.name with
    | "run" => msg_run
    | "left" => msg_left
    | "right" => msg_right
    | "reason_a" => msg_reason_a
    | "reason_b" => msg_reason_b
    | _ => .pub "".toUTF8
  obtain ⟨c, hc, init, b, hb, agree⟩ := matchObserved valid.1 subst antecedent (by decide +kernel) (by
    intro p hp
    simp only [antecedent, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨time_i, h0⟩
    · exact ⟨time_j, h1⟩)
  have result := ofMatches checked hc hb
  exact Bool.noConfusion result

#tamarin_check_axioms proof
end distributed_convergence_v0.no_conflicting_better_for_same_run
