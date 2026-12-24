import External.marmot.distributed_convergence_v0.FixtureQueries

namespace distributed_convergence_v0.beyond_anchor_invalidated_commits_are_never_selected
open Tamarin.Semantics FiniteRows Fixtures

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def antecedent : List (Fact TheoryTerm) :=
  [⟨"InvalidatedBeyondAnchor", false, [(.var ⟨"run", .msg⟩), (.var ⟨"group", .msg⟩), (.var ⟨"branch", .msg⟩), (.var ⟨"anchor", .msg⟩)]⟩,
   ⟨"Selected", false, [(.var ⟨"run", .msg⟩), (.var ⟨"client", .msg⟩), (.var ⟨"branch", .msg⟩), (.var ⟨"reason", .msg⟩)]⟩]

private theorem checked : allMatches antecedent (fun _ _ => false) = true := by decide +kernel

theorem proof : distributed_convergence_v0.beyond_anchor_invalidated_commits_are_never_selected := by
  intro tr valid θ _ msg_run _ msg_group _ msg_branch _ msg_anchor _ msg_client _ msg_reason _ time_i time_j
  rintro ⟨h0, h1⟩
  let subst (x : Var) : Msg FV PV :=
    match x.name with
    | "run" => msg_run
    | "group" => msg_group
    | "branch" => msg_branch
    | "anchor" => msg_anchor
    | "client" => msg_client
    | "reason" => msg_reason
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
end distributed_convergence_v0.beyond_anchor_invalidated_commits_are_never_selected
