import External.marmot.distributed_convergence_v0.FixtureQueries

namespace distributed_convergence_v0.dropped_proposals_are_never_accepted
open Tamarin.Semantics FiniteRows Fixtures

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def antecedent : List (Fact TheoryTerm) :=
  [⟨"DroppedProposal", false, [(.var ⟨"run", .msg⟩), (.var ⟨"proposal", .msg⟩), (.var ⟨"stale", .msg⟩), (.var ⟨"reason", .msg⟩)]⟩,
   ⟨"AcceptedProposal", false, [(.var ⟨"run", .msg⟩), (.var ⟨"client", .msg⟩), (.var ⟨"proposal", .msg⟩), (.var ⟨"branch", .msg⟩)]⟩]

private theorem checked : allMatches antecedent (fun _ _ => false) = true := by decide +kernel

theorem proof : distributed_convergence_v0.dropped_proposals_are_never_accepted := by
  intro tr valid θ _ msg_run _ msg_client _ msg_proposal _ msg_stale _ msg_reason _ msg_branch _ time_i time_j
  rintro ⟨h0, h1⟩
  let subst (x : Var) : Msg FV PV :=
    match x.name with
    | "run" => msg_run
    | "client" => msg_client
    | "proposal" => msg_proposal
    | "stale" => msg_stale
    | "reason" => msg_reason
    | "branch" => msg_branch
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
end distributed_convergence_v0.dropped_proposals_are_never_accepted
