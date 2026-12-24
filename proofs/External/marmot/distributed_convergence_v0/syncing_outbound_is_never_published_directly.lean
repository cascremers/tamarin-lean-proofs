import External.marmot.distributed_convergence_v0.FixtureQueries

namespace distributed_convergence_v0.syncing_outbound_is_never_published_directly
open Tamarin.Semantics FiniteRows Fixtures

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def antecedent : List (Fact TheoryTerm) :=
  [⟨"ConvergenceStatus", false, [(.var ⟨"run", .msg⟩), (.var ⟨"client", .msg⟩), (.pub "syncing")]⟩,
   ⟨"PublishedOutbound", false, [(.var ⟨"run", .msg⟩), (.var ⟨"client", .msg⟩), (.var ⟨"intent", .msg⟩)]⟩]

private theorem checked : allMatches antecedent (fun _ _ => false) = true := by decide +kernel

theorem proof : distributed_convergence_v0.syncing_outbound_is_never_published_directly := by
  intro tr valid θ _ msg_run _ msg_client _ msg_intent _ time_i time_j
  rintro ⟨h0, h1⟩
  let subst (x : Var) : Msg FV PV :=
    match x.name with
    | "run" => msg_run
    | "client" => msg_client
    | "intent" => msg_intent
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
end distributed_convergence_v0.syncing_outbound_is_never_published_directly
