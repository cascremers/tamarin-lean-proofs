import External.marmot.distributed_convergence_v0.FixtureQueries

namespace distributed_convergence_v0.welcome_replayed_commit_does_not_select_branch
open Tamarin.Semantics FiniteRows Fixtures

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def antecedent : List (Fact TheoryTerm) :=
  [⟨"AlreadyAtEpochAfterWelcome", false, [(.var ⟨"run", .msg⟩), (.var ⟨"group", .msg⟩), (.var ⟨"client", .msg⟩), (.var ⟨"commit", .msg⟩), (.var ⟨"source_epoch", .msg⟩), (.var ⟨"post_epoch", .msg⟩)]⟩,
   ⟨"CommitOnBranch", false, [(.var ⟨"run", .msg⟩), (.var ⟨"group", .msg⟩), (.var ⟨"commit", .msg⟩), (.var ⟨"branch", .msg⟩)]⟩,
   ⟨"Selected", false, [(.var ⟨"run", .msg⟩), (.var ⟨"client", .msg⟩), (.var ⟨"branch", .msg⟩), (.var ⟨"reason", .msg⟩)]⟩]

private theorem checked : allMatches antecedent (fun _ _ => false) = true := by decide +kernel

theorem proof : distributed_convergence_v0.welcome_replayed_commit_does_not_select_branch := by
  intro tr valid θ _ msg_run _ msg_group _ msg_client _ msg_commit _ msg_source_epoch _ msg_post_epoch _ msg_branch _ msg_reason _ time_i time_j time_k
  rintro ⟨h0, ⟨h1, h2⟩⟩
  let subst (x : Var) : Msg FV PV :=
    match x.name with
    | "run" => msg_run
    | "group" => msg_group
    | "client" => msg_client
    | "commit" => msg_commit
    | "source_epoch" => msg_source_epoch
    | "post_epoch" => msg_post_epoch
    | "branch" => msg_branch
    | "reason" => msg_reason
    | _ => .pub "".toUTF8
  obtain ⟨c, hc, init, b, hb, agree⟩ := matchObserved valid.1 subst antecedent (by decide +kernel) (by
    intro p hp
    simp only [antecedent, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨time_i, h0⟩
    · exact ⟨time_j, h1⟩
    · exact ⟨time_k, h2⟩)
  have result := ofMatches checked hc hb
  exact Bool.noConfusion result

#tamarin_check_axioms proof
end distributed_convergence_v0.welcome_replayed_commit_does_not_select_branch
