import External.marmot.distributed_convergence_v0.FixtureQueries

namespace distributed_convergence_v0.effective_depth_selection_requires_score_order
open Tamarin.Semantics FiniteRows Fixtures

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def antecedent : List (Fact TheoryTerm) :=
  [⟨"Selected", false, [(.var ⟨"run", .msg⟩), (.var ⟨"client", .msg⟩), (.var ⟨"branch", .msg⟩), (.pub "effective_depth")]⟩]

private def witnesses : List (Fact TheoryTerm) :=
  [⟨"Score", false, [(.var ⟨"run", .msg⟩), (.var ⟨"branch", .msg⟩), (.var ⟨"raw_b", .msg⟩), (.var ⟨"effective_b", .msg⟩), (.var ⟨"quorum_b", .msg⟩), (.var ⟨"witness_b", .msg⟩), (.var ⟨"priority_b", .msg⟩), (.var ⟨"committer_b", .msg⟩), (.var ⟨"digest_b", .msg⟩)]⟩,
   ⟨"Score", false, [(.var ⟨"run", .msg⟩), (.var ⟨"loser", .msg⟩), (.var ⟨"raw_l", .msg⟩), (.var ⟨"effective_l", .msg⟩), (.var ⟨"quorum_l", .msg⟩), (.var ⟨"witness_l", .msg⟩), (.var ⟨"priority_l", .msg⟩), (.var ⟨"committer_l", .msg⟩), (.var ⟨"digest_l", .msg⟩)]⟩,
   ⟨"ScoreGreater", false, [(.var ⟨"run", .msg⟩), (.var ⟨"effective_b", .msg⟩), (.var ⟨"effective_l", .msg⟩)]⟩]
private def shared : List Var := [⟨"branch", .msg⟩]

private theorem checked : allMatches antecedent (hasWitness shared witnesses) = true := by decide +kernel

theorem proof : distributed_convergence_v0.effective_depth_selection_requires_score_order := by
  intro tr valid θ _ msg_run _ msg_client _ msg_branch _ time_i
  rintro h0
  let subst (x : Var) : Msg FV PV :=
    match x.name with
    | "run" => msg_run
    | "client" => msg_client
    | "branch" => msg_branch
    | _ => .pub "".toUTF8
  obtain ⟨c, hc, init, b, hb, agree⟩ := matchObserved valid.1 subst antecedent (by decide +kernel) (by
    intro p hp
    simp only [antecedent, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    exact ⟨time_i, h0⟩)
  have result := ofMatches checked hc hb
  obtain ⟨w, sharedEq, observed⟩ := witness_sound init agree result
  have eq_msg_branch := sharedEq ⟨"branch", .msg⟩ (by decide)
  obtain ⟨prior0, ev0⟩ := observed ⟨"Score", false, [(.var ⟨"run", .msg⟩), (.var ⟨"branch", .msg⟩), (.var ⟨"raw_b", .msg⟩), (.var ⟨"effective_b", .msg⟩), (.var ⟨"quorum_b", .msg⟩), (.var ⟨"witness_b", .msg⟩), (.var ⟨"priority_b", .msg⟩), (.var ⟨"committer_b", .msg⟩), (.var ⟨"digest_b", .msg⟩)]⟩ (by decide)
  change tr.actionOccursAt ⟨"Score", false, [(subst runVar).cls E, lit (label w ⟨"branch", .msg⟩), lit (label w ⟨"raw_b", .msg⟩), lit (label w ⟨"effective_b", .msg⟩), lit (label w ⟨"quorum_b", .msg⟩), lit (label w ⟨"witness_b", .msg⟩), lit (label w ⟨"priority_b", .msg⟩), lit (label w ⟨"committer_b", .msg⟩), lit (label w ⟨"digest_b", .msg⟩)]⟩ prior0 at ev0
  rw [← eq_msg_branch] at ev0
  obtain ⟨prior1, ev1⟩ := observed ⟨"Score", false, [(.var ⟨"run", .msg⟩), (.var ⟨"loser", .msg⟩), (.var ⟨"raw_l", .msg⟩), (.var ⟨"effective_l", .msg⟩), (.var ⟨"quorum_l", .msg⟩), (.var ⟨"witness_l", .msg⟩), (.var ⟨"priority_l", .msg⟩), (.var ⟨"committer_l", .msg⟩), (.var ⟨"digest_l", .msg⟩)]⟩ (by decide)
  change tr.actionOccursAt ⟨"Score", false, [(subst runVar).cls E, lit (label w ⟨"loser", .msg⟩), lit (label w ⟨"raw_l", .msg⟩), lit (label w ⟨"effective_l", .msg⟩), lit (label w ⟨"quorum_l", .msg⟩), lit (label w ⟨"witness_l", .msg⟩), lit (label w ⟨"priority_l", .msg⟩), lit (label w ⟨"committer_l", .msg⟩), lit (label w ⟨"digest_l", .msg⟩)]⟩ prior1 at ev1
  obtain ⟨prior2, ev2⟩ := observed ⟨"ScoreGreater", false, [(.var ⟨"run", .msg⟩), (.var ⟨"effective_b", .msg⟩), (.var ⟨"effective_l", .msg⟩)]⟩ (by decide)
  change tr.actionOccursAt ⟨"ScoreGreater", false, [(subst runVar).cls E, lit (label w ⟨"effective_b", .msg⟩), lit (label w ⟨"effective_l", .msg⟩)]⟩ prior2 at ev2
  exact ⟨.pub (label w ⟨"loser", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"raw_b", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"effective_b", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"quorum_b", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"witness_b", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"priority_b", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"committer_b", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"digest_b", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"raw_l", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"effective_l", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"quorum_l", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"witness_l", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"priority_l", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"committer_l", .msg⟩).toUTF8, Msg.Built.pub _, .pub (label w ⟨"digest_l", .msg⟩).toUTF8, Msg.Built.pub _, prior0, prior1, prior2, ⟨ev0, ⟨ev1, ev2⟩⟩⟩

#tamarin_check_axioms proof
end distributed_convergence_v0.effective_depth_selection_requires_score_order
