import External.marmot.distributed_convergence_v0.Arguments
import TamarinDyLean.ProtocolProofs.PremiseArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem dropped_proposal_requires_applied_ineligible_branch.proof : dropped_proposal_requires_applied_ineligible_branch := by
  intro tr admissible θ _ run _ proposal _ stale _ reason _ time_i occurrence
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) distributed_convergence_v0.deep.sig.equations
  obtain ⟨entry, emitter, σ, firing, eqn⟩ := Theory.emitter_of_occurs admissible.1 occurrence
  change entry ∈ [(distributed_convergence_v0.deep.rules[57], distributed_convergence_v0.deep.rules[57].actions[0])] at emitter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at emitter
  rcases emitter with rfl
  · let rule_client_msg := σ ⟨"client", .msg⟩
    let rule_proposal_msg := σ ⟨"proposal", .msg⟩
    let rule_run_msg := σ ⟨"run", .msg⟩
    let rule_selected_msg := σ ⟨"selected", .msg⟩
    let rule_stale_msg := σ ⟨"stale", .msg⟩
    have keyEq := congrArg Fact.args eqn
    change [cls rule_run_msg, cls rule_proposal_msg, cls rule_stale_msg, cls (.pub "permanently_ineligible".toUTF8)] = [cls run, cls proposal, cls stale, cls reason] at keyEq
    simp only [List.cons.injEq, and_true] at keyEq
    obtain ⟨prior0, xs0, built0, ⟨action0, keys0⟩, before0⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"ProposalMessage", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"ProposalMessageState", true, [.arg 0, .arg 1, .arg 2]⟩
        [⟨"ProposalMessageState", true, [.arg 0, .arg 1, .arg 2]⟩] 3
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[57].premises[1] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[57].premises) (n := 1) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg, cls rule_proposal_msg, cls rule_stale_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs0 0), cls (xs0 1), cls (xs0 2)] = some [cls rule_run_msg, cls rule_proposal_msg, cls rule_stale_msg] at keys0
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys0
    change tr.actionOccursAt ⟨"ProposalMessage", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2)]⟩ prior0 at action0
    obtain ⟨prior1, xs1, built1, ⟨action1, keys1⟩, before1⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"StaleBeyondRewind", false, [.arg 0, .arg 1]⟩ ⟨"StaleState", true, [.arg 0, .arg 1]⟩
        [⟨"StaleState", true, [.arg 0, .arg 1]⟩] 2
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[57].premises[3] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[57].premises) (n := 3) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg, cls rule_stale_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs1 0), cls (xs1 1)] = some [cls rule_run_msg, cls rule_stale_msg] at keys1
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys1
    change tr.actionOccursAt ⟨"StaleBeyondRewind", false, [cls (xs1 0), cls (xs1 1)]⟩ prior1 at action1
    obtain ⟨prior2, xs2, built2, ⟨action2, keys2⟩, before2⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"AppliedCanonicalBranch", false, [.arg 0, .arg 2]⟩ ⟨"AppliedCanonicalBranchState", true, [.arg 0, .arg 2]⟩
        [⟨"AppliedCanonicalBranchState", true, [.arg 0, .arg 2]⟩] 3
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[57].premises[0] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[57].premises) (n := 0) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg, cls rule_selected_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs2 0), cls (xs2 2)] = some [cls rule_run_msg, cls rule_selected_msg] at keys2
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys2
    change tr.actionOccursAt ⟨"AppliedCanonicalBranch", false, [cls (xs2 0), cls (xs2 1), cls (xs2 2)]⟩ prior2 at action2
    obtain ⟨prior3, xs3, built3, ⟨action3, keys3⟩, before3⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"BranchDifferent", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"BranchDifferentState", true, [.arg 0, .arg 1, .arg 2]⟩
        [⟨"BranchDifferentState", true, [.arg 0, .arg 1, .arg 2]⟩] 3
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[57].premises[2] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[57].premises) (n := 2) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg, cls rule_stale_msg, cls rule_selected_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs3 0), cls (xs3 1), cls (xs3 2)] = some [cls rule_run_msg, cls rule_stale_msg, cls rule_selected_msg] at keys3
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys3
    change tr.actionOccursAt ⟨"BranchDifferent", false, [cls (xs3 0), cls (xs3 1), cls (xs3 2)]⟩ prior3 at action3
    refine ⟨(xs2 1), built2 1, rule_selected_msg, distributed_convergence_v0.deep.built_term (by intro h; contradiction) firing.sorted (.var ⟨"selected", .msg⟩) (by decide), prior2, prior0, prior3, prior1, ?_, ?_, ?_, ?_, ?_⟩
    · change tr.actionOccursAt ⟨"AppliedCanonicalBranch", false, [cls run, cls (xs2 1), cls rule_selected_msg]⟩ prior2
      grind
    · change tr.actionOccursAt ⟨"ProposalMessage", false, [cls run, cls proposal, cls stale]⟩ prior0
      grind
    · change tr.actionOccursAt ⟨"BranchDifferent", false, [cls run, cls stale, cls rule_selected_msg]⟩ prior3
      grind
    · change tr.actionOccursAt ⟨"StaleBeyondRewind", false, [cls run, cls stale]⟩ prior1
      grind
    · exact before2

#tamarin_check_axioms dropped_proposal_requires_applied_ineligible_branch.proof
end distributed_convergence_v0
