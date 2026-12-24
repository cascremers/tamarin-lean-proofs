import External.marmot.distributed_convergence_v0.Arguments
import TamarinDyLean.ProtocolProofs.PremiseArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem stale_rewind_is_derived_from_anchor_and_distance.proof : stale_rewind_is_derived_from_anchor_and_distance := by
  intro tr admissible θ _ run _ branch _ time_i occurrence
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) distributed_convergence_v0.deep.sig.equations
  obtain ⟨entry, emitter, σ, firing, eqn⟩ := Theory.emitter_of_occurs admissible.1 occurrence
  change entry ∈ [(distributed_convergence_v0.deep.rules[24], distributed_convergence_v0.deep.rules[24].actions[0])] at emitter
  simp only [List.mem_cons, List.not_mem_nil, or_false] at emitter
  rcases emitter with rfl
  · let rule_anchor_msg := σ ⟨"anchor", .msg⟩
    let rule_branch_msg := σ ⟨"branch", .msg⟩
    let rule_distance_msg := σ ⟨"distance", .msg⟩
    let rule_fork_epoch_msg := σ ⟨"fork_epoch", .msg⟩
    let rule_limit_msg := σ ⟨"limit", .msg⟩
    let rule_run_msg := σ ⟨"run", .msg⟩
    have keyEq := congrArg Fact.args eqn
    change [cls rule_run_msg, cls rule_branch_msg] = [cls run, cls branch] at keyEq
    simp only [List.cons.injEq, and_true] at keyEq
    obtain ⟨prior0, xs0, built0, ⟨action0, keys0⟩, before0⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"RetainedAnchor", false, [.arg 0]⟩ ⟨"RetainedAnchorState", true, [.arg 0]⟩
        [⟨"RetainedAnchorState", true, [.arg 0]⟩] 2
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[24].premises[0] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[24].premises) (n := 0) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs0 0)] = some [cls rule_run_msg] at keys0
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys0
    change tr.actionOccursAt ⟨"RetainedAnchor", false, [cls (xs0 0), cls (xs0 1)]⟩ prior0 at action0
    obtain ⟨prior1, xs1, built1, ⟨action1, keys1⟩, before1⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"BranchForkEpoch", false, [.arg 0, .arg 1]⟩ ⟨"BranchForkEpochState", true, [.arg 0, .arg 1]⟩
        [⟨"BranchForkEpochState", true, [.arg 0, .arg 1]⟩] 3
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[24].premises[1] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[24].premises) (n := 1) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg, cls rule_branch_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs1 0), cls (xs1 1)] = some [cls rule_run_msg, cls rule_branch_msg] at keys1
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys1
    change tr.actionOccursAt ⟨"BranchForkEpoch", false, [cls (xs1 0), cls (xs1 1), cls (xs1 2)]⟩ prior1 at action1
    obtain ⟨prior2, xs2, built2, ⟨action2, keys2⟩, before2⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"RewindDistance", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"RewindDistanceState", true, [.arg 0, .arg 1, .arg 2]⟩
        [⟨"RewindDistanceState", true, [.arg 0, .arg 1, .arg 2]⟩] 3
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[24].premises[2] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[24].premises) (n := 2) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg, cls rule_branch_msg, cls rule_distance_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs2 0), cls (xs2 1), cls (xs2 2)] = some [cls rule_run_msg, cls rule_branch_msg, cls rule_distance_msg] at keys2
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys2
    change tr.actionOccursAt ⟨"RewindDistance", false, [cls (xs2 0), cls (xs2 1), cls (xs2 2)]⟩ prior2 at action2
    obtain ⟨prior3, xs3, built3, ⟨action3, keys3⟩, before3⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"RewindLimit", false, [.arg 0, .arg 1]⟩ ⟨"RewindLimitState", true, [.arg 0, .arg 1]⟩
        [⟨"RewindLimitState", true, [.arg 0, .arg 1]⟩] 2
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[24].premises[3] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[24].premises) (n := 3) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg, cls rule_limit_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs3 0), cls (xs3 1)] = some [cls rule_run_msg, cls rule_limit_msg] at keys3
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys3
    change tr.actionOccursAt ⟨"RewindLimit", false, [cls (xs3 0), cls (xs3 1)]⟩ prior3 at action3
    obtain ⟨prior4, xs4, built4, ⟨action4, keys4⟩, before4⟩ :=
      premiseArguments distributed_convergence_v0.deep ⟨"RewindTooDeep", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"RewindTooDeepState", true, [.arg 0, .arg 1, .arg 2]⟩
        [⟨"RewindTooDeepState", true, [.arg 0, .arg 1, .arg 2]⟩] 3
        (by decide +kernel) (by decide +kernel) (by intro enabled; contradiction)
        admissible.1 firing distributed_convergence_v0.deep.rules[24].premises[4] (List.getElem_mem (l := distributed_convergence_v0.deep.rules[24].premises) (n := 4) (by decide))
        (List.getElem_mem (n := 0) (by decide)) (k := [cls rule_run_msg, cls rule_distance_msg, cls rule_limit_msg]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
    change some [cls (xs4 0), cls (xs4 1), cls (xs4 2)] = some [cls rule_run_msg, cls rule_distance_msg, cls rule_limit_msg] at keys4
    simp only [Option.some.injEq, List.cons.injEq, and_true] at keys4
    change tr.actionOccursAt ⟨"RewindTooDeep", false, [cls (xs4 0), cls (xs4 1), cls (xs4 2)]⟩ prior4 at action4
    refine ⟨(xs0 1), built0 1, (xs1 2), built1 2, rule_distance_msg, distributed_convergence_v0.deep.built_term (by intro h; contradiction) firing.sorted (.var ⟨"distance", .msg⟩) (by decide), rule_limit_msg, distributed_convergence_v0.deep.built_term (by intro h; contradiction) firing.sorted (.var ⟨"limit", .msg⟩) (by decide), prior0, prior1, prior2, prior3, prior4, ?_, ?_, ?_, ?_, ?_⟩
    · change tr.actionOccursAt ⟨"RetainedAnchor", false, [cls run, cls (xs0 1)]⟩ prior0
      grind
    · change tr.actionOccursAt ⟨"BranchForkEpoch", false, [cls run, cls branch, cls (xs1 2)]⟩ prior1
      grind
    · change tr.actionOccursAt ⟨"RewindDistance", false, [cls run, cls branch, cls rule_distance_msg]⟩ prior2
      grind
    · change tr.actionOccursAt ⟨"RewindLimit", false, [cls run, cls rule_limit_msg]⟩ prior3
      grind
    · change tr.actionOccursAt ⟨"RewindTooDeep", false, [cls run, cls rule_distance_msg, cls rule_limit_msg]⟩ prior4
      grind

#tamarin_check_axioms stale_rewind_is_derived_from_anchor_and_distance.proof
end distributed_convergence_v0
