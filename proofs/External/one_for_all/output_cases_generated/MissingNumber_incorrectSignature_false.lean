import External.one_for_all.output_cases_generated.PairBag
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.MissingNumber_incorrectSignature_false
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.MissingNumber_incorrectSignature_false := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[18], sourceTheory.rules[18].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (σ ⟨"s", .fresh⟩)) (pair (σ ⟨"m", .fresh⟩) (pk (σ ⟨"sk", .fresh⟩))) falsity :=
    onlyAtOfFiring fire sourceTheory.rules[18].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[18].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (σ ⟨"s", .fresh⟩)),cls (pair (σ ⟨"m", .fresh⟩) (pk (σ ⟨"sk", .fresh⟩))),cls falsity] t at event
  have root_s : root (σ ⟨"s", .fresh⟩) = "" := by
    obtain ⟨z,hz⟩ := fire.sorted ⟨"s", .fresh⟩
    rw [hz]; rfl
  have conflict := falseConflict adm θ hθ (a := (agg (σ ⟨"s", .fresh⟩))) (b := (pair (σ ⟨"m", .fresh⟩) (pk (σ ⟨"sk", .fresh⟩))))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[18].actions[0].args[0] (by decide))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[18].actions[0].args[1] (by decide)) only event
  rcases conflict with ⟨si,nr,sr,m,key,mr,source,payload,bad⟩ | ⟨si,nr,m,key,source,payload,bad⟩
  · have conflict := root_congr (aggPart source)
    change "union" = root (σ ⟨"s", .fresh⟩) at conflict
    rw [root_s] at conflict
    exact (by decide : "union" ≠ "") conflict
  · have conflict := root_congr (aggPart source)
    change "pair" = root (σ ⟨"s", .fresh⟩) at conflict
    rw [root_s] at conflict
    exact (by decide : "pair" ≠ "") conflict

#tamarin_check_axioms proof
end testcases.MissingNumber_incorrectSignature_false
