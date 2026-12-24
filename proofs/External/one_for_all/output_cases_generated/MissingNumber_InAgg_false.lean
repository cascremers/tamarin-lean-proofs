import External.one_for_all.output_cases_generated.PairBag
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.MissingNumber_InAgg_false
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.MissingNumber_InAgg_false := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[60], sourceTheory.rules[60].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩))) (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))) falsity :=
    onlyAtOfFiring fire sourceTheory.rules[60].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[60].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls falsity] t at event
  have conflict := falseConflict adm θ hθ (a := (agg (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)))) (b := (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[60].actions[0].args[0] (by decide))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[60].actions[0].args[1] (by decide)) only event
  rcases conflict with ⟨si,nr,sr,m,key,mr,source,payload,bad⟩ | ⟨si,nr,m,key,source,payload,bad⟩
  · have conflict := root_congr (aggPart source)
    exact (by decide : "union" ≠ "sign") conflict
  · have conflict := root_congr (aggPart source)
    exact (by decide : "pair" ≠ "sign") conflict

#tamarin_check_axioms proof
end testcases.MissingNumber_InAgg_false
