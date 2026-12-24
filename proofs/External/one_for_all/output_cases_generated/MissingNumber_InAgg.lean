import External.one_for_all.output_cases_generated.Accepted
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.MissingNumber_InAgg
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.MissingNumber_InAgg := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[45], sourceTheory.rules[45].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩))) (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))) truth :=
    onlyAtOfFiring fire sourceTheory.rules[45].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[45].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls truth] t at event
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.OneSignaturePerMessageKeyPair_OneSignature.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 6) (by decide)) θ hθ
  let aggregate := value (.app "agg" [(.app "sign" [(.var ⟨"m", .fresh⟩), (.var ⟨"sk", .fresh⟩)])]) (by decide)
  let message := value (.var ⟨"m", .fresh⟩) (by decide)
  let signingKey := value (.var ⟨"sk", .fresh⟩) (by decide)
  let number := value (.pub "1") (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls truth] t :=
    verifyAs event rfl rfl
  obtain ⟨si,_,matched⟩ := law aggregate.term aggregate.built message.term message.built signingKey.term signingKey.built number.term number.built t checked
  have source := (fields (only _ matched)).1
  have conflict := root_congr (aggPart source)
  exact (by decide : "pair" ≠ "sign") conflict

#tamarin_check_axioms proof
end testcases.MissingNumber_InAgg
