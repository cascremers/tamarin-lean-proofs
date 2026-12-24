import External.one_for_all.output_cases_generated.RegisteredKeys
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.NotHonestKeys_NonMatchingKey_verifyingHonest
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.NotHonestKeys_NonMatchingKey_verifyingHonest := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[26], sourceTheory.rules[26].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have event := fire.action sourceTheory.rules[26].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk2", .msg⟩)) (.pub "1".toUTF8))),cls truth] t at event
  have registered2 := registration fire sourceTheory.rules[26].premises[2] (List.getElem_mem ..) rfl (key := (σ ⟨"sk2", .msg⟩)) rfl
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.Verification_Secure_OneSignature.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 5) (by decide)) θ hθ
  let signature := value (.app "sign" [(.var ⟨"m", .fresh⟩), (.var ⟨"sk1", .fresh⟩)]) (by decide)
  let message := value (.var ⟨"m", .fresh⟩) (by decide)
  let key := value (.var ⟨"sk2", .msg⟩) (by decide)
  let number := value (.pub "1") (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk2", .msg⟩)) (.pub "1".toUTF8))),cls truth] t :=
    verifyAs event rfl rfl
  rcases law signature.term signature.built message.term message.built key.term key.built number.term number.built t checked with absent | same
  · exact absent registered2
  have signedEq : cls (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk2", .msg⟩)) = cls (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) := Msg.cls_eq_iff.mpr same
  have parts := signParts signedEq
  obtain ⟨prior, earlier, reg⟩ := registeredOwner fire sourceTheory.rules[26].premises[2] (List.getElem_mem ..) rfl (owner := cls (σ ⟨"A", .pub⟩)) (key := cls (σ ⟨"sk2", .msg⟩)) rfl
  rw [parts.2] at reg
  exact fire.excludesPriorFresh (by decide +kernel) (x := cls (σ ⟨"sk1", .fresh⟩)) (.tail _ (.head _))
    (f := ⟨"Register",false,[cls (σ ⟨"A", .pub⟩),cls (σ ⟨"sk1", .fresh⟩)]⟩) 1 (by change (sourceTheory.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Register" 1) = true; decide +kernel) rfl earlier reg

#tamarin_check_axioms proof
end testcases.NotHonestKeys_NonMatchingKey_verifyingHonest
