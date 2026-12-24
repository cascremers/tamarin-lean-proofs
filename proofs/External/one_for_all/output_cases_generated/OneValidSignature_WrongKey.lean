import External.one_for_all.output_cases_generated.RegisteredKeys
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.OneValidSignature_WrongKey
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.OneValidSignature_WrongKey := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[20], sourceTheory.rules[20].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have event := fire.action sourceTheory.rules[20].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "1".toUTF8))),cls truth] t at event
  have registered2 := registration fire sourceTheory.rules[20].premises[2] (List.getElem_mem ..) rfl (key := (σ ⟨"sk2", .fresh⟩)) rfl
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.Verification_Secure_OneSignature.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 5) (by decide)) θ hθ
  let signature := value (.app "sign" [(.var ⟨"m", .fresh⟩), (.var ⟨"sk1", .fresh⟩)]) (by decide)
  let message := value (.var ⟨"m", .fresh⟩) (by decide)
  let key := value (.var ⟨"sk2", .fresh⟩) (by decide)
  let number := value (.pub "1") (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "1".toUTF8))),cls truth] t :=
    verifyAs event rfl rfl
  rcases law signature.term signature.built message.term message.built key.term key.built number.term number.built t checked with absent | same
  · exact absent registered2
  have signedEq : cls (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) = cls (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) := Msg.cls_eq_iff.mpr same
  have parts := signParts signedEq
  obtain ⟨prior1, _, reg1⟩ := registeredOwner fire sourceTheory.rules[20].premises[1] (List.getElem_mem ..) rfl (owner := cls (σ ⟨"A", .pub⟩)) (key := cls (σ ⟨"sk1", .fresh⟩)) rfl
  obtain ⟨prior2, _, reg2⟩ := registeredOwner fire sourceTheory.rules[20].premises[2] (List.getElem_mem ..) rfl (owner := cls (σ ⟨"A2", .pub⟩)) (key := cls (σ ⟨"sk2", .fresh⟩)) rfl
  rw [parts.2] at reg2
  have owners := ownersAgree adm.1 reg1 reg2
  have apart := fire.action sourceTheory.rules[20].actions[1] (List.getElem_mem ..)
  have lawApart := adm.2 testcases.NotEqual.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 12) (by decide)) θ hθ
  let owner0 := value (.var ⟨"A", .pub⟩) (by decide)
  let owner1 := value (.var ⟨"A2", .pub⟩) (by decide)
  exact lawApart owner0.term owner0.built owner1.term owner1.built t apart (Msg.cls_eq_iff.mp owners)

#tamarin_check_axioms proof
end testcases.OneValidSignature_WrongKey
