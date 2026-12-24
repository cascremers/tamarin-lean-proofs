import External.one_for_all.output_cases_generated.RegisteredKeys
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.OneValidSignature_WrongMessage
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.OneValidSignature_WrongMessage := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[19], sourceTheory.rules[19].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have event := fire.action sourceTheory.rules[19].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls truth] t at event
  have registered2 := registration fire sourceTheory.rules[19].premises[2] (List.getElem_mem ..) rfl (key := (σ ⟨"sk", .fresh⟩)) rfl
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.Verification_Secure_OneSignature.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 5) (by decide)) θ hθ
  let signature := value (.app "sign" [(.var ⟨"m1", .fresh⟩), (.var ⟨"sk", .fresh⟩)]) (by decide)
  let message := value (.var ⟨"m2", .fresh⟩) (by decide)
  let key := value (.var ⟨"sk", .fresh⟩) (by decide)
  let number := value (.pub "1") (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls truth] t :=
    verifyAs event rfl rfl
  rcases law signature.term signature.built message.term message.built key.term key.built number.term number.built t checked with absent | same
  · exact absent registered2
  have signedEq : cls (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk", .fresh⟩)) = cls (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk", .fresh⟩)) := Msg.cls_eq_iff.mpr same
  have parts := signParts signedEq
  have different := fire.distinctFreshPremises (by decide +kernel)
    (x := cls (σ ⟨"m1", .fresh⟩)) (y := cls (σ ⟨"m2", .fresh⟩)) (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
  exact different parts.1.symm

#tamarin_check_axioms proof
end testcases.OneValidSignature_WrongMessage
