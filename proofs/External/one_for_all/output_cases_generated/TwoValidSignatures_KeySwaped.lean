import External.one_for_all.output_cases_generated.RegisteredKeys
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.TwoValidSignatures_KeySwaped
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.TwoValidSignatures_KeySwaped := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[25], sourceTheory.rules[25].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have event := fire.action sourceTheory.rules[25].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "2".toUTF8)))),cls truth] t at event
  have registered3 := registration fire sourceTheory.rules[25].premises[3] (List.getElem_mem ..) rfl (key := (σ ⟨"sk2", .fresh⟩)) rfl
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.Verification_Secure.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 1) (by decide)) θ hθ
  let signature := value (.app "sign" [(.var ⟨"m1", .fresh⟩), (.var ⟨"sk1", .fresh⟩)]) (by decide)
  let restS := value (.app "pair" [(.app "sign" [(.var ⟨"m2", .fresh⟩), (.var ⟨"sk2", .fresh⟩)]), (.pub "2")]) (by decide)
  let message := value (.var ⟨"m1", .fresh⟩) (by decide)
  let key := value (.var ⟨"sk2", .fresh⟩) (by decide)
  let number := value (.pub "1") (by decide)
  let restM := value (.app "pair" [(.var ⟨"m2", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk1", .fresh⟩)]), (.pub "2")])]) (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "2".toUTF8)))),cls truth] t :=
    verifyAs event rfl rfl
  rcases law signature.term signature.built restS.term restS.built message.term message.built key.term key.built number.term number.built restM.term restM.built t checked with absent | same
  · exact absent registered3
  have signedEq : cls (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) = cls (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) := Msg.cls_eq_iff.mpr same
  have parts := signParts signedEq
  have apart := fire.action sourceTheory.rules[25].actions[1] (List.getElem_mem ..)
  have lawApart := adm.2 testcases.NotEqual.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 12) (by decide)) θ hθ
  let signingKey := value (.var ⟨"sk1", .fresh⟩) (by decide)
  exact lawApart signingKey.term signingKey.built key.term key.built t apart (Msg.cls_eq_iff.mp parts.2.symm)

#tamarin_check_axioms proof
end testcases.TwoValidSignatures_KeySwaped
