import External.one_for_all.output_cases_generated.Accepted
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.NoSignature
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.NoSignature := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[22], sourceTheory.rules[22].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have event := fire.action sourceTheory.rules[22].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (pair (σ ⟨"s", .fresh⟩) (.pub "1".toUTF8))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls truth] t at event
  have root_s : root (σ ⟨"s", .fresh⟩) = "" := by
    obtain ⟨z,hz⟩ := fire.sorted ⟨"s", .fresh⟩
    rw [hz]; rfl
  have registered2 := registration fire sourceTheory.rules[22].premises[2] (List.getElem_mem ..) rfl (key := (σ ⟨"sk", .fresh⟩)) rfl
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.Verification_Secure_OneSignature.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 5) (by decide)) θ hθ
  let signature := value (.var ⟨"s", .fresh⟩) (by decide)
  let message := value (.var ⟨"m", .fresh⟩) (by decide)
  let key := value (.var ⟨"sk", .fresh⟩) (by decide)
  let number := value (.pub "1") (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (pair (σ ⟨"s", .fresh⟩) (.pub "1".toUTF8))),cls (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))),cls truth] t :=
    verifyAs event rfl rfl
  rcases law signature.term signature.built message.term message.built key.term key.built number.term number.built t checked with absent | same
  · exact absent registered2
  have signedEq : cls (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) = cls (σ ⟨"s", .fresh⟩) := Msg.cls_eq_iff.mpr same
  have conflict := root_congr signedEq
  change "sign" = root (σ ⟨"s", .fresh⟩) at conflict
  rw [root_s] at conflict
  exact (by decide : "sign" ≠ "") conflict

#tamarin_check_axioms proof
end testcases.NoSignature
