import External.one_for_all.output_cases_generated.Accepted
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.OneValidSignature_WrongNumber
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.OneValidSignature_WrongNumber := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[37], sourceTheory.rules[37].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have event := fire.action sourceTheory.rules[37].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "2".toUTF8))),cls truth] t at event
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.OneMessageKeyPairPerSignature_OneSignature.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 7) (by decide)) θ hθ
  let signature := value (.app "sign" [(.var ⟨"m1", .fresh⟩), (.var ⟨"sk1", .fresh⟩)]) (by decide)
  let number := value (.pub "1") (by decide)
  let messages := value (.app "pair" [(.var ⟨"m1", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk1", .fresh⟩)]), (.pub "2")])]) (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "2".toUTF8))),cls truth] t :=
    verifyAs event rfl rfl
  obtain ⟨m,_,key,_,matched⟩ := law signature.term signature.built number.term number.built messages.term messages.built t checked
  have payload := (Msg.cls_eq_iff.mpr matched).symm
  have rowsM : cls m = cls (σ ⟨"m1", .fresh⟩) ∧ cls key = cls (σ ⟨"sk1", .fresh⟩) ∧ cls number.term = cls (.pub "2".toUTF8) := ⟨(pairParts payload).1, (pkPart (pairParts (pairParts payload).2).1), (pairParts (pairParts payload).2).2⟩
  rcases rowsM with ⟨_,_,hn⟩
  exact distinctMessages (.pub "1".toUTF8) (.pub "2".toUTF8) (by decide +kernel) hn

#tamarin_check_axioms proof
end testcases.OneValidSignature_WrongNumber
