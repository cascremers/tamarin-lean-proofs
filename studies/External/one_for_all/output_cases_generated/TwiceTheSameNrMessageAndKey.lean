import External.one_for_all.output_cases_generated.Accepted
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.TwiceTheSameNrMessageAndKey
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.TwiceTheSameNrMessageAndKey := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[49], sourceTheory.rules[49].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have event := fire.action sourceTheory.rules[49].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (union (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))),cls (union (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))),cls truth] t at event
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.NumbersSignatureUnique_TwoSignatures.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 10) (by decide)) θ hθ
  let sigA := value (.app "sign" [(.var ⟨"m", .fresh⟩), (.var ⟨"sk", .fresh⟩)]) (by decide)
  let sigB := value (.app "sign" [(.var ⟨"m", .fresh⟩), (.var ⟨"sk", .fresh⟩)]) (by decide)
  let number := value (.pub "1") (by decide)
  let messages := value (.app "union" [(.app "pair" [(.var ⟨"m", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk", .fresh⟩)]), (.pub "1")])]), (.app "pair" [(.var ⟨"m", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk", .fresh⟩)]), (.pub "1")])])]) (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (union (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))),cls (union (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))),cls truth] t :=
    verifyAs event rfl rfl
  exact law ⟨sigA.term, sigA.built, sigB.term, sigB.built, number.term, number.built, messages.term, messages.built, t, checked⟩

#tamarin_check_axioms proof
end testcases.TwiceTheSameNrMessageAndKey
