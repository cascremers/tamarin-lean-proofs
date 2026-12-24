import External.one_for_all.output_cases_generated.Accepted
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.TooManySignatures_OneTwice_sameNr
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.TooManySignatures_OneTwice_sameNr := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[48], sourceTheory.rules[48].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (union (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) truth :=
    onlyAtOfFiring fire sourceTheory.rules[48].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[48].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (union (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls truth] t at event
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.NumbersSignatureUnique.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 8) (by decide)) θ hθ
  let sigA := value (.app "sign" [(.var ⟨"m2", .fresh⟩), (.var ⟨"sk2", .fresh⟩)]) (by decide)
  let sigB := value (.app "sign" [(.var ⟨"m2", .fresh⟩), (.var ⟨"sk2", .fresh⟩)]) (by decide)
  let number := value (.pub "2") (by decide)
  let rest := value (.app "pair" [(.app "sign" [(.var ⟨"m1", .fresh⟩), (.var ⟨"sk1", .fresh⟩)]), (.pub "1")]) (by decide)
  let messages := value (.app "union" [(.app "pair" [(.var ⟨"m1", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk1", .fresh⟩)]), (.pub "1")])]), (.app "pair" [(.var ⟨"m2", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk2", .fresh⟩)]), (.pub "2")])])]) (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (union (union (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)))),cls (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls truth] t :=
    verifyAs event (unaryCong "agg" (by simp only [unionClass]; ac_rfl)) rfl
  exact law ⟨sigA.term, sigA.built, sigB.term, sigB.built, number.term, number.built, rest.term, rest.built, messages.term, messages.built, t, checked⟩

#tamarin_check_axioms proof
end testcases.TooManySignatures_OneTwice_sameNr
