import External.one_for_all.output_cases_generated.Accepted
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.TooManyMessages_OneTwice_differentNr
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.TooManyMessages_OneTwice_differentNr := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[43], sourceTheory.rules[43].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) (union (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "3".toUTF8)))) truth :=
    onlyAtOfFiring fire sourceTheory.rules[43].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[43].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls (union (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "3".toUTF8)))),cls truth] t at event
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.OneSignaturePerMessageKeyPair.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 3) (by decide)) θ hθ
  let aggregate := value (.app "agg" [(.app "union" [(.app "pair" [(.app "sign" [(.var ⟨"m1", .fresh⟩), (.var ⟨"sk1", .fresh⟩)]), (.pub "1")]), (.app "pair" [(.app "sign" [(.var ⟨"m2", .fresh⟩), (.var ⟨"sk2", .fresh⟩)]), (.pub "2")])])]) (by decide)
  let message := value (.var ⟨"m2", .fresh⟩) (by decide)
  let signingKey := value (.var ⟨"sk2", .fresh⟩) (by decide)
  let number := value (.pub "3") (by decide)
  let rest := value (.app "union" [(.app "pair" [(.var ⟨"m1", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk1", .fresh⟩)]), (.pub "1")])]), (.app "pair" [(.var ⟨"m2", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk2", .fresh⟩)]), (.pub "2")])])]) (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls (union (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "3".toUTF8))) (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))))),cls truth] t :=
    verifyAs event rfl (by simp only [unionClass]; ac_rfl)
  obtain ⟨si,_,extra,_,matched⟩ := law aggregate.term aggregate.built message.term message.built signingKey.term signingKey.built number.term number.built rest.term rest.built t checked
  have source := (fields (only _ matched)).1
  have rowsS : (cls si = cls (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) ∧ cls number.term = cls (.pub "1".toUTF8)) ∨ (cls si = cls (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) ∧ cls number.term = cls (.pub "2".toUTF8)) := by
    let tree : PairBag := (.join (.leaf (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (.leaf (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))
    obtain ⟨p,hp,aEq,bEq⟩ := tree.select (aggPart source)
    simp only [tree, PairBag.rows, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl ⟨aEq, bEq⟩
    · exact Or.inr (⟨aEq, bEq⟩)
  rcases rowsS with ⟨_,hn⟩ | ⟨_,hn⟩
  · exact distinctMessages (.pub "3".toUTF8) (.pub "1".toUTF8) (by decide +kernel) hn
  · exact distinctMessages (.pub "3".toUTF8) (.pub "2".toUTF8) (by decide +kernel) hn

#tamarin_check_axioms proof
end testcases.TooManyMessages_OneTwice_differentNr
