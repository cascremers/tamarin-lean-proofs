import External.one_for_all.output_cases_generated.Accepted
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.TooManySignatures_OneTwice_differentNr
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.TooManySignatures_OneTwice_differentNr := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[44], sourceTheory.rules[44].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (union (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "3".toUTF8)))) (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) truth :=
    onlyAtOfFiring fire sourceTheory.rules[44].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[44].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (union (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "3".toUTF8)))),cls (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls truth] t at event
  let value (p : TheoryTerm) (declared : p.declared sourceTheory.sig = true) : V :=
    ⟨p.inst σ, sourceTheory.built_term (by intro h; contradiction) fire.sorted p declared⟩
  have law := adm.2 testcases.OneMessageKeyPairPerSignature.deep (List.getElem_mem (l := sourceTheory.restrictions) (n := 4) (by decide)) θ hθ
  let signature := value (.app "sign" [(.var ⟨"m2", .fresh⟩), (.var ⟨"sk2", .fresh⟩)]) (by decide)
  let rest := value (.app "union" [(.app "pair" [(.app "sign" [(.var ⟨"m1", .fresh⟩), (.var ⟨"sk1", .fresh⟩)]), (.pub "1")]), (.app "pair" [(.app "sign" [(.var ⟨"m2", .fresh⟩), (.var ⟨"sk2", .fresh⟩)]), (.pub "2")])]) (by decide)
  let number := value (.pub "3") (by decide)
  let messages := value (.app "union" [(.app "pair" [(.var ⟨"m1", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk1", .fresh⟩)]), (.pub "1")])]), (.app "pair" [(.var ⟨"m2", .fresh⟩), (.app "pair" [(.app "pk" [(.var ⟨"sk2", .fresh⟩)]), (.pub "2")])])]) (by decide)
  have checked : observed tr "VerifyAgg" [cls (agg (union (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "3".toUTF8)) (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))))),cls (union (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))),cls truth] t :=
    verifyAs event (unaryCong "agg" (by simp only [unionClass]; ac_rfl)) rfl
  obtain ⟨m,_,key,_,extra,_,matched⟩ := law signature.term signature.built rest.term rest.built number.term number.built messages.term messages.built t checked
  have payload := (Msg.cls_eq_iff.mpr matched).symm
  have rowsM : (cls m = cls (σ ⟨"m1", .fresh⟩) ∧ cls key = cls (σ ⟨"sk1", .fresh⟩) ∧ cls number.term = cls (.pub "1".toUTF8)) ∨ (cls m = cls (σ ⟨"m2", .fresh⟩) ∧ cls key = cls (σ ⟨"sk2", .fresh⟩) ∧ cls number.term = cls (.pub "2".toUTF8)) := by
    let tree : PairBag := (.join (.leaf (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (.leaf (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))))
    obtain ⟨p,hp,aEq,bEq⟩ := tree.select payload
    simp only [tree, PairBag.rows, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl ⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩
    · exact Or.inr (⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩)
  rcases rowsM with ⟨_,_,hn⟩ | ⟨_,_,hn⟩
  · exact distinctMessages (.pub "3".toUTF8) (.pub "1".toUTF8) (by decide +kernel) hn
  · exact distinctMessages (.pub "3".toUTF8) (.pub "2".toUTF8) (by decide +kernel) hn

#tamarin_check_axioms proof
end testcases.TooManySignatures_OneTwice_differentNr
