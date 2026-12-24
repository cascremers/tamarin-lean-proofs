import External.one_for_all.output_cases_generated.PairBag
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.TwiceTheSameNrMessageAndKey_false
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.TwiceTheSameNrMessageAndKey_false := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[64], sourceTheory.rules[64].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (union (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))) (union (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))) falsity :=
    onlyAtOfFiring fire sourceTheory.rules[64].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[64].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (union (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))),cls (union (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))),cls falsity] t at event
  have registered1 := registration fire sourceTheory.rules[64].premises[1] (List.getElem_mem ..) rfl (key := (σ ⟨"sk", .fresh⟩)) rfl
  have conflict := falseConflict adm θ hθ (a := (agg (union (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))))) (b := (union (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[64].actions[0].args[0] (by decide))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[64].actions[0].args[1] (by decide)) only event
  rcases conflict with ⟨si,nr,sr,m,key,mr,source,payload,bad⟩ | ⟨si,nr,m,key,source,payload,bad⟩
  · have rowsS : (cls si = cls (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) ∧ cls nr = cls (.pub "1".toUTF8)) ∨ (cls si = cls (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) ∧ cls nr = cls (.pub "1".toUTF8)) := by
      let tree : PairBag := (.join (.leaf (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)) (.leaf (sign (σ ⟨"m", .fresh⟩) (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8)))
      obtain ⟨p,hp,aEq,bEq⟩ := tree.select (aggPart source)
      simp only [tree, PairBag.rows, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl ⟨aEq, bEq⟩
      · exact Or.inr (⟨aEq, bEq⟩)
    have rowsM : (cls m = cls (σ ⟨"m", .fresh⟩) ∧ cls key = cls (σ ⟨"sk", .fresh⟩) ∧ cls nr = cls (.pub "1".toUTF8)) ∨ (cls m = cls (σ ⟨"m", .fresh⟩) ∧ cls key = cls (σ ⟨"sk", .fresh⟩) ∧ cls nr = cls (.pub "1".toUTF8)) := by
      let tree : PairBag := (.join (.leaf (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))) (.leaf (σ ⟨"m", .fresh⟩) (pair (pk (σ ⟨"sk", .fresh⟩)) (.pub "1".toUTF8))))
      obtain ⟨p,hp,aEq,bEq⟩ := tree.select payload
      simp only [tree, PairBag.rows, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl ⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩
      · exact Or.inr (⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩)
    rcases rowsS with ⟨hs,hn⟩ | ⟨hs,hn⟩
    · rcases rowsM with ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩
      · exact noFault hs hm hk registered1 bad
      · exact noFault hs hm hk registered1 bad
    · rcases rowsM with ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩
      · exact noFault hs hm hk registered1 bad
      · exact noFault hs hm hk registered1 bad
  · have conflict := root_congr (aggPart source)
    exact (by decide : "pair" ≠ "union") conflict

#tamarin_check_axioms proof
end testcases.TwiceTheSameNrMessageAndKey_false
