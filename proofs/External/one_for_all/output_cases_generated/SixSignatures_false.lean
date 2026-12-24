import External.one_for_all.output_cases_generated.PairBag
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.SixSignatures_false
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.SixSignatures_false := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[16], sourceTheory.rules[16].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (union (union (union (union (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (pair (sign (σ ⟨"m3", .fresh⟩) (σ ⟨"sk3", .fresh⟩)) (.pub "3".toUTF8))) (pair (sign (σ ⟨"m4", .fresh⟩) (σ ⟨"sk4", .fresh⟩)) (.pub "4".toUTF8))) (pair (sign (σ ⟨"m5", .fresh⟩) (σ ⟨"sk5", .fresh⟩)) (.pub "5".toUTF8))) (pair (sign (σ ⟨"m6", .fresh⟩) (σ ⟨"sk6", .fresh⟩)) (.pub "6".toUTF8)))) (union (union (union (union (union (pair (σ ⟨"m3", .fresh⟩) (pair (pk (σ ⟨"sk3", .fresh⟩)) (.pub "3".toUTF8))) (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) (pair (σ ⟨"m4", .fresh⟩) (pair (pk (σ ⟨"sk4", .fresh⟩)) (.pub "4".toUTF8)))) (pair (σ ⟨"m5", .fresh⟩) (pair (pk (σ ⟨"sk5", .fresh⟩)) (.pub "5".toUTF8)))) (pair (σ ⟨"m6", .fresh⟩) (pair (pk (σ ⟨"sk6", .fresh⟩)) (.pub "6".toUTF8)))) falsity :=
    onlyAtOfFiring fire sourceTheory.rules[16].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[16].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (union (union (union (union (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (pair (sign (σ ⟨"m3", .fresh⟩) (σ ⟨"sk3", .fresh⟩)) (.pub "3".toUTF8))) (pair (sign (σ ⟨"m4", .fresh⟩) (σ ⟨"sk4", .fresh⟩)) (.pub "4".toUTF8))) (pair (sign (σ ⟨"m5", .fresh⟩) (σ ⟨"sk5", .fresh⟩)) (.pub "5".toUTF8))) (pair (sign (σ ⟨"m6", .fresh⟩) (σ ⟨"sk6", .fresh⟩)) (.pub "6".toUTF8)))),cls (union (union (union (union (union (pair (σ ⟨"m3", .fresh⟩) (pair (pk (σ ⟨"sk3", .fresh⟩)) (.pub "3".toUTF8))) (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) (pair (σ ⟨"m4", .fresh⟩) (pair (pk (σ ⟨"sk4", .fresh⟩)) (.pub "4".toUTF8)))) (pair (σ ⟨"m5", .fresh⟩) (pair (pk (σ ⟨"sk5", .fresh⟩)) (.pub "5".toUTF8)))) (pair (σ ⟨"m6", .fresh⟩) (pair (pk (σ ⟨"sk6", .fresh⟩)) (.pub "6".toUTF8)))),cls falsity] t at event
  have registered6 := registration fire sourceTheory.rules[16].premises[6] (List.getElem_mem ..) rfl (key := (σ ⟨"sk1", .fresh⟩)) rfl
  have registered7 := registration fire sourceTheory.rules[16].premises[7] (List.getElem_mem ..) rfl (key := (σ ⟨"sk2", .fresh⟩)) rfl
  have registered8 := registration fire sourceTheory.rules[16].premises[8] (List.getElem_mem ..) rfl (key := (σ ⟨"sk3", .fresh⟩)) rfl
  have registered9 := registration fire sourceTheory.rules[16].premises[9] (List.getElem_mem ..) rfl (key := (σ ⟨"sk4", .fresh⟩)) rfl
  have registered10 := registration fire sourceTheory.rules[16].premises[10] (List.getElem_mem ..) rfl (key := (σ ⟨"sk5", .fresh⟩)) rfl
  have registered11 := registration fire sourceTheory.rules[16].premises[11] (List.getElem_mem ..) rfl (key := (σ ⟨"sk6", .fresh⟩)) rfl
  have conflict := falseConflict adm θ hθ (a := (agg (union (union (union (union (union (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (pair (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (pair (sign (σ ⟨"m3", .fresh⟩) (σ ⟨"sk3", .fresh⟩)) (.pub "3".toUTF8))) (pair (sign (σ ⟨"m4", .fresh⟩) (σ ⟨"sk4", .fresh⟩)) (.pub "4".toUTF8))) (pair (sign (σ ⟨"m5", .fresh⟩) (σ ⟨"sk5", .fresh⟩)) (.pub "5".toUTF8))) (pair (sign (σ ⟨"m6", .fresh⟩) (σ ⟨"sk6", .fresh⟩)) (.pub "6".toUTF8))))) (b := (union (union (union (union (union (pair (σ ⟨"m3", .fresh⟩) (pair (pk (σ ⟨"sk3", .fresh⟩)) (.pub "3".toUTF8))) (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)))) (pair (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) (pair (σ ⟨"m4", .fresh⟩) (pair (pk (σ ⟨"sk4", .fresh⟩)) (.pub "4".toUTF8)))) (pair (σ ⟨"m5", .fresh⟩) (pair (pk (σ ⟨"sk5", .fresh⟩)) (.pub "5".toUTF8)))) (pair (σ ⟨"m6", .fresh⟩) (pair (pk (σ ⟨"sk6", .fresh⟩)) (.pub "6".toUTF8)))))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[16].actions[0].args[0] (by decide))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[16].actions[0].args[1] (by decide)) only event
  rcases conflict with ⟨si,nr,sr,m,key,mr,source,payload,bad⟩ | ⟨si,nr,m,key,source,payload,bad⟩
  · have rowsS : (cls si = cls (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) ∧ cls nr = cls (.pub "1".toUTF8)) ∨ (cls si = cls (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) ∧ cls nr = cls (.pub "2".toUTF8)) ∨ (cls si = cls (sign (σ ⟨"m3", .fresh⟩) (σ ⟨"sk3", .fresh⟩)) ∧ cls nr = cls (.pub "3".toUTF8)) ∨ (cls si = cls (sign (σ ⟨"m4", .fresh⟩) (σ ⟨"sk4", .fresh⟩)) ∧ cls nr = cls (.pub "4".toUTF8)) ∨ (cls si = cls (sign (σ ⟨"m5", .fresh⟩) (σ ⟨"sk5", .fresh⟩)) ∧ cls nr = cls (.pub "5".toUTF8)) ∨ (cls si = cls (sign (σ ⟨"m6", .fresh⟩) (σ ⟨"sk6", .fresh⟩)) ∧ cls nr = cls (.pub "6".toUTF8)) := by
      let tree : PairBag := (.join (.join (.join (.join (.join (.leaf (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)) (.leaf (sign (σ ⟨"m2", .fresh⟩) (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8))) (.leaf (sign (σ ⟨"m3", .fresh⟩) (σ ⟨"sk3", .fresh⟩)) (.pub "3".toUTF8))) (.leaf (sign (σ ⟨"m4", .fresh⟩) (σ ⟨"sk4", .fresh⟩)) (.pub "4".toUTF8))) (.leaf (sign (σ ⟨"m5", .fresh⟩) (σ ⟨"sk5", .fresh⟩)) (.pub "5".toUTF8))) (.leaf (sign (σ ⟨"m6", .fresh⟩) (σ ⟨"sk6", .fresh⟩)) (.pub "6".toUTF8)))
      obtain ⟨p,hp,aEq,bEq⟩ := tree.select (aggPart source)
      simp only [tree, PairBag.rows, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨aEq, bEq⟩
      · exact Or.inr (Or.inl ⟨aEq, bEq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨aEq, bEq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨aEq, bEq⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨aEq, bEq⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨aEq, bEq⟩)))))
    have rowsM : (cls m = cls (σ ⟨"m3", .fresh⟩) ∧ cls key = cls (σ ⟨"sk3", .fresh⟩) ∧ cls nr = cls (.pub "3".toUTF8)) ∨ (cls m = cls (σ ⟨"m1", .fresh⟩) ∧ cls key = cls (σ ⟨"sk1", .fresh⟩) ∧ cls nr = cls (.pub "1".toUTF8)) ∨ (cls m = cls (σ ⟨"m2", .fresh⟩) ∧ cls key = cls (σ ⟨"sk2", .fresh⟩) ∧ cls nr = cls (.pub "2".toUTF8)) ∨ (cls m = cls (σ ⟨"m4", .fresh⟩) ∧ cls key = cls (σ ⟨"sk4", .fresh⟩) ∧ cls nr = cls (.pub "4".toUTF8)) ∨ (cls m = cls (σ ⟨"m5", .fresh⟩) ∧ cls key = cls (σ ⟨"sk5", .fresh⟩) ∧ cls nr = cls (.pub "5".toUTF8)) ∨ (cls m = cls (σ ⟨"m6", .fresh⟩) ∧ cls key = cls (σ ⟨"sk6", .fresh⟩) ∧ cls nr = cls (.pub "6".toUTF8)) := by
      let tree : PairBag := (.join (.join (.join (.join (.join (.leaf (σ ⟨"m3", .fresh⟩) (pair (pk (σ ⟨"sk3", .fresh⟩)) (.pub "3".toUTF8))) (.leaf (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)))) (.leaf (σ ⟨"m2", .fresh⟩) (pair (pk (σ ⟨"sk2", .fresh⟩)) (.pub "2".toUTF8)))) (.leaf (σ ⟨"m4", .fresh⟩) (pair (pk (σ ⟨"sk4", .fresh⟩)) (.pub "4".toUTF8)))) (.leaf (σ ⟨"m5", .fresh⟩) (pair (pk (σ ⟨"sk5", .fresh⟩)) (.pub "5".toUTF8)))) (.leaf (σ ⟨"m6", .fresh⟩) (pair (pk (σ ⟨"sk6", .fresh⟩)) (.pub "6".toUTF8))))
      obtain ⟨p,hp,aEq,bEq⟩ := tree.select payload
      simp only [tree, PairBag.rows, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩
      · exact Or.inr (Or.inl ⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨aEq, (pkPart (pairParts bEq).1), (pairParts bEq).2⟩)))))
    rcases rowsS with ⟨hs,hn⟩ | ⟨hs,hn⟩ | ⟨hs,hn⟩ | ⟨hs,hn⟩ | ⟨hs,hn⟩ | ⟨hs,hn⟩
    · rcases rowsM with ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩
      · exact distinctMessages (.pub "1".toUTF8) (.pub "3".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact noFault hs hm hk registered6 bad
      · exact distinctMessages (.pub "1".toUTF8) (.pub "2".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "1".toUTF8) (.pub "4".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "1".toUTF8) (.pub "5".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "1".toUTF8) (.pub "6".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
    · rcases rowsM with ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩
      · exact distinctMessages (.pub "2".toUTF8) (.pub "3".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "2".toUTF8) (.pub "1".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact noFault hs hm hk registered7 bad
      · exact distinctMessages (.pub "2".toUTF8) (.pub "4".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "2".toUTF8) (.pub "5".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "2".toUTF8) (.pub "6".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
    · rcases rowsM with ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩
      · exact noFault hs hm hk registered8 bad
      · exact distinctMessages (.pub "3".toUTF8) (.pub "1".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "3".toUTF8) (.pub "2".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "3".toUTF8) (.pub "4".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "3".toUTF8) (.pub "5".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "3".toUTF8) (.pub "6".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
    · rcases rowsM with ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩
      · exact distinctMessages (.pub "4".toUTF8) (.pub "3".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "4".toUTF8) (.pub "1".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "4".toUTF8) (.pub "2".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact noFault hs hm hk registered9 bad
      · exact distinctMessages (.pub "4".toUTF8) (.pub "5".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "4".toUTF8) (.pub "6".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
    · rcases rowsM with ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩
      · exact distinctMessages (.pub "5".toUTF8) (.pub "3".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "5".toUTF8) (.pub "1".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "5".toUTF8) (.pub "2".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "5".toUTF8) (.pub "4".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact noFault hs hm hk registered10 bad
      · exact distinctMessages (.pub "5".toUTF8) (.pub "6".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
    · rcases rowsM with ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩ | ⟨hm,hk,hmn⟩
      · exact distinctMessages (.pub "6".toUTF8) (.pub "3".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "6".toUTF8) (.pub "1".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "6".toUTF8) (.pub "2".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "6".toUTF8) (.pub "4".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact distinctMessages (.pub "6".toUTF8) (.pub "5".toUTF8) (by decide +kernel) (hn.symm.trans hmn)
      · exact noFault hs hm hk registered11 bad
  · have conflict := root_congr (aggPart source)
    exact (by decide : "pair" ≠ "union") conflict

#tamarin_check_axioms proof
end testcases.SixSignatures_false
