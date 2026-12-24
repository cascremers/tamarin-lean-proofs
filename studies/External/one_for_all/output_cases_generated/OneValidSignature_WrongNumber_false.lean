import External.one_for_all.output_cases_generated.PairBag
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace testcases.OneValidSignature_WrongNumber_false
open Tamarin.Semantics GroundExecution testcases.Aggregate

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem proof : testcases.OneValidSignature_WrongNumber_false := by
  intro tr adm θ hθ
  rintro ⟨t, seen⟩
  obtain ⟨ep, he, σ, fire, _⟩ := Theory.firing_of_action adm.1 seen
  change ep ∈ [(sourceTheory.rules[52], sourceTheory.rules[52].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have only : OnlyAt tr t (agg (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))) (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "2".toUTF8))) falsity :=
    onlyAtOfFiring fire sourceTheory.rules[52].actions[0] (by decide +kernel) rfl
  have event := fire.action sourceTheory.rules[52].actions[0] (List.getElem_mem ..)
  change observed tr "VerifyAgg" [cls (agg (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8))),cls (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "2".toUTF8))),cls falsity] t at event
  have conflict := falseConflict adm θ hθ (a := (agg (pair (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) (.pub "1".toUTF8)))) (b := (pair (σ ⟨"m1", .fresh⟩) (pair (pk (σ ⟨"sk1", .fresh⟩)) (.pub "2".toUTF8))))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[52].actions[0].args[0] (by decide))
    (sourceTheory.built_term (by intro h; contradiction) fire.sorted sourceTheory.rules[52].actions[0].args[1] (by decide)) only event
  rcases conflict with ⟨si,nr,sr,m,key,mr,source,payload,bad⟩ | ⟨si,nr,m,key,source,payload,bad⟩
  · have conflict := root_congr (aggPart source)
    exact (by decide : "union" ≠ "pair") conflict
  · have rowsS : cls si = cls (sign (σ ⟨"m1", .fresh⟩) (σ ⟨"sk1", .fresh⟩)) ∧ cls nr = cls (.pub "1".toUTF8) := ⟨(pairParts (aggPart source)).1, (pairParts (aggPart source)).2⟩
    have rowsM : cls m = cls (σ ⟨"m1", .fresh⟩) ∧ cls key = cls (σ ⟨"sk1", .fresh⟩) ∧ cls nr = cls (.pub "2".toUTF8) := ⟨(pairParts payload).1, (pkPart (pairParts (pairParts payload).2).1), (pairParts (pairParts payload).2).2⟩
    rcases rowsS with ⟨hs,hn⟩
    rcases rowsM with ⟨hm,hk,hmn⟩
    exact distinctMessages (.pub "1".toUTF8) (.pub "2".toUTF8) (by decide +kernel) (hn.symm.trans hmn)

#tamarin_check_axioms proof
end testcases.OneValidSignature_WrongNumber_false
