import External.double_ratchet_clone_detection.double_ratchet.EpochOrigin
import External.double_ratchet_clone_detection.double_ratchet.EpochBudget

namespace double_ratchet.honest_user_must_have_current_epoch_key
open Tamarin.Semantics ThreadOrigin
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

theorem proof : double_ratchet.honest_user_must_have_current_epoch_key := by
  intro tr adm θ sorted a ha th ht b hb e1 _ e2 _ e3 _ s _ n _ i j k
    ⟨ij,jk,step,first,second,different,noClone,_⟩ equal
  change i < j at ij
  change j < k at jk
  change tr.actionOccursAt (row "StartInitialize" [cls th,cls a,cls b,cls e1]) i at first
  change tr.actionOccursAt (row "StartInitialize" [cls th,cls a,cls b,cls e2]) j at second
  change tr.actionOccursAt (row "ChainStep" [cls th,cls a,cls b,cls e3,cls s,cls n]) k at step
  have keyEq : cls e1 = cls e3 := Msg.cls_eq_iff.mpr equal
  rw [← keyEq] at step
  obtain ⟨v,vk,init,afterInit⟩ := (EpochOrigin.latest adm θ sorted step).resolve_right
    (fun ⟨l,lt,copy⟩ => noClone ⟨l,lt,copy⟩)
  have bound : v ≤ k := vk.elim (fun h => h ▸ Std.le_refl _) Std.le_of_lt
  obtain ⟨w,_,start,afterStart⟩ := (EpochOrigin.startBeforeInit adm init).resolve_right
    (fun ⟨l,lt,copy⟩ => noClone ⟨l,Std.lt_of_lt_of_le lt bound,copy⟩)
  have origin : w = i := EpochBudget.uniqueStart adm θ sorted th a b e1 ht ha hb start first
  subst w
  by_cases earlier : j < v
  · exact afterStart second rfl ij earlier
  by_cases later : v < j
  · exact afterInit second rfl later jk
  have same : v = j := by grind
  exact different (Msg.cls_eq_iff.mp (EpochOrigin.coinitialized adm (same ▸ init) second))

#tamarin_check_axioms proof
end double_ratchet.honest_user_must_have_current_epoch_key
