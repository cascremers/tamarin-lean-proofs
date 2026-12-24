import External.double_ratchet_clone_detection.double_ratchet.CounterProgress

namespace double_ratchet.snd_nr_of_non_clone_increases_monotonically_for_epoch_key
open Tamarin.Semantics ThreadOrigin

theorem proof : double_ratchet.snd_nr_of_non_clone_increases_monotonically_for_epoch_key := by
  intro tr adm θ sorted th ht a ha b hb s _ s' _ n _ n' _ e _ i j ⟨first,second,_,_,ij,noClone⟩
  rcases CounterProgress.orderedSend adm θ sorted ht ha hb ij first second
      (fun l lt copy => noClone ⟨l,lt,copy⟩) with equal | ⟨d,hd,more⟩
  · exact Or.inl (Msg.cls_eq_iff.mp equal.symm)
  · exact Or.inr ⟨d,hd,Msg.cls_eq_iff.mp (more.trans (Msg.cls_binary "union" s d).symm)⟩

#tamarin_check_axioms proof
end double_ratchet.snd_nr_of_non_clone_increases_monotonically_for_epoch_key
