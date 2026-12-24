import External.double_ratchet_clone_detection.double_ratchet.ReceiveOrder

namespace double_ratchet.received_rcv_nr_from_non_clone_increases_monotonically_for_epoch_key
open Tamarin.Semantics

theorem proof : double_ratchet.received_rcv_nr_from_non_clone_increases_monotonically_for_epoch_key := by
  intro tr adm θ sorted th ht sender hs receiver hr msg1 _ msg2 _ n1 _ n2 _ epoch he i j
    ⟨first,second,ij,noS,noR⟩
  rcases ReceiveOrder.ordered adm θ sorted ⟨th,ht⟩ ⟨sender,hs⟩ ⟨receiver,hr⟩ ⟨epoch,he⟩ ij first second
    (fun l lt copy => noS ⟨l,lt,copy⟩) (fun l lt copy => noR ⟨l,lt,copy⟩) with equal | ⟨d,hd,more⟩
  · exact Or.inl (Msg.cls_eq_iff.mp equal.symm)
  · exact Or.inr ⟨d,hd,Msg.cls_eq_iff.mp (more.trans (Msg.cls_binary "union" n1 d).symm)⟩

#tamarin_check_axioms proof
end double_ratchet.received_rcv_nr_from_non_clone_increases_monotonically_for_epoch_key
