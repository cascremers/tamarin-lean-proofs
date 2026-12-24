import External.double_ratchet_clone_detection.double_ratchet.ReceiveOrder
import External.double_ratchet_clone_detection.double_ratchet.ReceiveObservations
import External.double_ratchet_clone_detection.double_ratchet.CounterOrigin
import External.double_ratchet_clone_detection.double_ratchet.SendCounterLowerBound

namespace double_ratchet.rcv_nr_from_non_clone_increases_monotonically_for_epoch_key
open Tamarin.Semantics GroundExecution ThreadOrigin CounterOrder
private abbrev T := double_ratchet.deep
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

theorem proof : double_ratchet.rcv_nr_from_non_clone_increases_monotonically_for_epoch_key := by
  intro tr adm θ sorted th ht sender hs receiver hr s1 _ s2 _ n1 _ n2 _ epoch he i j
    ⟨last,first,ij,noS,noR⟩
  have cleanS : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls sender,cls receiver]) l :=
    fun l lt copy => noS ⟨l,lt,copy⟩
  have cleanR : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls receiver,cls sender]) l :=
    fun l lt copy => noR ⟨l,lt,copy⟩
  have ordered : Weak T (cls n1) (cls n2) := by
    by_cases detected : ∃ f : GFact FV PV E, f.name = "DetectClone" ∧ tr.actionOccursAt f j
    · obtain ⟨_,name,detected⟩ := detected
      obtain ⟨msg,latest⟩ := ReceiveObservations.detectedReceipt adm.1 last name detected
      rcases CounterOrigin.counter adm.1 first with zero | ⟨m,_,u,ui,received⟩ | ⟨u,ui,copy⟩
      · obtain ⟨src⟩ := AuthenticatedReceipt.origin adm θ sorted latest cleanS cleanR
        change cls n1 = SendCounterLowerBound.zero at zero
        rw [zero]
        exact SendCounterLowerBound.chain adm.1 src.chain
      · exact ReceiveOrder.ordered adm θ sorted ⟨th,ht⟩ ⟨sender,hs⟩ ⟨receiver,hr⟩ ⟨epoch,he⟩
          (Std.lt_of_le_of_lt ui ij) received latest cleanS cleanR
      · exact False.elim (cleanR u (Std.lt_trans ui ij) copy)
    · exact CounterProgress.orderedReceive adm θ sorted ht hr hs ij first last cleanR
        (fun name act => detected ⟨_,name,act⟩)
  rcases ordered with equal | ⟨d,hd,more⟩
  · exact Or.inl (Msg.cls_eq_iff.mp equal.symm)
  · exact Or.inr ⟨d,hd,Msg.cls_eq_iff.mp (more.trans (Msg.cls_binary "union" n1 d).symm)⟩

#tamarin_check_axioms proof
end double_ratchet.rcv_nr_from_non_clone_increases_monotonically_for_epoch_key
