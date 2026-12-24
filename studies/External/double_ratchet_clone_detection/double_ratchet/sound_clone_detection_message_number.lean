import External.double_ratchet_clone_detection.double_ratchet.rcv_nr_from_non_clone_increases_monotonically_for_epoch_key
import TamarinDyLean.ProtocolProofs.UnionGrowth

namespace double_ratchet.sound_clone_detection_message_number
open Tamarin.Semantics GroundExecution ThreadOrigin CounterOrder MessageDelivery
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

theorem proof : double_ratchet.sound_clone_detection_message_number := by
  intro tr adm θ sorted th ht user hu partner hp epoch he incoming hn tag _ t ⟨detected,noInvalid,noClone⟩
  apply Classical.byContradiction
  intro noPeerClone
  obtain ⟨ep,member,σ,fire,eq⟩ := T.firing_of_action adm.1 detected
  change ep ∈ [(R[18],R[18].actions[4]),(R[19],R[19].actions[4])] at member
  rcases List.mem_cons.mp member with rfl | member
  · have tagEq : cls (σ ⟨"messageMAC",.msg⟩) = cls tag :=
      Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)
    let expected := value fire.sorted R[18].actions[5].args[1] (by decide +kernel)
    apply noInvalid
    refine ⟨expected.term,expected.built,?_⟩
    change tr.actionOccursAt (row "InvalidMAC" [cls tag,cls expected.term]) t
    rw [← tagEq]
    exact fire.action R[18].actions[5] (List.getElem_mem ..)
  · obtain rfl := List.mem_singleton.mp member
    let fresh := fun x => value fire.sorted (.var ⟨x,.fresh⟩) rfl
    let msg := fun x => value fire.sorted (.var ⟨x,.msg⟩) rfl
    let current := msg "rcvCtr"
    let count := msg "inRcvCtr"
    have userEq : cls (fresh "user").term = cls user :=
      Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
    have peerEq : cls (fresh "partner").term = cls partner :=
      Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
    have cleanR : ∀ l, l < t → ¬tr.actionOccursAt (row "CloneUser" [cls (fresh "user").term,cls (fresh "partner").term]) l := by
      rw [userEq,peerEq]
      exact fun l lt copy => noClone ⟨l,lt,copy⟩
    have cleanS : ∀ l, l < t → ¬tr.actionOccursAt (row "CloneUser" [cls (fresh "partner").term,cls (fresh "user").term]) l := by
      rw [userEq,peerEq]
      exact fun l lt copy => noPeerClone ⟨l,lt,copy⟩
    have latest := fire.action R[19].actions[0] (List.getElem_mem ..)
    have nondecreasing : Weak T (cls current.term) (cls count.term) := by
      rcases CounterOrigin.before fire R[19].premises[0] (List.getElem_mem ..) rfl with zero | ⟨_,_,u,ut,old⟩ | ⟨u,ut,copy⟩
      · change cls current.term = SendCounterLowerBound.zero at zero
        rw [zero]
        obtain ⟨src⟩ := AuthenticatedReceipt.origin adm θ sorted latest cleanS cleanR
        exact SendCounterLowerBound.chain adm.1 src.chain
      · exact ReceiveOrder.ordered adm θ sorted (fresh "userThread") (fresh "partner") (fresh "user") (msg "epochKey")
          ut old latest cleanS cleanR
      · exact False.elim (cleanR u ut copy)
    obtain ⟨d,hd,low⟩ := adm.2 double_ratchet.detect_low_counters.deep (List.getElem_mem (l := T.restrictions) (n := 7) (by decide))
      θ sorted current.term current.built count.term count.built t (fire.action R[19].actions[6] (List.getElem_mem ..))
    have backwards : Strict T (cls count.term) (cls current.term) :=
      ⟨d,hd,(Msg.cls_eq_iff.mpr low).trans (Msg.cls_binary "union" count.term d)⟩
    obtain ⟨extra,_,cycle⟩ := advance (by decide) (by decide +kernel) nondecreasing backwards
    exact UnionGrowth.no_self_extension (E := E)
      (fun e he => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
        E.all (fun e => decide (e ∈ Exposure.equations)) = true) e he)) current.term extra
      (Msg.cls_eq_iff.mp (cycle.trans (Msg.cls_binary "union" current.term extra).symm))

#tamarin_check_axioms proof
end double_ratchet.sound_clone_detection_message_number
