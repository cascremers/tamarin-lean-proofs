import External.double_ratchet_clone_detection.double_ratchet.AuthenticatedReceipt

namespace double_ratchet.sound_clone_detection_epoch_key
open Tamarin.Semantics ThreadOrigin AuthenticatedReceipt
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

theorem proof : double_ratchet.sound_clone_detection_epoch_key := by
  intro tr adm θ sorted th _ user _ partner _ epoch _ count _ tag ht t
    ⟨detected,⟨expected,he,invalid⟩,cleanR⟩
  apply Classical.byContradiction
  intro cleanS
  obtain ⟨ep,member,σ,fire,eq⟩ := T.firing_of_action adm.1 invalid
  change ep ∈ [(R[18],R[18].actions[5])] at member
  obtain rfl := List.mem_singleton.mp member
  have observed := fire.identify_action "DetectClone" rfl R[18].actions[4] (by decide +kernel) detected
  have userEq : cls (σ ⟨"user",.fresh⟩) = cls user :=
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) observed)
  have partnerEq : cls (σ ⟨"partner",.fresh⟩) = cls partner :=
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) observed)
  have matched := (atRule adm θ sorted (R[18],R[18].actions[0])
    (List.getElem_mem (l := T.emitters "ReceivesMessage") (n := 4) (by decide)) fire
    (by
      change ∀ l, l < t → ¬tr.actionOccursAt (row "CloneUser" [cls (σ ⟨"partner",.fresh⟩),cls (σ ⟨"user",.fresh⟩)]) l
      rw [userEq,partnerEq]; exact fun l lt copy => cleanS ⟨l,lt,copy⟩)
    (by
      change ∀ l, l < t → ¬tr.actionOccursAt (row "CloneUser" [cls (σ ⟨"user",.fresh⟩),cls (σ ⟨"partner",.fresh⟩)]) l
      rw [userEq,partnerEq]; exact fun l lt copy => cleanR ⟨l,lt,copy⟩)).2
  have actual : cls (σ ⟨"messageMAC",.msg⟩) = cls tag :=
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  have required : cls (R[18].actions[5].args[1].inst σ) = cls expected :=
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
  have ne := adm.2 double_ratchet.invalid_mac.deep (List.getElem_mem (l := T.restrictions) (n := 6) (by decide))
    θ sorted tag ht expected he t invalid
  exact ne (Msg.cls_eq_iff.mp (actual.symm.trans (matched.trans required)))

#tamarin_check_axioms proof
end double_ratchet.sound_clone_detection_epoch_key
