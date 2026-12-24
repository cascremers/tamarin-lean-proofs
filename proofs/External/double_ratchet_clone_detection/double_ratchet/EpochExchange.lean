import External.double_ratchet_clone_detection.double_ratchet.MessageDelivery
import External.double_ratchet_clone_detection.double_ratchet.honest_user_must_have_current_epoch_key
import External.double_ratchet_clone_detection.double_ratchet.Association

namespace double_ratchet.EpochExchange
open Tamarin.Semantics GroundExecution ThreadOrigin MessageDelivery
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev V := Value T.sig
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
private abbrev hash (a : Msg FV PV) : Msg FV PV := .app "h" [a]
variable {tr : Trace FV PV E}

/-- Both initialization roles receive the root that the opposite thread sent
when it started the same epoch. -/
structure Exchange (tr : Trace FV PV E) (th a b epoch : Q) (t : Rat) where
  peer : V
  root : V
  time : Rat
  earlier : time < t
  start : tr.actionOccursAt (row "StartInitialize" [cls peer.term,b,a,epoch]) time
  sent : tr.actionOccursAt (row "SendPayload" [cls peer.term,b,a,cls root.term]) time
  received : tr.actionOccursAt (row "ReceivePayload" [th,a,b,cls root.term]) t

theorem exchange (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {th a b epoch t}
    (init : tr.actionOccursAt (row "Initialized" [th,a,b,epoch]) t) :
    Nonempty (Exchange tr th a b epoch t) := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action valid init
  have observed := congrArg Fact.args eq
  change ep ∈ [(R[4],R[4].actions[1]),(R[5],R[5].actions[0])] at he
  rcases List.mem_cons.mp he with rfl | he
  · obtain ⟨ep,he,τ,u,lt,other,eq⟩ := fire.origin R[4].premises[1] (List.getElem_mem ..)
    change ep ∈ [(R[3],R[3].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    have link := congrArg Fact.args eq
    let peer := value other.sorted (.var ⟨"userThread",.fresh⟩) rfl
    let root := value other.sorted R[3].actions[2].args[3] (by decide +kernel)
    have rootEq : cls root.term = cls (σ ⟨"rootKey",.msg⟩) := Option.some.inj (congrArg (·[2]?) link)
    have hashEq : cls (hash root.term) = epoch :=
      (Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp rootEq))).trans
        (Option.some.inj (congrArg (·[3]?) observed))
    have ea := (Option.some.inj (congrArg (·[0]?) link)).trans (Option.some.inj (congrArg (·[1]?) observed))
    have eb := (Option.some.inj (congrArg (·[1]?) link)).trans (Option.some.inj (congrArg (·[2]?) observed))
    refine ⟨⟨peer,root,u,lt,?_,?_,?_⟩⟩
    · rw [← ea,← eb,← hashEq]
      exact other.action R[3].actions[1] (List.getElem_mem ..)
    · rw [← ea,← eb]
      exact other.action R[3].actions[2] (List.getElem_mem ..)
    · have hth : cls (σ ⟨"userThread",.fresh⟩) = th := Option.some.inj (congrArg (·[0]?) observed)
      have ha : cls (σ ⟨"user",.fresh⟩) = a := Option.some.inj (congrArg (·[1]?) observed)
      have hb : cls (σ ⟨"partner",.fresh⟩) = b := Option.some.inj (congrArg (·[2]?) observed)
      rw [rootEq,← hth,← ha,← hb]
      exact fire.action R[4].actions[3] (List.getElem_mem ..)
  · obtain rfl := List.mem_singleton.mp he
    obtain ⟨ep,he,τ,u,lt,other,eq⟩ := fire.origin R[5].premises[1] (List.getElem_mem ..)
    change ep ∈ [(R[4],R[4].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    have link := congrArg Fact.args eq
    let peer := value other.sorted (.var ⟨"userThread",.fresh⟩) rfl
    let root := value other.sorted R[4].actions[4].args[3] (by decide +kernel)
    have rootEq : cls root.term = cls (σ ⟨"rootKey",.msg⟩) := Option.some.inj (congrArg (·[2]?) link)
    have hashEq : cls (hash root.term) = epoch :=
      (Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp rootEq))).trans
        (Option.some.inj (congrArg (·[3]?) observed))
    have ea := (Option.some.inj (congrArg (·[0]?) link)).trans (Option.some.inj (congrArg (·[1]?) observed))
    have eb := (Option.some.inj (congrArg (·[1]?) link)).trans (Option.some.inj (congrArg (·[2]?) observed))
    refine ⟨⟨peer,root,u,lt,?_,?_,?_⟩⟩
    · rw [← ea,← eb,← hashEq]
      exact other.action R[4].actions[0] (List.getElem_mem ..)
    · rw [← ea,← eb]
      exact other.action R[4].actions[4] (List.getElem_mem ..)
    · have hth : cls (σ ⟨"userThread",.fresh⟩) = th := Option.some.inj (congrArg (·[0]?) observed)
      have ha : cls (σ ⟨"user",.fresh⟩) = a := Option.some.inj (congrArg (·[1]?) observed)
      have hb : cls (σ ⟨"partner",.fresh⟩) = b := Option.some.inj (congrArg (·[2]?) observed)
      rw [rootEq,← hth,← ha,← hb]
      exact fire.action R[5].actions[3] (List.getElem_mem ..)

#tamarin_check_axioms exchange
end double_ratchet.EpochExchange
