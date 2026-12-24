import External.double_ratchet_clone_detection.double_ratchet.EpochSynchronization

namespace double_ratchet.AuthenticatedReceipt
open Tamarin.Semantics GroundExecution ThreadOrigin MessageDelivery
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev V := Value T.sig
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
variable {tr : Trace FV PV E}

private theorem sigOK : TamarinDyLean.SigOK T.sig :=
  .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem parts {x y x' y' : V} (same : cls (pair x y).term = cls (pair x' y').term) :
    cls x.term = cls x'.term ∧ cls y.term = cls y'.term :=
  pairClassParts (by decide +kernel) (by decide +kernel) same

/-- A receive observes the original sender's counter under the receiver's epoch. -/
structure Origin (tr : Trace FV PV E) (receiveThread sender receiver epoch number : Q) (j : Rat) where
  thread : V
  payload : V
  previousReceive : Q
  time : Rat
  earlier : time < j
  chain : tr.actionOccursAt (row "ChainStep" [cls thread.term,sender,receiver,epoch,number,previousReceive]) time
  sent : tr.actionOccursAt (row "SendPayload" [cls thread.term,sender,receiver,cls payload.term]) time
  received : tr.actionOccursAt (row "ReceivePayload" [receiveThread,receiver,sender,cls payload.term]) j

theorem authenticated (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {r σ j} (fire : FiringAt T tr j r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) (name : p.name = "Rcv")
    (th sender receiver epoch payload key pk count tag : V) {other : Q}
    (fields : (p.inst E σ).args = [cls receiver.term,cls sender.term,cls (pair (message payload key pk count) tag).term])
    (chain : tr.actionOccursAt (row "ChainStep" [cls th.term,cls receiver.term,cls sender.term,cls epoch.term,other,cls count.term]) j)
    (received : tr.actionOccursAt (row "ReceivePayload" [cls th.term,cls receiver.term,cls sender.term,cls payload.term]) j)
    (cleanS : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls sender.term,cls receiver.term]) l)
    (cleanR : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [cls receiver.term,cls sender.term]) l) :
    Nonempty (Origin tr (cls th.term) (cls sender.term) (cls receiver.term) (cls epoch.term) (cls count.term) j) ∧
    cls tag.term = cls (mac (message payload key pk count) epoch).term := by
  obtain ⟨src⟩ := delivery fire p hp name fields
  have ⟨bodyEq,tagEq⟩ := parts src.envelope
  have ⟨cipherEq,rest⟩ := parts bodyEq
  have counterEq := (parts rest).2
  have payloadEq := TamarinDyLean.free_application_argument sigOK (f := "senc")
    (xs := [src.payload.term,src.key.term]) (ys := [payload.term,key.term]) (by decide)
    (by decide : T.sig.hasSym "senc" 2 = true) (by decide : T.sig.hasSym "senc" 2 = true)
    cipherEq 0 rfl rfl src.payload.built payload.built
  have seen := src.sent
  change tr.actionOccursAt (row "SendPayload" [cls src.thread.term,cls sender.term,cls receiver.term,cls src.payload.term]) src.time at seen
  change cls src.payload.term = cls payload.term at payloadEq
  rw [payloadEq] at seen
  have epochs := EpochSynchronization.synchronized adm θ sorted src.thread th sender receiver src.epoch epoch payload
    src.earlier src.chain chain seen received cleanS cleanR
  have source := src.chain
  change tr.actionOccursAt (row "ChainStep" [cls src.thread.term,cls sender.term,cls receiver.term,cls src.epoch.term,cls src.counter.term,src.previousReceive]) src.time at source
  change cls src.epoch.term = cls epoch.term at epochs
  rw [epochs,counterEq] at source
  refine ⟨⟨⟨src.thread,payload,src.previousReceive,src.time,src.earlier,source,seen,received⟩⟩,?_⟩
  apply tagEq.symm.trans
  exact Msg.cls_eq_iff.mpr ((EqE.cong "MAC" [] [src.epoch.term] (Msg.cls_eq_iff.mp bodyEq)).trans
    (EqE.cong "MAC" [(message payload key pk count).term] [] (Msg.cls_eq_iff.mp epochs)))

private abbrev atIndex (xs : List Q) (i : Nat) := xs[i]?.getD (cls (.pub "0".toUTF8))
private abbrev atTerm (f : Fact TheoryTerm) (i : Nat) := f.args[i]?.getD (.pub "0")

theorem atRule (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    (ep) (he : ep ∈ T.emitters "ReceivesMessage") {j σ} (fire : FiringAt T tr j ep.1 σ)
    (cleanS : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser"
      [atIndex (ep.2.inst E σ).args 2,atIndex (ep.2.inst E σ).args 1]) l)
    (cleanR : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser"
      [atIndex (ep.2.inst E σ).args 1,atIndex (ep.2.inst E σ).args 2]) l) :
    (let xs := (ep.2.inst E σ).args
     Nonempty (Origin tr (atIndex xs 0) (atIndex xs 2) (atIndex xs 1) (atIndex xs 4) (atIndex xs 5) j)) ∧
    cls (σ ⟨"messageMAC",.msg⟩) = cls (.app "MAC" [(atTerm ep.2 3).inst σ,σ ⟨"epochKey",.msg⟩]) := by
  let fresh := fun x => value fire.sorted (.var ⟨x,.fresh⟩) rfl
  let msg := fun x => value fire.sorted (.var ⟨x,.msg⟩) rfl
  let body := atTerm ep.2 3
  change ep ∈ [(R[14],R[14].actions[6]),(R[15],R[15].actions[2]),(R[16],R[16].actions[0]),
    (R[17],R[17].actions[0]),(R[18],R[18].actions[0]),(R[19],R[19].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact authenticated adm θ sorted fire R[14].premises[1] (List.getElem_mem ..) rfl
      (fresh "userThread") (fresh "partner") (fresh "user") (msg "epochKey") (msg "msgPayload")
      (value fire.sorted (argument (argument body 0) 1) (by decide +kernel))
      (value fire.sorted (argument (argument body 1) 0) (by decide +kernel))
      (value fire.sorted R[14].actions[6].args[5] (by decide +kernel)) (msg "messageMAC") rfl
      (fire.action R[14].actions[2] (List.getElem_mem ..)) (fire.action R[14].actions[5] (List.getElem_mem ..)) cleanS cleanR
  · exact authenticated adm θ sorted fire R[15].premises[1] (List.getElem_mem ..) rfl
      (fresh "userThread") (fresh "partner") (fresh "user") (msg "epochKey") (msg "msgPayload")
      (value fire.sorted (argument (argument body 0) 1) (by decide +kernel))
      (value fire.sorted (argument (argument body 1) 0) (by decide +kernel))
      (value fire.sorted R[15].actions[2].args[5] (by decide +kernel)) (msg "messageMAC") rfl
      (fire.action R[15].actions[3] (List.getElem_mem ..)) (fire.action R[15].actions[6] (List.getElem_mem ..)) cleanS cleanR
  · exact authenticated adm θ sorted fire R[16].premises[1] (List.getElem_mem ..) rfl
      (fresh "userThread") (fresh "partner") (fresh "user") (msg "epochKey") (msg "msgPayload")
      (value fire.sorted (argument (argument body 0) 1) (by decide +kernel))
      (value fire.sorted (argument (argument body 1) 0) (by decide +kernel))
      (value fire.sorted R[16].actions[0].args[5] (by decide +kernel)) (msg "messageMAC") rfl
      (fire.action R[16].actions[1] (List.getElem_mem ..)) (fire.action R[16].actions[4] (List.getElem_mem ..)) cleanS cleanR
  · exact authenticated adm θ sorted fire R[17].premises[1] (List.getElem_mem ..) rfl
      (fresh "userThread") (fresh "partner") (fresh "user") (msg "epochKey") (msg "msgPayload")
      (value fire.sorted (argument (argument body 0) 1) (by decide +kernel))
      (value fire.sorted (argument (argument body 1) 0) (by decide +kernel))
      (value fire.sorted R[17].actions[0].args[5] (by decide +kernel)) (msg "messageMAC") rfl
      (fire.action R[17].actions[1] (List.getElem_mem ..)) (fire.action R[17].actions[4] (List.getElem_mem ..)) cleanS cleanR
  · exact authenticated adm θ sorted fire R[18].premises[2] (List.getElem_mem ..) rfl
      (fresh "userThread") (fresh "partner") (fresh "user") (msg "epochKey") (msg "msgPayload")
      (value fire.sorted (argument (argument body 0) 1) (by decide +kernel))
      (value fire.sorted (argument (argument body 1) 0) (by decide +kernel))
      (value fire.sorted R[18].actions[0].args[5] (by decide +kernel)) (msg "messageMAC") rfl
      (fire.action R[18].actions[1] (List.getElem_mem ..)) (fire.action R[18].actions[3] (List.getElem_mem ..)) cleanS cleanR
  · exact authenticated adm θ sorted fire R[19].premises[2] (List.getElem_mem ..) rfl
      (fresh "userThread") (fresh "partner") (fresh "user") (msg "epochKey") (msg "msgPayload")
      (value fire.sorted (argument (argument body 0) 1) (by decide +kernel))
      (value fire.sorted (argument (argument body 1) 0) (by decide +kernel))
      (value fire.sorted R[19].actions[0].args[5] (by decide +kernel)) (msg "messageMAC") rfl
      (fire.action R[19].actions[1] (List.getElem_mem ..)) (fire.action R[19].actions[3] (List.getElem_mem ..)) cleanS cleanR

theorem origin (adm : T.IsAdmissibleTrace tr) (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    {th sender receiver body epoch n : Q} {j}
    (seen : tr.actionOccursAt (row "ReceivesMessage" [th,receiver,sender,body,epoch,n]) j)
    (cleanS : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [sender,receiver]) l)
    (cleanR : ∀ l, l < j → ¬tr.actionOccursAt (row "CloneUser" [receiver,sender]) l) :
    Nonempty (Origin tr th sender receiver epoch n j) := by
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  have fields := congrArg Fact.args eq
  have found := (atRule adm θ sorted ep he fire (by rw [fields]; exact cleanS)
    (by rw [fields]; exact cleanR)).1
  dsimp only at found
  rw [fields] at found
  exact found

#tamarin_check_axioms atRule
#tamarin_check_axioms origin
#tamarin_check_axioms authenticated
end double_ratchet.AuthenticatedReceipt
