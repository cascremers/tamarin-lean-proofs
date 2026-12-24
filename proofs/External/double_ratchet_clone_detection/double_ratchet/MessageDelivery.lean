import External.double_ratchet_clone_detection.double_ratchet.ReplaySetup
import External.double_ratchet_clone_detection.double_ratchet.ThreadOrigin
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.GroundBindings

namespace double_ratchet.MessageDelivery
open Tamarin.Semantics GroundExecution ThreadOrigin
private abbrev T := double_ratchet.deep
private abbrev R := T.rules
private abbrev E := T.sig.equations
private abbrev V := Value T.sig
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

def pair (x y : V) : V := .app "pair" [x,y] (by decide : T.sig.hasSym "pair" 2 = true)
def cipher (payload key : V) : V := .app "senc" [payload,key] (by decide : T.sig.hasSym "senc" 2 = true)
def mac (body epoch : V) : V := .app "MAC" [body,epoch] (by decide : T.sig.hasSym "MAC" 2 = true)
def message (payload key publicKey counter : V) : V :=
  pair (cipher payload key) (pair publicKey counter)

def argument (x : TheoryTerm) (i : Nat) : TheoryTerm :=
  match x with
  | .app _ xs => xs[i]?.getD (.pub "0")
  | _ => .pub "0"

def value {σ : GSubst FV PV} (sorted : σ.RespectsSorts T.sig) (x : TheoryTerm)
    (decl : x.declared T.sig = true) : V :=
  ⟨x.inst σ,T.built_term (by intro h; contradiction) sorted x decl⟩

/-- A network delivery carries the original authenticated message and the
sender's chain and payload observations at the time of transmission. -/
structure Sent (tr : Trace FV PV E) (before : Rat) (sender receiver packet : Q) where
  thread : V
  epoch : V
  counter : V
  payload : V
  key : V
  publicKey : V
  previousReceive : Q
  time : Rat
  earlier : time < before
  envelope : cls (pair (message payload key publicKey counter)
    (mac (message payload key publicKey counter) epoch)).term = packet
  chain : tr.actionOccursAt (row "ChainStep" [cls thread.term,sender,receiver,cls epoch.term,cls counter.term,previousReceive]) time
  sent : tr.actionOccursAt (row "SendPayload" [cls thread.term,sender,receiver,cls payload.term]) time

variable {tr : Trace FV PV E}

theorem delivery {r σ t} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm)
    (hp : p ∈ r.premises) (name : p.name = "Rcv") {sender receiver packet : Q}
    (fields : (p.inst E σ).args = [receiver,sender,packet]) :
    Nonempty (Sent tr t sender receiver packet) := by
  obtain ⟨ep,he,ρ,u,ut,relay,eq⟩ := fire.origin p hp
  rw [name] at he
  change ep ∈ [(R[7],R[7].conclusions[0]),(R[9],R[9].conclusions[0]),
    (R[11],R[11].conclusions[0]),(R[13],R[13].conclusions[0])] at he
  have relayFields := (congrArg Fact.args eq).trans fields
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · obtain ⟨ep,he,τ,v,vu,send,origin⟩ := relay.origin R[7].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[6],R[6].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    let body := R[6].actions[2].args[3]
    let key := value send.sorted (argument (argument body 0) 1) (by decide +kernel)
    let pk := value send.sorted (argument (argument body 1) 0) (by decide +kernel)
    let fresh := fun x => value send.sorted (.var ⟨x,.fresh⟩) rfl
    let msg := fun x => value send.sorted (.var ⟨x,.msg⟩) rfl
    let data := fresh "msgPayload"
    let count := msg "sndCtr"
    let epoch := msg "epochKey"
    have ids := congrArg Fact.args origin
    have senderEq := (Option.some.inj (congrArg (·[0]?) ids)).trans (Option.some.inj (congrArg (·[1]?) relayFields))
    have receiverEq := (Option.some.inj (congrArg (·[1]?) ids)).trans (Option.some.inj (congrArg (·[0]?) relayFields))
    have packetEq := (Option.some.inj (congrArg (·[2]?) ids)).trans (Option.some.inj (congrArg (·[2]?) relayFields))
    refine ⟨⟨fresh "userThread",epoch,count,data,key,pk,cls (τ ⟨"rcvCtr",.msg⟩),v,
      Std.lt_trans vu ut,packetEq,?_,?_⟩⟩
    · rw [← senderEq,← receiverEq]
      exact send.action R[6].actions[4] (List.getElem_mem ..)
    · rw [← senderEq,← receiverEq]
      exact send.action R[6].actions[7] (List.getElem_mem ..)
  · obtain ⟨ep,he,τ,v,vu,send,origin⟩ := relay.origin R[9].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[8],R[8].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    let body := R[8].actions[2].args[3]
    let key := value send.sorted (argument (argument body 0) 1) (by decide +kernel)
    let pk := value send.sorted (argument (argument body 1) 0) (by decide +kernel)
    let fresh := fun x => value send.sorted (.var ⟨x,.fresh⟩) rfl
    let msg := fun x => value send.sorted (.var ⟨x,.msg⟩) rfl
    let data := fresh "msgPayload"
    let count := msg "sndCtr"
    let epoch := msg "epochKey"
    have ids := congrArg Fact.args origin
    have senderEq := (Option.some.inj (congrArg (·[0]?) ids)).trans (Option.some.inj (congrArg (·[1]?) relayFields))
    have receiverEq := (Option.some.inj (congrArg (·[1]?) ids)).trans (Option.some.inj (congrArg (·[0]?) relayFields))
    have packetEq := (Option.some.inj (congrArg (·[2]?) ids)).trans (Option.some.inj (congrArg (·[2]?) relayFields))
    refine ⟨⟨fresh "userThread",epoch,count,data,key,pk,cls (τ ⟨"rcvCtr",.msg⟩),v,
      Std.lt_trans vu ut,packetEq,?_,?_⟩⟩
    · rw [← senderEq,← receiverEq]
      exact send.action R[8].actions[4] (List.getElem_mem ..)
    · rw [← senderEq,← receiverEq]
      exact send.action R[8].actions[7] (List.getElem_mem ..)
  · obtain ⟨ep,he,τ,v,vu,send,origin⟩ := relay.origin R[11].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[10],R[10].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    let body := R[10].actions[0].args[3]
    let key := value send.sorted (argument (argument body 0) 1) (by decide +kernel)
    let pk := value send.sorted (argument (argument body 1) 0) (by decide +kernel)
    let fresh := fun x => value send.sorted (.var ⟨x,.fresh⟩) rfl
    let msg := fun x => value send.sorted (.var ⟨x,.msg⟩) rfl
    let data := fresh "msgPayload"
    let count := msg "sndCtr"
    let epoch := msg "epochKey"
    have ids := congrArg Fact.args origin
    have senderEq := (Option.some.inj (congrArg (·[0]?) ids)).trans (Option.some.inj (congrArg (·[1]?) relayFields))
    have receiverEq := (Option.some.inj (congrArg (·[1]?) ids)).trans (Option.some.inj (congrArg (·[0]?) relayFields))
    have packetEq := (Option.some.inj (congrArg (·[2]?) ids)).trans (Option.some.inj (congrArg (·[2]?) relayFields))
    refine ⟨⟨fresh "userThread",epoch,count,data,key,pk,cls (τ ⟨"rcvCtr",.msg⟩),v,
      Std.lt_trans vu ut,packetEq,?_,?_⟩⟩
    · rw [← senderEq,← receiverEq]
      exact send.action R[10].actions[2] (List.getElem_mem ..)
    · rw [← senderEq,← receiverEq]
      exact send.action R[10].actions[5] (List.getElem_mem ..)
  · obtain ⟨ep,he,τ,v,vu,send,origin⟩ := relay.origin R[13].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[12],R[12].conclusions[2])] at he
    obtain rfl := List.mem_singleton.mp he
    let body := R[12].actions[0].args[3]
    let key := value send.sorted (argument (argument body 0) 1) (by decide +kernel)
    let pk := value send.sorted (argument (argument body 1) 0) (by decide +kernel)
    let fresh := fun x => value send.sorted (.var ⟨x,.fresh⟩) rfl
    let msg := fun x => value send.sorted (.var ⟨x,.msg⟩) rfl
    let data := fresh "msgPayload"
    let count := msg "sndCtr"
    let epoch := msg "epochKey"
    have ids := congrArg Fact.args origin
    have senderEq := (Option.some.inj (congrArg (·[0]?) ids)).trans (Option.some.inj (congrArg (·[1]?) relayFields))
    have receiverEq := (Option.some.inj (congrArg (·[1]?) ids)).trans (Option.some.inj (congrArg (·[0]?) relayFields))
    have packetEq := (Option.some.inj (congrArg (·[2]?) ids)).trans (Option.some.inj (congrArg (·[2]?) relayFields))
    refine ⟨⟨fresh "userThread",epoch,count,data,key,pk,cls (τ ⟨"rcvCtr",.msg⟩),v,
      Std.lt_trans vu ut,packetEq,?_,?_⟩⟩
    · rw [← senderEq,← receiverEq]
      exact send.action R[12].actions[2] (List.getElem_mem ..)
    · rw [← senderEq,← receiverEq]
      exact send.action R[12].actions[5] (List.getElem_mem ..)

#tamarin_check_axioms delivery
end double_ratchet.MessageDelivery
