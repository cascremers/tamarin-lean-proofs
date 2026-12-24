import External.oauth_wim.OAuth_proof.Methods
import TamarinDyLean.Replay.Kernel

namespace OAuth.aux_honest_replies
open Tamarin.Semantics Redirect

theorem proof : OAuth.aux_honest_replies := by
  intro tr adm θ _ b _ n _ body hb d hd other _ d' _ input hi scheme hs i j ⟨root,send⟩
  have original : Root tr (cls b) (cls n) ⟨input,hi⟩ i := ⟨⟨body,hb⟩,⟨d,hd⟩,⟨scheme,hs⟩,root⟩
  obtain ⟨ep,he,σ,fire,event⟩ := T.firing_of_action adm.1 send
  change ep ∈ [(R[44],R[44].actions[8])] at he
  obtain rfl := List.mem_singleton.mp he
  have browser : cls (σ ⟨"Browser",.pub⟩) = cls b := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) event)
  have chain : cls (σ ⟨"redirnonce",.fresh⟩) = cls n := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) event)
  let msg : V := ⟨σ ⟨"nonce",.fresh⟩,T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"nonce",.fresh⟩) (by decide +kernel)⟩
  have request := fire.action R[44].actions[9] (List.getElem_mem ..)
  change tr.actionOccursAt ⟨"SentRequest",false,[cls (σ ⟨"Browser",.pub⟩),cls (σ ⟨"Domain",.pub⟩),
    cls (σ ⟨"Scheme",.pub⟩),cls (σ ⟨"redirnonce",.fresh⟩),cls msg]⟩ j at request
  rw [browser,chain] at request
  rcases requestParent (i := msg) adm.1 request with ⟨x,q,prev,before⟩ | ⟨q,hr,_⟩
  · have first : ∃ (y z : V) (u l : Rat), Root tr (cls b) (cls n) y l ∧ Hop tr (cls b) (cls n) y z u ∧ u < j := by
      rcases beginning adm.1 prev with ⟨y,z,u,l,h,hc,lt⟩ | ⟨l,h⟩
      · exact ⟨y,z,u,l,h,hc,Std.lt_trans lt before⟩
      · exact ⟨x,msg,q,l,h,prev,before⟩
    obtain ⟨y,z,u,l,hr,⟨dom,status,payload,hop⟩,lt⟩ := first
    rw [← rootMessage adm.1 original hr] at hop
    have allowed := (responseStatus adm hop).1
    exact .inr ⟨status,status.2,z,z.2,payload,payload.2,dom,dom.2,u,
      ⟨allowed.imp Msg.cls_eq_iff.mp Msg.cls_eq_iff.mp,hop⟩,lt⟩
  · have observed := fire.action R[44].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt ⟨"Send_Request_Nonce",false,[cls msg]⟩ j at observed
    rw [rootMessage adm.1 hr original] at observed
    exact .inl observed

#tamarin_check_axioms proof
end OAuth.aux_honest_replies
