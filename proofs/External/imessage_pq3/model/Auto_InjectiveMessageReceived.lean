import External.imessage_pq3.model.Delivery
import External.imessage_pq3.model.GeneratedShare
import External.imessage_pq3.model.IndexOrder
import TamarinDyLean.ProtocolProofs.SharedExponent

namespace iMessagePQ3.Auto_InjectiveMessageReceived
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews Delivery
open SessionEvents (T R Q row atIndex)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem deliveries {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {t u id id' i j a b a' b' m ad pk pk' key key'}
    (h : Evidence ex.trace t id i a b m ad pk key) (k : Evidence ex.trace u id' j a' b' m ad pk' key') :
    t = u ∨ (pk = pk' ∧ key = key' ∧ a = a' ∧ b = b' ∧ ∃ x, ex.trace.actionOccursAt (row "ECDHPreKeyGen" [b,pk]) x) := by
  have trace : IsTrace T.sig T.protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have consumes : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "MessageSent" 4) = true := by decide +kernel
  have same := Theory.fresh_action_time trace (by decide +kernel) 4 4 consumes consumes
    (x := m) rfl rfl h.sent k.sent
  have msgs := Theory.sameTimeAction trace "MessageSent" (by decide +kernel) rfl rfl h.sent (same.symm ▸ k.sent)
  have ss := Theory.sameTimeAction trace "SessionSecrets" (by decide +kernel) rfl rfl h.secrets (same.symm ▸ k.secrets)
  have eqs := congrArg Fact.args msgs
  change [_,i,a,b,m,ad] = [_,j,a',b',m,ad] at eqs
  simp only [List.cons.injEq,and_true] at eqs
  obtain ⟨_,rfl,rfl,rfl⟩ := eqs
  have mkEq := h.sentKey.symm.trans ((congrArg (fun f : GFact FV PV E => atIndex f.args 6) ss).trans k.sentKey)
  have pubEq := h.sentShare.symm.trans ((congrArg (fun f : GFact FV PV E => atIndex f.args 0) ss).trans k.sentShare)
  have ckEq := TamarinDyLean.free_application_argument AuthenticatedPacket.ok (f := "hkdf")
    (xs := [h.ck,lit "msg_key"]) (ys := [k.ck,lit "msg_key"]) (by decide) (by decide : T.sig.hasSym "hkdf" 2 = true)
    (by decide : T.sig.hasSym "hkdf" 2 = true) (h.derived.symm.trans (mkEq.trans k.derived)) 0 rfl rfl h.built k.built
  have dh := h.linked.sameDH k.linked (h.linked.sameRoot k.linked ckEq)
  have replacePub := Msg.cls_eq_iff.mpr (EqE.cong "exp" [] [k.recvSk] (Msg.cls_eq_iff.mp pubEq.symm))
  have pkEq := h.localShare.trans ((TamarinDyLean.cancel_shared_exponent (E := E) (by decide +kernel)
    (lit "g") h.sendSk h.recvSk k.recvSk (dh.trans replacePub)).trans k.localShare.symm)
  rcases h.source with ⟨x,gen,_⟩ | ⟨x,pre,_⟩
  · rcases k.source with ⟨y,gen',_⟩ | ⟨y,pre,_⟩
    · have ids := GeneratedShare.session valid gen (pkEq.symm ▸ gen')
      exact .inl (IndexOrder.unique trace h.localInfo (ids.symm ▸ k.localInfo))
    · exact .inr ⟨pkEq,mkEq,rfl,rfl,y,pkEq.symm ▸ pre⟩
  · exact .inr ⟨pkEq,mkEq,rfl,rfl,x,pre⟩

theorem proof : iMessagePQ3.Auto_InjectiveMessageReceived := by
  intro tr adm θ _ id1 _ id2 _ i _ j _ a _ a' _ b _ b' _ m _ ad _ pk _ spk _ kem _ enc _ rk _ ck _ mk _
    pk' _ spk' _ kem' _ enc' _ rk' _ ck' _ mk' _ t u ⟨rec1,ss1,rec2,ss2⟩
  by_cases leak : ∃ v, tr.actionOccursAt (row "RevealIdentityKey" [cls a]) v ∧ v < t
  · exact .inr (.inr (.inl leak))
  by_cases leak' : ∃ v, tr.actionOccursAt (row "RevealIdentityKey" [cls a']) v ∧ v < u
  · exact .inr (.inr (.inr leak'))
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨h⟩ := evidence adm.2 valid rec1 ss1 leak
  obtain ⟨k⟩ := evidence adm.2 valid rec2 ss2 leak'
  rcases deliveries valid h k with tm | ⟨p,key,s,r,pre⟩
  · exact .inl tm
  · exact .inr (.inl ⟨Msg.cls_eq_iff.mp p,Msg.cls_eq_iff.mp key,Msg.cls_eq_iff.mp s,Msg.cls_eq_iff.mp r,pre⟩)

#tamarin_check_axioms proof
end iMessagePQ3.Auto_InjectiveMessageReceived
