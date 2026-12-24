import External.imessage_pq3.model.PacketAgreement

namespace iMessagePQ3.Auto_NoninjectiveAgreement
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SignedPackets
open SessionEvents (T R Q row)

theorem proof : iMessagePQ3.Auto_NoninjectiveAgreement := by
  intro tr adm θ _ id _ index _ a _ b _ m _ ad _ t seen
  by_cases leak : ∃ u, tr.actionOccursAt (row "RevealIdentityKey" [cls a]) u ∧ u < t
  · exact .inr leak
  obtain ⟨ex,valid,rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row "MessageReceived" [cls id,cls index,cls a,cls b,cls m,cls ad]) t at seen
  obtain ⟨k,σ,i,recv,rfl,fields⟩ := PacketAgreement.received valid seen
  simp only [List.cons.injEq,and_true] at fields
  obtain ⟨_,ix,sender,recipient,content,associated⟩ := fields
  obtain ⟨s,ρ,u,lt,send,same⟩ := AuthenticatedPacket.fromSend adm.2 valid k recv
    (fun v before rev => leak ⟨v,sender ▸ rev,before⟩)
  have matched := PacketAgreement.matching adm.2 valid s k send recv same
  have action := PacketAgreement.sent valid s send
  rw [matched.index,matched.sender,matched.receiver,matched.message,matched.associated,ix,sender,recipient,content,associated] at action
  exact .inl ⟨fr ρ "id",T.built_term AuthenticatedPacket.ok.natsyms send.sorted (.var ⟨"id",.fresh⟩) (by decide),
    ((u+1 : Nat) : Rat),action,Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)⟩

#tamarin_check_axioms proof
end iMessagePQ3.Auto_NoninjectiveAgreement
