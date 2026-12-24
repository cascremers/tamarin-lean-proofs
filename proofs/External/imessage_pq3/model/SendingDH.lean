import External.imessage_pq3.model.DHKnowledge

namespace iMessagePQ3.SendingDH
open Tamarin.Semantics GroundExecution SessionIndex SignatureViews SendingRatchet DHDisclosures PeerShares
open SessionEvents (T R Q row)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def Exceptions (ex : Exe) (id me them own peer : Q) :=
  DHKnowledge.PQ ex ∨ (∃ t, ex.trace.actionOccursAt (row "RevealECDHPreKey" [them,peer]) t) ∨
    (∃ t, ex.trace.actionOccursAt (row "RevealECDHKey" [id,me,own]) t) ∨
    ∃ sid t, ex.trace.actionOccursAt (row "RevealECDHKey" [sid,them,peer]) t

theorem compromise {ex : Exe} (adm : T.Admits ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Kind) {i σ} (issue : Execution.Fired T ex i k.send.rule σ) (quiet : IdentityKeys.Quiet ex.trace (cls (pub σ "Them")) i)
    (input : RatchetDerivation.Input ex (cls (k.material valid issue).dh.term)) :
    Exceptions ex (cls (fr σ "id")) (cls (pub σ "Me")) (cls (pub σ "Them"))
      (cls (secret k.send 0 σ)) (cls (secret k.send 1 σ)) := by
  obtain ⟨h,j,τ,gen,who,shareEq⟩ := peer adm valid k issue quiet
  let remote : Issued ex := ⟨h,j,τ,gen⟩
  let localKey : Issued ex := ⟨.ephemeral k,i,σ,issue⟩
  have dh : (k.material valid issue).dh.term = RatchetDH.dh (msg σ "theirEcdhPk") localKey.key := by cases k <;> rfl
  change cls (share remote.key) = cls (msg σ "theirEcdhPk") at shareEq
  have eq : cls (RatchetDH.dh (share remote.key) localKey.key) = cls (k.material valid issue).dh.term := by
    rw [dh]
    exact Msg.cls_eq_iff.mpr (.cong "exp" [] [localKey.key] (Msg.cls_eq_iff.mp shareEq))
  have own : secret k.send 0 σ = share localKey.key := by cases k <;> rfl
  have other : secret k.send 1 σ = msg σ "theirEcdhPk" := by cases k <;> rfl
  unfold Exceptions
  rw [own,other,← shareEq,← who]
  rcases DHKnowledge.compromise valid remote localKey (eq.symm ▸ input) with pq | ⟨t,reveal⟩ | ⟨t,reveal⟩
  · exact Or.inl pq
  · cases h with
    | registration => exact Or.inr (Or.inl ⟨t,reveal⟩)
    | ephemeral h => exact Or.inr (Or.inr (Or.inr ⟨_,t,reveal⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t,reveal⟩))

end iMessagePQ3.SendingDH
