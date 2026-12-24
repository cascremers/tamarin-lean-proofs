import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.HandshakeHistory

namespace spdm_kex.ResponderSecret
open Tamarin.Semantics GroundExecution TamarinDyLean.Transcript Certificates SignedRecord StatePhases HandshakeSecrets
open RootProtection (T E cls)
open Transcripts (laws)
open PeerCredentials (row)

theorem keyProtected {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ oid ltk pk} (accept : Execution.Fired T ex i R[28] σ) (honest : ex.trace.actionOccursAt (row "Honest" [oid,ltk,pk]) j)
    (used : cls (v σ "somepkI") = pk) : Protected ex (v σ "handshake_secret") := by
  obtain ⟨n,secret,key⟩ := PeerCredentials.honestKey adm.1 honest
  rw [secret] at honest
  obtain ⟨τ,k,_,sent,_,signed⟩ := FinishSignatures.authenticated valid adm accept honest key used
  have same : cls (FinishSignatures.initiatorBag.inst τ) = cls (FinishSignatures.responderBag.inst σ) :=
    (parts (parts (parts signed).2).2).1
  obtain ⟨ρ,l,startI,requestI⟩ := HandshakeHistory.signedRequest valid sent
  obtain ⟨κ,m,startR,requestR,handshake⟩ := HandshakeHistory.acceptedRequest valid accept
  rw [same] at requestI
  let input := R[28].actions[5].args[0]
  have prior := invariant laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[28].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound laws (a := input) (b := FinishSignatures.responderBag) (by decide +kernel)
    σ accept.sorted prior
  have packet := Pattern.field_eq laws (by decide : tags.Nodup) record requestI requestR
  have linked : cls (share (fresh ρ "newPrivKey")) = cls (v κ "publicKey") :=
    (parts (parts (parts (parts packet).2).2).2).2
  unfold Protected
  rw [← handshake]
  apply derived (x := fresh κ "respPrivKey") (y := v κ "publicKey")
  · exact observed startR _ (Or.inr ⟨rfl,rfl⟩)
  · rw [← linked]
    change DHObservation.power DHObservation.publicName (view ex (cls (fresh ρ "newPrivKey"))) = _
    rw [observed startI _ (Or.inl ⟨rfl,rfl⟩)]

end spdm_kex.ResponderSecret
