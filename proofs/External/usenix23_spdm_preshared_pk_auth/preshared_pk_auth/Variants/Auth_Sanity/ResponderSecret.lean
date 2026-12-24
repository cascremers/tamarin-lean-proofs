import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.HandshakeHistory

namespace spdm_pk_auth.ResponderSecret
open Tamarin.Semantics GroundExecution TamarinDyLean.Transcript PeerCredentials SignedRecord StatePhases HandshakeSecrets
open Transcripts (laws)

theorem keyProtected {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ oid ltk pk} (accept : Execution.Fired T ex i R[18] σ) (honest : ex.trace.actionOccursAt (row "Honest" [oid,ltk,pk]) j)
    (used : cls (.app "pk" [fresh σ "ltkI"]) = pk) : Protected ex (v σ "handshake_secret") := by
  obtain ⟨n,secret,key⟩ := PeerCredentials.honestKey adm.1 honest
  rw [secret] at honest
  obtain ⟨τ,k,_,sent,_,signed⟩ := FinishSignatures.authenticated valid adm accept honest key used
  have same : cls (FinishSignatures.initiatorBag.inst τ) = cls (FinishSignatures.responderBag.inst σ) :=
    (parts (parts (parts signed).2).2).1
  obtain ⟨ρ,l,startI,requestI⟩ := HandshakeHistory.signedRequest valid sent
  obtain ⟨κ,m,startR,requestR,handshake⟩ := HandshakeHistory.acceptedRequest valid accept
  rw [same] at requestI
  let input := R[18].actions[5].args[0]
  have prior := invariant laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[18].actions[5] (List.getElem_mem ..))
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


theorem hidden {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (fire : Execution.Fired T ex i R[18] σ) :
    Protected ex (v σ "handshake_secret") := by
  obtain ⟨ep,hm,ρ,t,_,prior,eq⟩ := (fire.firingAt valid).origin R[18].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at hm
  obtain rfl := List.mem_singleton.mp hm
  have publicEq : cls (.app "pk" [fresh ρ "ltk1"]) = cls (.app "pk" [fresh σ "ltkI"]) :=
    Option.some.inj (col eq 2)
  have honest := prior.action R[3].actions[4] (List.getElem_mem ..)
  exact keyProtected valid adm fire (oid := cls (fresh ρ "oid1")) (ltk := cls (fresh ρ "ltk1"))
    (j := t) honest publicEq.symm

end spdm_pk_auth.ResponderSecret
