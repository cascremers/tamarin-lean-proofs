import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.HandshakeHistory
namespace composition_spdm_fix.ExchangeSecret
open Tamarin.Semantics GroundExecution Options DHKeys HandshakeHistory TamarinDyLean.Transcript
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {ex : Exe}

abbrev concealed (ex : Exe) (m : Message) := PskFinish.protectedValue ex (cls m) = true ∨
  DHObservation.marked (view (selected ex) (cls m)) = true

private theorem fromRecords {left right : Q} {hs : Message} (packetsI : FromI ex left)
    (packetsR : FromR ex right (cls hs)) (same : left = right) (shape : Record Transcripts.laws tags right) :
    concealed ex hs := by
  rcases packetsR with psk | ⟨κ,m,ds,startR,requestR,handshake⟩
  · exact Or.inl psk
  · obtain ⟨ρ,l,di,startI,requestI⟩ := packetsI
    rw [same] at requestI
    have packet := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) shape requestI requestR
    have linked : cls (share (fresh ρ "newPrivKey")) = cls (v κ "publicKey") :=
      (parts (parts (parts (parts packet).2).2).2).2
    apply Or.inr
    rw [← handshake]
    apply derived (fresh κ "respPrivKey") (v κ "publicKey")
    · rcases startR with h | h <;> exact observed (v := fr "respPrivKey") (slot := 4) h (by simp [DHKeys.sources]) rfl
    · rw [← linked]
      change DHObservation.power DHObservation.publicName (view (selected ex) (cls (fresh ρ "newPrivKey"))) = _
      apply congrArg (DHObservation.power DHObservation.publicName)
      rcases startI with h | h <;> exact observed (v := fr "newPrivKey") (slot := 2) h (by simp [DHKeys.sources]) rfl

theorem concealed44 (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ key} (fire : Execution.Fired T ex i R[44] σ) (sec : Credential.Protected ex.trace (cls key))
    (pubEq : cls (v σ "somepkI") = cls (.app "pk" [key])) : concealed ex (v σ "handshake_secret") := by
  let input := R[44].actions[5].args[0]
  have prior := invariant Transcripts.laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((fire.firingAt valid).action R[44].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := input) (b := acceptedBag 44 16) (by decide +kernel) σ fire.sorted prior
  obtain ⟨τ,j,_,_,sender⟩ := FinishSignatures.checked44 valid adm fire sec pubEq
  have remote := run44 valid fire
  rcases sender with ⟨sent,body⟩ | ⟨sent,body⟩
  · exact fromRecords (run43 valid sent) remote (parts (parts (parts body).2).2).1 record
  · exact fromRecords (run57 valid sent) remote (parts (parts (parts body).2).2).1 record

theorem concealed58 (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ key} (fire : Execution.Fired T ex i R[58] σ) (sec : Credential.Protected ex.trace (cls key))
    (pubEq : cls ((.app "pk" [fresh σ "ltkI"])) = cls (.app "pk" [key])) : concealed ex (v σ "handshake_secret") := by
  let input := R[58].actions[5].args[0]
  have prior := invariant Transcripts.laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (input.inst σ)) ⟨ex,valid,rfl⟩ ((fire.firingAt valid).action R[58].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := input) (b := acceptedBag 58 15) (by decide +kernel) σ fire.sorted prior
  obtain ⟨τ,j,_,_,sender⟩ := FinishSignatures.checked58 valid adm fire sec pubEq
  have remote := run58 valid fire
  rcases sender with ⟨sent,body⟩ | ⟨sent,body⟩
  · exact fromRecords (run43 valid sent) remote (parts (parts (parts body).2).2).1 record
  · exact fromRecords (run57 valid sent) remote (parts (parts (parts body).2).2).1 record

private theorem unknown (valid : ex.Valid T.sig T.protocolAndDeductionRules) {secret : Message} {u}
    (known : ex.trace.actionOccursAt (row "K" [cls secret]) u) (hidden : concealed ex secret) : False := by
  rcases hidden with psk | dh
  · exact Bool.noConfusion (psk.symm.trans (PskFinish.publicKnowledge valid known))
  · exact Bool.noConfusion (dh.symm.trans ((network valid known []).2))

theorem secret_major_resp_side.proof : composition_spdm_fix.secret_major_resp_side := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ pk _ secret _ someid _ key _ t n h ⟨u,known⟩
  obtain ⟨event,honest⟩ := h
  obtain ⟨ex,valid,rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row "Honest" [cls someid,cls key,cls pk]) n at honest
  obtain ⟨_,sec,pubEq⟩ := Credential.honestKey valid honest
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "SesssionMajorSecretRespAuth" [cls sid,cls tid,cls oidI,cls oidR,cls pk,cls secret]) event
  change ep ∈ [(R[44],R[44].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have peer : cls (v σ "somepkI") = cls pk := Option.some.inj (congrArg (fun f => f.args[4]?) eq)
  have ss : cls (v σ "handshake_secret") = cls secret := Option.some.inj (congrArg (fun f => f.args[5]?) eq)
  have hidden := concealed44 valid adm fire sec (peer.trans (pubEq.trans (Msg.cls_app "pk" [key]).symm))
  change ex.trace.actionOccursAt (row "K" [cls secret]) u at known
  rw [← ss] at known
  exact unknown valid (secret := v σ "handshake_secret") known hidden

#tamarin_check_axioms secret_major_resp_side.proof

theorem secret_major_resp_sidePK.proof : composition_spdm_fix.secret_major_resp_sidePK := by
  intro tr adm θ _ sid _ tid _ oidI _ oidR _ pk _ secret _ t event ⟨u,known⟩
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,_,eq⟩ := Execution.fired_of_action valid
    (f := row "SesssionMajorSecretRespPK" [cls sid,cls tid,cls oidI,cls oidR,cls pk,cls secret]) event
  change ep ∈ [(R[58],R[58].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨key,sec,pkEq⟩ := Credential.sharedInitiator valid fire R[58].premises[1] (List.getElem_mem ..) rfl
  have hidden := concealed58 valid adm fire sec pkEq
  have ss : cls (v σ "handshake_secret") = cls secret := Option.some.inj (congrArg (fun f => f.args[5]?) eq)
  change ex.trace.actionOccursAt (row "K" [cls secret]) u at known
  rw [← ss] at known
  exact unknown valid (secret := v σ "handshake_secret") known hidden

#tamarin_check_axioms secret_major_resp_sidePK.proof
end composition_spdm_fix.ExchangeSecret
