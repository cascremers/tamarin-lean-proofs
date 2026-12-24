import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.PskFinishKeys
import TamarinDyLean.ProtocolProofs.TranscriptPattern

namespace composition_spdm_fix.PskFinish
open Tamarin.Semantics GroundExecution PskProtection TamarinDyLean.Transcript
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {ex : Exe}

abbrev atArg (t : TheoryTerm) (i : Nat) := (args t)[i]?.getD (.pub "")
private abbrev sent := atArg (send 51) 0
private abbrev recv := R[52].premises[2].args[0]
private abbrev msg := atArg recv 0
private abbrev signedRecord := atArg (atArg (atArg (atArg sent 1) 1) 0) 0
private abbrev checkedRecord := R[52].actions[12].args[0]
private abbrev item (t : TheoryTerm) := ((Pattern.read t).fields.lookup "PSK_Finish").getD (.pub "")

/-- Equal encrypted Finish messages carry the same version and MAC. The MAC
binds the transcript with a placeholder, which both roles replace by that message. -/
private theorem record (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i j σ τ} (accept : Execution.Fired T ex i R[52] σ) (sender : Execution.Fired T ex j R[51] τ)
    (same : cls (sent.inst τ) = cls (msg.inst σ)) :
    cls (R[51].actions[5].args[3].inst τ) = cls (R[52].actions[7].args[3].inst σ) := by
  let a := atArg signedRecord 1
  let b := R[51].actions[5].args[3]
  let c := atArg checkedRecord 1
  let d := R[52].actions[7].args[3]
  have verified := Signatures.eqEvent adm (accept.firingAt valid) R[52].actions[12] (List.getElem_mem ..)
    checkedRecord R[52].actions[12].args[1] (by decide +kernel) (by decide +kernel) rfl
  have data := parts (parts same).2
  have versionEq : cls (v τ "version") = cls (v σ "version") := data.1
  have hashEq : cls (.app "h" [signedRecord.inst τ]) = cls (.app "h" [v σ "K2_Transcript_HMAC"]) :=
    (macParts data.2).1
  have whole := (SignatureOccurrence.hash_injective (by decide +kernel) hashEq).trans verified.symm
  have bags : cls (a.inst τ) = cls (c.inst σ) := (parts whole).2
  have header : cls ((item a).inst τ) = cls ((item c).inst σ) := Msg.cls_eq_iff.mpr
    (EqE.cong "pair" [lit "PSK_Finish"] [] (EqE.cong "pair" [] [lit "NULL"] (Msg.cls_eq_iff.mp versionEq)))
  exact Pattern.edit_congr Transcripts.laws sender.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "PSK_Finish") (x := item a) (y := item b) (u := item c) (v := item d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags header same

private theorem agrees (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (accept : Execution.Fired T ex i R[52] σ) :
    ∃ τ j, j < i ∧ Execution.Fired T ex j R[51] τ ∧ cls (hs τ) = cls (hs σ) ∧
      cls (R[51].actions[5].args[3].inst τ) = cls (R[52].actions[7].args[3].inst σ) := by
  obtain ⟨_,secured,x,xEq⟩ := responderKeys valid adm accept
  obtain ⟨_,τ,j,lt,sender,aa⟩ := received valid accept R[52].premises[2] (List.getElem_mem ..) recv
    (by decide +kernel) (by decide +kernel) (Or.inl rfl) rfl secured
  obtain ⟨_,_,y,yEq⟩ := initiatorKeys valid adm sender
  have keys : cls (directional τ) = cls (directional σ) := (List.cons.inj (List.cons.inj aa).2).1
  exact ⟨τ,j,lt,sender,(kdfParts (yEq.symm.trans (keys.trans xEq))).1,
    record adm valid accept sender (List.cons.inj aa).1⟩

private theorem noResponse (adm : T.IsAdmissibleTrace ex.trace) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (fire : Execution.Fired T ex i R[53] σ) : False := by
  have secret := protectedFinish valid adm fire
  have src := received valid fire R[53].premises[3] (List.getElem_mem ..) R[53].premises[3].args[0]
    (by decide +kernel) (by decide +kernel) (Or.inr rfl) rfl secret
  exact (by decide : "PSK_Finish_Rsp" ≠ "PSK_Finish") src.1

theorem mutual_authenticationPSK.proof : composition_spdm_fix.mutual_authenticationPSK := by
  intro tr adm θ _ sid _ tid _ secret _ transcript _ role _ t commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,fire,rfl,same⟩ := Execution.fired_of_action valid
    (f := Options.row "CommitMutAuthPSK" [cls sid,cls tid,cls secret,cls transcript,cls role]) commit
  change ep ∈ [(R[52],R[52].actions[7]),(R[53],R[53].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨τ,j,lt,sender,ss,bag⟩ := agrees adm valid fire
    have roleEq : cls (lit "Resp") = cls role := Option.some.inj (congrArg (fun f => f.args[4]?) same)
    have secretEq := ss.trans (show cls (hs σ) = cls secret from Option.some.inj (congrArg (fun f => f.args[2]?) same))
    have recEq := bag.trans (show cls (R[52].actions[7].args[3].inst σ) = cls transcript from Option.some.inj (congrArg (fun f => f.args[3]?) same))
    let prior := sender.firingAt valid
    have act := prior.action R[51].actions[5] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (Options.row "RunningMutAuthPSK" [cls (fresh τ "sid"),cls (fresh τ "tid"),
      cls (hs τ),cls (R[51].actions[5].args[3].inst τ),cls (lit "Init")]) _ at act
    rw [secretEq,recEq] at act
    have built (n : String) : (fresh τ n).Built T.sig := by
      obtain ⟨k,h⟩ := sender.sorted ⟨n,.fresh⟩
      change fresh τ n = .fresh k at h
      exact h ▸ (Value.fresh k).built
    refine ⟨fresh τ "sid",built _,fresh τ "tid",built _,lit "Init",(Value.pub "Init").built,
      ((j+1 : Nat) : Rat),?_,?_,act⟩
    · change ((j+1 : Nat) : Rat) < ((i+1 : Nat) : Rat)
      exact_mod_cast Nat.add_lt_add_right lt 1
    · intro eq
      have clash : cls (lit "Resp") = cls (lit "Init") := roleEq.trans (Msg.cls_eq_iff.mpr eq)
      exact (by decide : lit "Resp" ≠ lit "Init") (TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl clash)
  · exact (noResponse adm valid fire).elim

#tamarin_check_axioms mutual_authenticationPSK.proof

theorem mutual_authentication_weakPSK.proof : composition_spdm_fix.mutual_authentication_weakPSK := by
  intro tr adm θ sorted sid hs tid ht secret hk transcript hx role hr t commit
  obtain ⟨s,bs,d,bd,r,br,u,lt,_,act⟩ := mutual_authenticationPSK.proof tr adm θ sorted
    sid hs tid ht secret hk transcript hx role hr t commit
  exact ⟨s,bs,d,bd,r,br,u,lt,act⟩

#tamarin_check_axioms mutual_authentication_weakPSK.proof
end composition_spdm_fix.PskFinish
