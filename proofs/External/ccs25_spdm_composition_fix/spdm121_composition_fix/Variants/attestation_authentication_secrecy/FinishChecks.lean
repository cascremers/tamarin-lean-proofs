import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.FinishRecords
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.InitiatorSecrets
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.ResponderSecrets

namespace composition_spdm_fix.FinishChecks
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret FinishMacOrigins FinishRecords TamarinDyLean.Transcript
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev key (σ : GSubst FV PV) (side : String) := cls (v σ (side ++ "_finished_key"))
private def shapeModel : EquationModel FV PV Exposure.Bits :=
  ⟨fun _ => Exposure.clear,fun _ => Exposure.clear,fun f xs =>
    if f.text = "union" then fun _ => true else (Exposure.operation f).run xs⟩

private theorem shapeSound : shapeModel.Respects E := by
  intro e he σ
  change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
    | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
    | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
    | funext p; exact (Bool.xor_assoc ..).symm
    | funext p; exact Bool.xor_comm ..
    | funext p; exact Bool.xor_false ..
    | funext p; exact Bool.xor_self ..

theorem bagNePair (xs : List Message) (x y : Message) : cls (.app "union" xs) ≠ cls (.app "pair" [x,y]) := by
  intro eq
  have bit := congrFun (congrArg (shapeModel.onClass shapeSound) eq) []
  exact Bool.noConfusion (show true = false from bit)

theorem earlyDifferent32 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[42] σ) (sent : Execution.Fired T ex j R[32] τ) :
    cls ((body 32).inst τ) ≠ cls ((expected 42).inst σ) := by
  intro eq
  let early := Signatures.tail 2 (body 32)
  let finalBag := Signatures.tail 2 (expected 42)
  obtain ⟨ep,he,ρ,k,_,beginKE,same⟩ := origin valid sent R[32].premises[0] (List.getElem_mem ..) 14 "START_KE" rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  let start := R[30].conclusions[1].args[8]
  have atStart := Pattern.field_mem Transcripts.laws ρ beginKE.sorted start rfl (by decide +kernel) "Finish_Rsp" (.pub "NULL")
    (by decide +kernel) (by decide +kernel)
  have joined : Msg.cls E (start.inst ρ) = Msg.cls E (HandshakeHistory.stateIn 32 |>.inst τ) := Option.some.inj (FinishedKeys.column same 8)
  rw [joined] at atStart
  have keep := Pattern.carry_field Transcripts.laws τ sent.sorted (a := HandshakeHistory.stateIn 32) (b := early)
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) "Finish_Rsp" _ (by decide +kernel) atStart
  have eqBag : Msg.cls E (early.inst τ) = Msg.cls E (finalBag.inst σ) := (parts (parts eq).2).2
  rw [eqBag] at keep
  have prior := invariant Transcripts.laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
    (q := cls (R[42].actions[4].args[0].inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[42].actions[4] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := R[42].actions[4].args[0]) (b := finalBag) (by decide +kernel) σ accept.sorted prior
  have latest := Pattern.field_mem Transcripts.laws σ accept.sorted finalBag rfl (by decide +kernel) "Finish_Rsp" (getField finalBag "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  have clash := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) record keep latest
  exact TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "pair") (by decide +kernel) [v σ "version",.pub "NULL".toUTF8] (by decide : T.sig.hasSym "pair" 2 = true) clash

theorem earlyDifferent55 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[42] σ) (sent : Execution.Fired T ex j R[55] τ) :
    cls ((body 55).inst τ) ≠ cls ((expected 42).inst σ) := by
  intro eq
  let early := Signatures.tail 2 (body 55)
  let finalBag := Signatures.tail 2 (expected 42)
  obtain ⟨ep,he,ρ,k,_,beginKE,same⟩ := origin valid sent R[55].premises[0] (List.getElem_mem ..) 14 "START_KE" rfl
  change ep ∈ [(R[30],R[30].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  let start := R[30].conclusions[1].args[8]
  have atStart := Pattern.field_mem Transcripts.laws ρ beginKE.sorted start rfl (by decide +kernel) "Finish_Rsp" (.pub "NULL")
    (by decide +kernel) (by decide +kernel)
  have joined : Msg.cls E (start.inst ρ) = Msg.cls E (HandshakeHistory.stateIn 55 |>.inst τ) := Option.some.inj (FinishedKeys.column same 8)
  rw [joined] at atStart
  have keep := Pattern.carry_field Transcripts.laws τ sent.sorted (a := HandshakeHistory.stateIn 55) (b := early)
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) "Finish_Rsp" _ (by decide +kernel) atStart
  have eqBag : Msg.cls E (early.inst τ) = Msg.cls E (finalBag.inst σ) := (parts (parts eq).2).2
  rw [eqBag] at keep
  have prior := invariant Transcripts.laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
    (q := cls (R[42].actions[4].args[0].inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[42].actions[4] (List.getElem_mem ..))
  have record := Pattern.replace_sound Transcripts.laws (a := R[42].actions[4].args[0]) (b := finalBag) (by decide +kernel) σ accept.sorted prior
  have latest := Pattern.field_mem Transcripts.laws σ accept.sorted finalBag rfl (by decide +kernel) "Finish_Rsp" (getField finalBag "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  have clash := Pattern.field_eq Transcripts.laws (by decide : tags.Nodup) record keep latest
  exact TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "pair") (by decide +kernel) [v σ "version",.pub "NULL".toUTF8] (by decide : T.sig.hasSym "pair" 2 = true) clash

theorem receive42 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ owner ltk pk j} (accept : Execution.Fired T ex i R[42] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,cls ltk,pk]) j) (used : cls (v σ "somepkR") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[41] τ ∧
      cls ((body 41).inst τ) = cls ((expected 42).inst σ) ∧
      key τ "resp" = key σ "resp" ∧ values (send 41) τ = values (recv 42) σ := by
  obtain ⟨_,sec,pubEq⟩ := Credential.honestKey valid honest
  have major := waiting valid adm accept R[42].premises[0] (List.getElem_mem ..)
    rfl rfl rfl rfl rfl ltk sec (used.trans (pubEq.trans (Msg.cls_app "pk" [ltk]).symm))
  have data := FinishedKeys.data42 valid accept
  have secure := (FinishedKeys.hidden data (Or.inr major)).2
  have matched : cls (v σ "in_finished_key") = key σ "resp" := Signatures.eqEvent adm (accept.firingAt valid)
    R[42].actions[8] (List.getElem_mem ..) R[42].actions[8].args[0] R[42].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K1_Transcript_HMAC") = cls ((expected 42).inst σ) := Signatures.eqEvent adm (accept.firingAt valid)
    R[42].actions[9] (List.getElem_mem ..) R[42].actions[9].args[0] R[42].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
  have incoming : FinishedKeys.Hidden ex (cls (v σ "in_finished_key")) := by
    rw [matched]
    exact secure
  have possibilities := FinishMacOrigins.received valid accept R[42].premises[2] (List.getElem_mem ..) (recv 42)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K1_Transcript_HMAC"])) rfl incoming
  rcases possibilities with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 32).inst τ) = cls ((expected 42).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (earlyDifferent32 valid accept sent whole)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data40 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 41).inst τ) = cls ((expected 42).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact ⟨τ,k,lt,sent,whole,(List.cons.inj (List.cons.inj eq).2).1.trans matched,eq⟩
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data43 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 44).inst τ) = cls ((expected 42).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2.symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 47).inst τ) = cls ((expected 42).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 49).inst τ) = cls ((expected 42).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 51).inst τ) = cls ((expected 42).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 55).inst τ) = cls ((expected 42).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (earlyDifferent55 valid accept sent whole)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data57 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 58).inst τ) = cls ((expected 42).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2.symm)

end composition_spdm_fix.FinishChecks
