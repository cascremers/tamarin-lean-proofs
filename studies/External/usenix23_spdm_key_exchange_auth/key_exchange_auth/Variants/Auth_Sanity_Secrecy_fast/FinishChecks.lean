import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.MacOrigins

namespace spdm_kex.FinishChecks
set_option maxHeartbeats 1500000
open Tamarin.Semantics GroundExecution Certificates SignedRecord HandshakeSecrets StatePhases TranscriptTerms MacOrigins
open RootProtection (T E cls)
open PeerCredentials (row)
open TamarinDyLean.Transcript
open Transcripts (laws)
set_option maxRecDepth 8192

abbrev body (r : Nat) := arg ((args (send r))[0]!) 0
abbrev expected (r : Nat) := ((R[r]?.bind fun rule => rule.actions[if r = 20 then 9 else if r = 28 then 13 else 8]?).bind fun a => a.args[if r = 28 then 0 else 1]?).getD (.pub "")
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

theorem earlyDifferent {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[20] σ) (sent : Execution.Fired T ex j R[16] τ) :
    cls ((body 16).inst τ) ≠ cls ((expected 20).inst σ) := by
  intro eq
  let early := tail 2 (body 16)
  let finalBag := tail 2 (expected 20)
  obtain ⟨ep,he,ρ,k,_,beginKE,same⟩ := origin valid sent R[16].premises[0] (List.getElem_mem ..) 14 "START_KE" rfl
  change ep ∈ [(R[14],R[14].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  let start := R[14].conclusions[1].args[8]
  have atStart := Pattern.field_mem laws ρ beginKE.sorted start rfl (by decide +kernel) "Finish_Rsp" (.pub "NULL")
    (by decide +kernel) (by decide +kernel)
  have joined : Msg.cls E (start.inst ρ) = Msg.cls E (HandshakeHistory.stateIn 16 |>.inst τ) := Option.some.inj (col same 8)
  rw [joined] at atStart
  have keep := Pattern.carry_field laws τ sent.sorted (a := HandshakeHistory.stateIn 16) (b := early)
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) "Finish_Rsp" _ (by decide +kernel) atStart
  have eqBag : Msg.cls E (early.inst τ) = Msg.cls E (finalBag.inst σ) := (parts (parts eq).2).2
  rw [eqBag] at keep
  have prior := invariant laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
    (q := cls (R[20].actions[4].args[0].inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[20].actions[4] (List.getElem_mem ..))
  have record := Pattern.replace_sound laws (a := R[20].actions[4].args[0]) (b := finalBag) (by decide +kernel) σ accept.sorted prior
  have latest := Pattern.field_mem laws σ accept.sorted finalBag rfl (by decide +kernel) "Finish_Rsp" (item finalBag "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  have clash := Pattern.field_eq laws (by decide : tags.Nodup) record keep latest
  exact TamarinDyLean.public_ne_free_app laws.ok (by decide) _ (f := "pair") (by decide +kernel) [v σ "version",.pub "NULL".toUTF8] (by decide : T.sig.hasSym "pair" 2 = true) clash

theorem receive20 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[20] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,ltk,pk]) j) (used : cls (v σ "somepkR") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[19] τ ∧
      cls ((body 19).inst τ) = cls ((expected 20).inst σ) ∧
      key τ "resp" = key σ "resp" ∧ values (send 19) τ = values (recv 20) σ := by
  have data := FinishedKeys.finish valid accept
  obtain ⟨ψ,l,_,start,pkEq,hsEq⟩ := InitiatorSecret.finish valid accept
  have ss := InitiatorSecret.keyProtected valid adm start honest (pkEq.trans used)
  unfold Protected at ss
  rw [hsEq] at ss
  have secure := (FinishedKeys.hidden data ss).2
  have keyCheck := ResponseSignatures.checked adm (accept.firingAt valid) R[20].actions[8] (List.getElem_mem ..)
    R[20].actions[8].args[0] R[20].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl
  have matched : cls (v σ "in_finished_key") = key σ "resp" := keyCheck
  have eqBody := ResponseSignatures.checked adm (accept.firingAt valid) R[20].actions[9] (List.getElem_mem ..)
    R[20].actions[9].args[0] R[20].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K1_Transcript_HMAC") = cls ((expected 20).inst σ) := eqBody
  have hidden : DHObservation.marked (view ex (cls (v σ "in_finished_key"))) = true := matched.symm ▸ secure
  have possibilities := received valid accept R[20].premises[2] (List.getElem_mem ..) (recv 20)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K1_Transcript_HMAC"])) rfl hidden
  rcases possibilities with h | h | h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (earlyDifferent valid accept sent ((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.finishRequest valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact ⟨τ,k,lt,sent,((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm),((List.cons.inj (List.cons.inj eq).2).1.trans matched),eq⟩
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.authenticatedRequest valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 28).inst τ) = cls ((expected 20).inst σ) := ((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm)
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2.symm)

theorem receive28 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[28] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,ltk,pk]) j) (used : cls (v σ "somepkI") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[27] τ ∧
      cls ((body 27).inst τ) = cls ((expected 28).inst σ) ∧
      key τ "init" = key σ "init" ∧ values (send 27) τ = values (recv 28) σ := by
  have data := FinishedKeys.authenticatedResponse valid accept
  have ss := ResponderSecret.keyProtected valid adm accept honest used
  have secure := (FinishedKeys.hidden data ss).1
  have keyCheck := ResponseSignatures.checked adm (accept.firingAt valid) R[28].actions[12] (List.getElem_mem ..)
    R[28].actions[12].args[0] R[28].actions[12].args[1] (by decide +kernel) (by decide +kernel) rfl
  have matched : cls (v σ "in_finished_key") = key σ "init" := keyCheck.symm
  have eqBody := ResponseSignatures.checked adm (accept.firingAt valid) R[28].actions[13] (List.getElem_mem ..)
    R[28].actions[13].args[0] R[28].actions[13].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K2_Transcript_HMAC") = cls ((expected 28).inst σ) := eqBody.symm
  have hidden : DHObservation.marked (view ex (cls (v σ "in_finished_key"))) = true := matched.symm ▸ secure
  have possibilities := received valid accept R[28].premises[2] (List.getElem_mem ..) (recv 28)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K2_Transcript_HMAC"])) rfl hidden
  rcases possibilities with h | h | h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.baseR τ) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 18).inst τ) = cls ((expected 28).inst σ) := ((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm)
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.response valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact ⟨τ,k,lt,sent,((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm),((List.cons.inj (List.cons.inj eq).2).1.trans matched),eq⟩
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.authenticatedResponse valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)

theorem receive29 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[29] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,ltk,pk]) j) (used : cls (v σ "somepkR") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[28] τ ∧
      cls ((body 28).inst τ) = cls ((expected 29).inst σ) ∧
      key τ "resp" = key σ "resp" ∧ values (send 28) τ = values (recv 29) σ := by
  have data := FinishedKeys.authenticatedFinish valid accept
  obtain ⟨ψ,l,_,start,pkEq,hsEq⟩ := InitiatorSecret.authenticatedFinish valid accept
  have ss := InitiatorSecret.keyProtected valid adm start honest (pkEq.trans used)
  unfold Protected at ss
  rw [hsEq] at ss
  have secure := (FinishedKeys.hidden data ss).2
  have keyCheck := ResponseSignatures.checked adm (accept.firingAt valid) R[29].actions[7] (List.getElem_mem ..)
    R[29].actions[7].args[0] R[29].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  have matched : cls (v σ "in_finished_key") = key σ "resp" := keyCheck
  have eqBody := ResponseSignatures.checked adm (accept.firingAt valid) R[29].actions[8] (List.getElem_mem ..)
    R[29].actions[8].args[0] R[29].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K1_Transcript_HMAC") = cls ((expected 29).inst σ) := eqBody
  have hidden : DHObservation.marked (view ex (cls (v σ "in_finished_key"))) = true := matched.symm ▸ secure
  have possibilities := received valid accept R[29].premises[2] (List.getElem_mem ..) (recv 29)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K1_Transcript_HMAC"])) rfl hidden
  rcases possibilities with h | h | h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 16).inst τ) = cls ((expected 29).inst σ) := ((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm)
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.finishRequest valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 19).inst τ) = cls ((expected 29).inst σ) := ((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm)
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.authenticatedRequest valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact ⟨τ,k,lt,sent,((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm),((List.cons.inj (List.cons.inj eq).2).1.trans matched),eq⟩

end spdm_kex.FinishChecks
