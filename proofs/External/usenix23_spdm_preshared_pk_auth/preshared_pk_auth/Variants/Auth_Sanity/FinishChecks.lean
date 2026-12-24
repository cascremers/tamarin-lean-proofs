import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.MacOrigins

namespace spdm_pk_auth.FinishChecks
set_option maxHeartbeats 1500000
open Tamarin.Semantics GroundExecution PeerCredentials SignedRecord HandshakeSecrets StatePhases TranscriptTerms MacOrigins
open TamarinDyLean.Transcript
open Transcripts (laws)
set_option maxRecDepth 8192

abbrev body (r : Nat) := arg ((args (send r))[0]!) 0
abbrev expected (r : Nat) := ((R[r]?.bind fun rule => rule.actions[if r = 18 then 14 else 10]?).bind fun a => a.args[if r = 18 then 0 else 1]?).getD (.pub "")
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

theorem receive18 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (accept : Execution.Fired T ex i R[18] σ) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[17] τ ∧
      cls ((body 17).inst τ) = cls ((expected 18).inst σ) ∧
      key τ "init" = key σ "init" ∧ values (send 17) τ = values (recv 18) σ := by
  have data := FinishedKeys.authenticatedResponse valid accept
  have ss := ResponderSecret.hidden valid adm accept
  have secure := (FinishedKeys.hidden data ss).1
  have keyCheck := ResponseSignatures.checked adm (accept.firingAt valid) R[18].actions[13] (List.getElem_mem ..)
    R[18].actions[13].args[0] R[18].actions[13].args[1] (by decide +kernel) (by decide +kernel) rfl
  have matched : cls (v σ "in_finished_key") = key σ "init" := keyCheck.symm
  have eqBody := ResponseSignatures.checked adm (accept.firingAt valid) R[18].actions[14] (List.getElem_mem ..)
    R[18].actions[14].args[0] R[18].actions[14].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K2_Transcript_HMAC") = cls ((expected 18).inst σ) := eqBody.symm
  have hidden : DHObservation.marked (view ex (cls (v σ "in_finished_key"))) = true := matched.symm ▸ secure
  have possibilities := received valid accept R[18].premises[2] (List.getElem_mem ..) (recv 18)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K2_Transcript_HMAC"])) rfl hidden
  rcases possibilities with h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.baseR τ) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact ⟨τ,k,lt,sent,((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm),((List.cons.inj (List.cons.inj eq).2).1.trans matched),eq⟩
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.authenticatedResponse valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)

theorem receive19 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (accept : Execution.Fired T ex i R[19] σ) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[18] τ ∧
      cls ((body 18).inst τ) = cls ((expected 19).inst σ) ∧
      key τ "resp" = key σ "resp" ∧ values (send 18) τ = values (recv 19) σ := by
  have data := FinishedKeys.authenticatedFinish valid accept
  have ss := InitiatorSecret.hidden valid adm accept
  have secure := (FinishedKeys.hidden data ss).2
  have keyCheck := ResponseSignatures.checked adm (accept.firingAt valid) R[19].actions[9] (List.getElem_mem ..)
    R[19].actions[9].args[0] R[19].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
  have matched : cls (v σ "in_finished_key") = key σ "resp" := keyCheck
  have eqBody := ResponseSignatures.checked adm (accept.firingAt valid) R[19].actions[10] (List.getElem_mem ..)
    R[19].actions[10].args[0] R[19].actions[10].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K1_Transcript_HMAC") = cls ((expected 19).inst σ) := eqBody
  have hidden : DHObservation.marked (view ex (cls (v σ "in_finished_key"))) = true := matched.symm ▸ secure
  have possibilities := received valid accept R[19].premises[2] (List.getElem_mem ..) (recv 19)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K1_Transcript_HMAC"])) rfl hidden
  rcases possibilities with h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 15).inst τ) = cls ((expected 19).inst σ) := ((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm)
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.authenticatedRequest valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact ⟨τ,k,lt,sent,((SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm),((List.cons.inj (List.cons.inj eq).2).1.trans matched),eq⟩

end spdm_pk_auth.FinishChecks
