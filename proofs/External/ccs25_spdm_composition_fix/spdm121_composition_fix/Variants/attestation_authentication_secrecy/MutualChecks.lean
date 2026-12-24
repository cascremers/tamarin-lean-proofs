import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.FinishChecks
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.CredentialDigests

namespace composition_spdm_fix.FinishChecks
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret FinishMacOrigins FinishRecords
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem receive44 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (accept : Execution.Fired T ex i R[44] σ)
    (secret : FinishedKeys.Hidden ex (cls (v σ "handshake_secret"))) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[43] τ ∧
      cls ((body 43).inst τ) = cls ((expected 44).inst σ) ∧
      key τ "init" = key σ "init" ∧ values (send 43) τ = values (recv 44) σ := by
  have data := FinishedKeys.data44 valid accept
  have secure := (FinishedKeys.hidden data secret).1
  have matched : cls (v σ "in_finished_key") = key σ "init" := Eq.symm <| Signatures.eqEvent adm (accept.firingAt valid) R[44].actions[14] (List.getElem_mem ..) R[44].actions[14].args[0] R[44].actions[14].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K2_Transcript_HMAC") = cls ((expected 44).inst σ) := Eq.symm <| Signatures.eqEvent adm (accept.firingAt valid) R[44].actions[15] (List.getElem_mem ..) R[44].actions[15].args[0] R[44].actions[15].args[1] (by decide +kernel) (by decide +kernel) rfl
  have incoming : FinishedKeys.Hidden ex (cls (v σ "in_finished_key")) := by
    rw [matched]
    exact secure
  have possibilities := FinishMacOrigins.received valid accept R[44].premises[2] (List.getElem_mem ..) (recv 44)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K2_Transcript_HMAC"])) rfl incoming
  rcases possibilities with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 32).inst τ) = cls ((expected 44).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 40).inst τ) = cls ((expected 44).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.data41 valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 43).inst τ) = cls ((expected 44).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact ⟨τ,k,lt,sent,whole,(List.cons.inj (List.cons.inj eq).2).1.trans matched,eq⟩
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.data44 valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 47).inst τ) = cls ((expected 44).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 49).inst τ) = cls ((expected 44).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 51).inst τ) = cls ((expected 44).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 55).inst τ) = cls ((expected 44).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 57).inst τ) = cls ((expected 44).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (CredentialDigests.certHashNePk valid accept R[44].premises[1] (List.getElem_mem ..) rfl (c := v σ "certR") (x := fresh τ "ltkR") rfl (parts (parts whole).2).1.symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.data58 valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)

theorem receive45 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (accept : Execution.Fired T ex i R[45] σ)
    (secret : FinishedKeys.Hidden ex (cls (v σ "handshake_secret"))) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[44] τ ∧
      cls ((body 44).inst τ) = cls ((expected 45).inst σ) ∧
      key τ "resp" = key σ "resp" ∧ values (send 44) τ = values (recv 45) σ := by
  have data := FinishedKeys.data45 valid accept
  have secure := (FinishedKeys.hidden data secret).2
  have matched : cls (v σ "in_finished_key") = key σ "resp" := Signatures.eqEvent adm (accept.firingAt valid) R[45].actions[8] (List.getElem_mem ..) R[45].actions[8].args[0] R[45].actions[8].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K1_Transcript_HMAC") = cls ((expected 45).inst σ) := Signatures.eqEvent adm (accept.firingAt valid) R[45].actions[9] (List.getElem_mem ..) R[45].actions[9].args[0] R[45].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
  have incoming : FinishedKeys.Hidden ex (cls (v σ "in_finished_key")) := by
    rw [matched]
    exact secure
  have possibilities := FinishMacOrigins.received valid accept R[45].premises[2] (List.getElem_mem ..) (recv 45)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K1_Transcript_HMAC"])) rfl incoming
  rcases possibilities with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 32).inst τ) = cls ((expected 45).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data40 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 41).inst τ) = cls ((expected 45).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data43 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 44).inst τ) = cls ((expected 45).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact ⟨τ,k,lt,sent,whole,(List.cons.inj (List.cons.inj eq).2).1.trans matched,eq⟩
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 47).inst τ) = cls ((expected 45).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 49).inst τ) = cls ((expected 45).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 51).inst τ) = cls ((expected 45).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 55).inst τ) = cls ((expected 45).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data57 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 58).inst τ) = cls ((expected 45).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (CredentialDigests.certHashNePk valid accept R[45].premises[1] (List.getElem_mem ..) rfl (c := v σ "certI") (x := fresh τ "ltkI") rfl (parts (parts (parts whole).2).2).2.symm)

theorem receive58 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (accept : Execution.Fired T ex i R[58] σ)
    (secret : FinishedKeys.Hidden ex (cls (v σ "handshake_secret"))) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[57] τ ∧
      cls ((body 57).inst τ) = cls ((expected 58).inst σ) ∧
      key τ "init" = key σ "init" ∧ values (send 57) τ = values (recv 58) σ := by
  have data := FinishedKeys.data58 valid accept
  have secure := (FinishedKeys.hidden data secret).1
  have matched : cls (v σ "in_finished_key") = key σ "init" := Eq.symm <| Signatures.eqEvent adm (accept.firingAt valid) R[58].actions[13] (List.getElem_mem ..) R[58].actions[13].args[0] R[58].actions[13].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K2_Transcript_HMAC") = cls ((expected 58).inst σ) := Eq.symm <| Signatures.eqEvent adm (accept.firingAt valid) R[58].actions[14] (List.getElem_mem ..) R[58].actions[14].args[0] R[58].actions[14].args[1] (by decide +kernel) (by decide +kernel) rfl
  have incoming : FinishedKeys.Hidden ex (cls (v σ "in_finished_key")) := by
    rw [matched]
    exact secure
  have possibilities := FinishMacOrigins.received valid accept R[58].premises[2] (List.getElem_mem ..) (recv 58)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K2_Transcript_HMAC"])) rfl incoming
  rcases possibilities with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 32).inst τ) = cls ((expected 58).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 40).inst τ) = cls ((expected 58).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.data41 valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 43).inst τ) = cls ((expected 58).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (CredentialDigests.certHashNePk valid sent R[43].premises[1] (List.getElem_mem ..) rfl (c := v τ "certI") (x := fresh σ "ltkI") rfl (parts (parts (parts (parts whole).2).2).2).1)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.data44 valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 47).inst τ) = cls ((expected 58).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 49).inst τ) = cls ((expected 58).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 51).inst τ) = cls ((expected 58).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 55).inst τ) = cls ((expected 58).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 57).inst τ) = cls ((expected 58).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact ⟨τ,k,lt,sent,whole,(List.cons.inj (List.cons.inj eq).2).1.trans matched,eq⟩
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer data (FinishedKeys.data58 valid sent) ((List.cons.inj (List.cons.inj eq).2).1.trans matched).symm)

theorem receive59 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (accept : Execution.Fired T ex i R[59] σ)
    (secret : FinishedKeys.Hidden ex (cls (v σ "handshake_secret"))) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[58] τ ∧
      cls ((body 58).inst τ) = cls ((expected 59).inst σ) ∧
      key τ "resp" = key σ "resp" ∧ values (send 58) τ = values (recv 59) σ := by
  have data := FinishedKeys.data59 valid accept
  have secure := (FinishedKeys.hidden data secret).2
  have matched : cls (v σ "in_finished_key") = key σ "resp" := Signatures.eqEvent adm (accept.firingAt valid) R[59].actions[9] (List.getElem_mem ..) R[59].actions[9].args[0] R[59].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
  have norm : cls (v σ "K1_Transcript_HMAC") = cls ((expected 59).inst σ) := Signatures.eqEvent adm (accept.firingAt valid) R[59].actions[10] (List.getElem_mem ..) R[59].actions[10].args[0] R[59].actions[10].args[1] (by decide +kernel) (by decide +kernel) rfl
  have incoming : FinishedKeys.Hidden ex (cls (v σ "in_finished_key")) := by
    rw [matched]
    exact secure
  have possibilities := FinishMacOrigins.received valid accept R[59].premises[2] (List.getElem_mem ..) (recv 59)
    (List.mem_singleton_self _) (by decide +kernel) (data := cls (.app "h" [v σ "K1_Transcript_HMAC"])) rfl incoming
  rcases possibilities with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 32).inst τ) = cls ((expected 59).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data40 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 41).inst τ) = cls ((expected 59).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data43 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 44).inst τ) = cls ((expected 59).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (CredentialDigests.certHashNePk valid sent R[44].premises[1] (List.getElem_mem ..) rfl (c := v τ "certR") (x := fresh σ "ltkR") rfl (parts (parts whole).2).1)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 47).inst τ) = cls ((expected 59).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 49).inst τ) = cls ((expected 59).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 51).inst τ) = cls ((expected 59).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts whole).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 55).inst τ) = cls ((expected 59).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact False.elim (bagNePair _ _ _ (parts (parts whole).2).2)
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    exact False.elim (FinishedKeys.directionsDiffer (FinishedKeys.data57 valid sent) data ((List.cons.inj (List.cons.inj eq).2).1.trans matched))
  · obtain ⟨τ,k,lt,sent,eq⟩ := h
    have whole : cls ((body 58).inst τ) = cls ((expected 59).inst σ) := (SignatureOccurrence.hash_injective (by decide +kernel) (List.cons.inj eq).1).trans norm
    exact ⟨τ,k,lt,sent,whole,(List.cons.inj (List.cons.inj eq).2).1.trans matched,eq⟩

end composition_spdm_fix.FinishChecks
