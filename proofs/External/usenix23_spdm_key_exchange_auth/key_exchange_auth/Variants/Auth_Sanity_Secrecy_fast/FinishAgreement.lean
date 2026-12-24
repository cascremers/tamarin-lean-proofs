import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.FinishRecords
import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.CredentialDigests

namespace spdm_kex.FinishAgreement
open Tamarin.Semantics GroundExecution Certificates SignedRecord HandshakeSecrets StatePhases FinishChecks
open RootProtection (T E cls)
open PeerCredentials (row)
set_option maxRecDepth 8192
abbrev pkOf (σ : GSubst FV PV) (ltk : String) := cls (.app "pk" [fresh σ ltk])

theorem finish20 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[20] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,ltk,pk]) j) (used : cls (v σ "somepkR") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[19] τ ∧ pkOf τ "ltkR" = pk ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[19].actions[6].args[4].inst τ) = cls (R[20].actions[6].args[5].inst σ) := by
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive20 valid adm accept honest used
  have session := FinishedKeys.secretsAgree (FinishedKeys.response valid sent) (FinishedKeys.finish valid accept) (Or.inr keys)
  have transcript := FinishRecords.match20 valid accept sent whole mac
  have initBound := CredentialDigests.init valid accept R[20].premises[0] (List.getElem_mem ..) rfl
  have digestR := (parts (parts whole).2).1
  have identityR := CredentialDigests.certMatches valid sent R[19].premises[1] (List.getElem_mem ..) rfl initBound
    (c := v τ "certR") digestR.symm rfl
  exact ⟨τ,k,lt,sent,identityR.symm.trans used,session,transcript⟩

theorem finish28 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[28] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,ltk,pk]) j) (used : cls (v σ "somepkI") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[27] τ ∧ pkOf τ "ltkI" = pk ∧
      cls (v τ "somepkR") = pkOf σ "ltkR" ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[27].actions[6].args[5].inst τ) = cls (R[28].actions[9].args[5].inst σ) := by
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive28 valid adm accept honest used
  have session := FinishedKeys.secretsAgree (FinishedKeys.authenticatedRequest valid sent) (FinishedKeys.authenticatedResponse valid accept) (Or.inl keys)
  have transcript := FinishRecords.match28 valid accept sent whole mac
  have initBound := CredentialDigests.init valid sent R[27].premises[0] (List.getElem_mem ..) rfl
  have digestR := (parts (parts whole).2).1
  have identityR := CredentialDigests.certMatches valid accept R[28].premises[1] (List.getElem_mem ..) rfl initBound
    (c := v σ "certR") digestR rfl
  have respBound := CredentialDigests.responder valid adm accept
  have digestI := (parts (parts (parts (parts whole).2).2).2).1
  have identityI := CredentialDigests.certMatches valid sent R[27].premises[1] (List.getElem_mem ..) rfl respBound
    (c := v τ "certI") digestI.symm rfl
  exact ⟨τ,k,lt,sent,identityI.symm.trans used,identityR,session,transcript⟩

theorem finish29 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i j σ owner ltk pk} (accept : Execution.Fired T ex i R[29] σ)
    (honest : ex.trace.actionOccursAt (row "Honest" [owner,ltk,pk]) j) (used : cls (v σ "somepkR") = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[28] τ ∧ pkOf τ "ltkR" = pk ∧
      cls (v τ "somepkI") = pkOf σ "ltkI" ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[28].actions[8].args[5].inst τ) = cls (R[29].actions[5].args[5].inst σ) := by
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive29 valid adm accept honest used
  have session := FinishedKeys.secretsAgree (FinishedKeys.authenticatedResponse valid sent) (FinishedKeys.authenticatedFinish valid accept) (Or.inr keys)
  have transcript := FinishRecords.match29 valid accept sent whole mac
  have initBound := CredentialDigests.init valid accept R[29].premises[0] (List.getElem_mem ..) rfl
  have digestR := (parts (parts whole).2).1
  have identityR := CredentialDigests.certMatches valid sent R[28].premises[1] (List.getElem_mem ..) rfl initBound
    (c := v τ "certR") digestR.symm rfl
  have respBound := CredentialDigests.responder valid adm sent
  have digestI := (parts (parts (parts whole).2).2).2
  have identityI := CredentialDigests.certMatches valid accept R[29].premises[1] (List.getElem_mem ..) rfl respBound
    (c := v σ "certI") digestI rfl
  exact ⟨τ,k,lt,sent,identityR.symm.trans used,identityI,session,transcript⟩

end spdm_kex.FinishAgreement
