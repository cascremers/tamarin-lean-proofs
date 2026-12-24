import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.FinishRecords

namespace spdm_pk_auth.FinishAgreement
open Tamarin.Semantics GroundExecution PeerCredentials SignedRecord HandshakeSecrets StatePhases FinishChecks
set_option maxRecDepth 8192
abbrev pkOf (σ : GSubst FV PV) (ltk : String) := cls (.app "pk" [fresh σ ltk])

theorem finish18 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ pk} (accept : Execution.Fired T ex i R[18] σ)
    (used : pkOf σ "ltkI" = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[17] τ ∧ pkOf τ "ltkI" = pk ∧
      pkOf τ "ltkR" = pkOf σ "ltkR" ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[17].actions[6].args[5].inst τ) = cls (R[18].actions[8].args[5].inst σ) := by
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive18 valid adm accept
  have session := FinishedKeys.secretsAgree (FinishedKeys.authenticatedRequest valid sent) (FinishedKeys.authenticatedResponse valid accept) (Or.inl keys)
  have transcript := FinishRecords.match18 valid accept sent whole mac
  have identityR := SignatureOccurrence.hash_injective (by decide +kernel) (parts (parts whole).2).1
  have identityI := SignatureOccurrence.hash_injective (by decide +kernel) (parts (parts (parts (parts whole).2).2).2).1
  exact ⟨τ,k,lt,sent,identityI.trans used,identityR,session,transcript⟩

theorem finish19 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ pk} (accept : Execution.Fired T ex i R[19] σ)
    (used : pkOf σ "ltkR" = pk) :
    ∃ τ k, k < i ∧ Execution.Fired T ex k R[18] τ ∧ pkOf τ "ltkR" = pk ∧
      pkOf τ "ltkI" = pkOf σ "ltkI" ∧
      cls (v τ "handshake_secret") = cls (v σ "handshake_secret") ∧
      cls (R[18].actions[7].args[5].inst τ) = cls (R[19].actions[5].args[5].inst σ) := by
  obtain ⟨τ,k,lt,sent,whole,keys,mac⟩ := receive19 valid adm accept
  have session := FinishedKeys.secretsAgree (FinishedKeys.authenticatedResponse valid sent) (FinishedKeys.authenticatedFinish valid accept) (Or.inr keys)
  have transcript := FinishRecords.match19 valid accept sent whole mac
  have identityR := SignatureOccurrence.hash_injective (by decide +kernel) (parts (parts whole).2).1
  have identityI := SignatureOccurrence.hash_injective (by decide +kernel) (parts (parts (parts whole).2).2).2
  exact ⟨τ,k,lt,sent,identityR.trans used,identityI,session,transcript⟩

end spdm_pk_auth.FinishAgreement
