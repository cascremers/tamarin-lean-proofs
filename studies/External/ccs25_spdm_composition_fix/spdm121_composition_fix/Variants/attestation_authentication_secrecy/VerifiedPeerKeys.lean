import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.InitiatorSecrets
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.CredentialDigests

namespace composition_spdm_fix.CredentialDigests
open Tamarin.Semantics GroundExecution Options DHKeys ExchangeSecret
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem verifiedKey {s key m pk : Message}
    (h : cls (.app "verify" [.app "sign" [s,key],m,pk]) = cls (.app "true" [])) :
    cls pk ≠ cls (lit "NULL") := by
  intro eq
  have check := (SignatureOccurrence.signed_fields (E := E) (by decide +kernel) s key m pk h).2
  exact TamarinDyLean.public_ne_free_app Transcripts.laws.ok (by decide) _ (f := "pk") (by decide +kernel)
    [key] (by decide : T.sig.hasSym "pk" 1 = true) (check.trans eq).symm

theorem check33 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[33] σ) : cls (v σ "somepkR") ≠ cls (lit "NULL") := by
  have eq := Signatures.eqEvent adm (fire.firingAt valid) R[33].actions[7] (List.getElem_mem ..)
    R[33].actions[7].args[0] R[33].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact verifiedKey eq

theorem check44 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[44] σ) : cls (v σ "somepkI") ≠ cls (lit "NULL") := by
  have eq := Signatures.eqEvent adm (fire.firingAt valid) R[44].actions[13] (List.getElem_mem ..)
    R[44].actions[13].args[0] R[44].actions[13].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact verifiedKey eq

theorem check56 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[56] σ) : cls (v σ "somepkR") ≠ cls (lit "NULL") := by
  have eq := Signatures.eqEvent adm (fire.firingAt valid) R[56].actions[7] (List.getElem_mem ..)
    R[56].actions[7].args[0] R[56].actions[7].args[1] (by decide +kernel) (by decide +kernel) rfl
  exact verifiedKey eq

theorem nonNull34 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[34] σ) : cls (v σ "somepkR") ≠ cls (lit "NULL") := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[34].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · intro nul
    exact check33 valid adm prior ((Option.some.inj (congrArg (field 4) eq)).trans nul)
  · have bad := Option.some.inj (congrArg (field 9) eq)
    change cls (lit "NULL") = cls (fresh σ "privKey") at bad
    obtain ⟨n,value⟩ := fire.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh n at value
    rw [value] at bad
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl bad
  · intro nul
    exact check56 valid adm prior ((Option.some.inj (congrArg (field 4) eq)).trans nul)

theorem nonNull36 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[36] σ) : cls (v σ "somepkR") ≠ cls (lit "NULL") := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[36].premises[0] (List.getElem_mem ..) 16 "SENT_DIGEST" rfl
  change ep ∈ [(R[34],R[34].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · intro nul
    exact nonNull34 valid adm prior ((Option.some.inj (congrArg (field 4) eq)).trans nul)

theorem nonNull38 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[38] σ) : cls (v σ "somepkR") ≠ cls (lit "NULL") := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[38].premises[0] (List.getElem_mem ..) 16 "AFTER_KE" rfl
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[50],R[50].conclusions[0]),(R[56],R[56].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · intro nul
    exact check33 valid adm prior ((Option.some.inj (congrArg (field 4) eq)).trans nul)
  · have bad := Option.some.inj (congrArg (field 9) eq)
    change cls (lit "NULL") = cls (fresh σ "privKey") at bad
    obtain ⟨n,value⟩ := fire.sorted (fr "privKey")
    change fresh σ "privKey" = .fresh n at value
    rw [value] at bad
    cases TamarinDyLean.freeMessage_injective Transcripts.laws.ok (by decide) rfl rfl bad
  · intro nul
    exact check56 valid adm prior ((Option.some.inj (congrArg (field 4) eq)).trans nul)

theorem nonNull43 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (adm : T.IsAdmissibleTrace ex.trace)
    {i σ} (fire : Execution.Fired T ex i R[43] σ) : cls (v σ "somepkR") ≠ cls (lit "NULL") := by
  obtain ⟨ep,he,τ,j,_,prior,eq⟩ := origin valid fire R[43].premises[0] (List.getElem_mem ..) 16 "READY_MUTAUTH" rfl
  change ep ∈ [(R[36],R[36].conclusions[0]),(R[38],R[38].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · intro nul
    exact nonNull36 valid adm prior ((Option.some.inj (congrArg (field 4) eq)).trans nul)
  · intro nul
    exact nonNull38 valid adm prior ((Option.some.inj (congrArg (field 4) eq)).trans nul)
end composition_spdm_fix.CredentialDigests
