import External.securedrop.Executability.MessageProtection
import External.securedrop.Executability.SenderCertificates

namespace SecureDrop.DecryptionKeys
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence CipherFields
open SourceKeys (col)
set_option maxHeartbeats 1500000

theorem journalist {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (send : Execution.Fired T ex i R[29] σ) {j τ} (issue : Execution.Fired T ex j R[26] τ)
    (recipient : cls (pk (fr τ "j_eapke_sk")) = cls (msg σ "j_eapke_pk"))
    {t} (known : ex.trace.actionOccursAt (row "K" [cls (fr σ "msg")]) t) :
    ∃ t, ex.trace.actionOccursAt (row "Reveal_Journalist_EAPKE" [cls (msg σ "j_eapke_pk")]) t := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨u,ρ,fire,eq⟩ := MessageProtection.decryption valid .source send known
  have key := SignatureChecks.pkInj (eq.trans recipient.symm)
  obtain ⟨n,value⟩ := (show ∃ n, fr τ "j_eapke_sk" = .fresh n from issue.sorted ⟨"j_eapke_sk",.fresh⟩)
  have quiet : PrivateKeys.Quiet ex.trace .journalistEphemeral (.fresh n) u := by
    intro w _ ev
    rw [← value] at ev
    exact absent ⟨w,recipient ▸ ev⟩
  have pre := PrivateKeys.clearBefore valid .journalistEphemeral issue value quiet fire (Nat.le_refl _) rules[54].premises[1] (List.getElem_mem ..)
  have off := pre (cls (msg ρ "x2")) (List.mem_singleton_self _)
  rw [key,value] at off
  have bit := congrFun off []
  change decide (n = n) = false at bit
  simp at bit

theorem source {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i σ} (send : Execution.Fired T ex i R[36] σ) {j τ} (issue : Execution.Fired T ex j R[17] τ)
    (recipient : cls (pk (PrivateKeys.sourceSecret (fr τ "passphrase"))) = cls (msg σ "s_apke_pk"))
    {t} (known : ex.trace.actionOccursAt (row "K" [cls (fr σ "msg")]) t) :
    ∃ t, ex.trace.actionOccursAt (row "Reveal_Source_APKE" [cls (msg σ "s_apke_pk")]) t := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨u,ρ,fire,eq⟩ := MessageProtection.decryption valid .journalist send known
  have key := SignatureChecks.pkInj (eq.trans recipient.symm)
  obtain ⟨n,value⟩ := (show ∃ n, fr τ "passphrase" = .fresh n from issue.sorted ⟨"passphrase",.fresh⟩)
  have quiet : PrivateKeys.Quiet ex.trace .passphrase (.fresh n) u := by
    intro w _ ev
    rw [← value] at ev
    exact absent ⟨w,recipient ▸ ev⟩
  have pre := SourceKeys.clearBefore valid issue value quiet fire (Nat.le_refl _) rules[54].premises[1] (List.getElem_mem ..)
  have off := pre (cls (msg ρ "x2")) (List.mem_singleton_self _)
  rw [key,value] at off
  let args := [cls (pair (lit "apke") (.fresh n))]
  have bit := congrFun off [false]
  change ((model (target .derivation) (exactArgs args)).eval (PrivateKeys.sourceSecret (.fresh n))).2 [false] = false at bit
  have on := applicationMark (target .derivation) (exactArgs args) [pair (lit "apke") (.fresh n)]
  have yes : exactArgs args args = true := decide_eq_true rfl
  exact Bool.noConfusion (yes.symm.trans (on.symm.trans bit))

end SecureDrop.DecryptionKeys
