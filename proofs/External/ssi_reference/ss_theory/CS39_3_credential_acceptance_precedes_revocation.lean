import External.ssi_reference.ss_theory.helper_acceptance_has_atomic_valid_status_recheck

namespace Reference_SSI

theorem CS39_3_credential_acceptance_precedes_revocation.proof : CS39_3_credential_acceptance_precedes_revocation := by
  intro tr adm θ hθ v hv pid hp scred hs i hi ctype hc accepted revoked events
  have checked := helper_acceptance_has_atomic_valid_status_recheck.proof tr adm θ hθ v hv pid hp scred hs i hi ctype hc accepted events.1
  have law := adm.2 ValidAcceptanceRecheckRequiresNoPriorRevocation.deep
    (List.getElem_mem (l := Reference_SSI.deep.restrictions) (n := 10) (by decide)) θ hθ
  exact law v hv pid hp scred hs accepted revoked ⟨checked, events.2⟩

#tamarin_check_axioms CS39_3_credential_acceptance_precedes_revocation.proof
end Reference_SSI
