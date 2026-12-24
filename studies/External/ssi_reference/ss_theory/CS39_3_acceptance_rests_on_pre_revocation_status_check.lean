import External.ssi_reference.ss_theory.CS39_3_acceptance_requires_registry_and_valid_status_checks
import External.ssi_reference.ss_theory.CS39_3_valid_status_check_precedes_revocation

namespace Reference_SSI

theorem CS39_3_acceptance_rests_on_pre_revocation_status_check.proof : CS39_3_acceptance_rests_on_pre_revocation_status_check := by
  intro tr adm θ hθ v hv pid hp scred hs i hi ctype hc accepted revoked events
  obtain ⟨_, _, _, status, _, checked, _, beforeAcceptance⟩ :=
    CS39_3_acceptance_requires_registry_and_valid_status_checks.proof tr adm θ hθ v hv pid hp scred hs i hi ctype hc accepted events.1
  exact ⟨status, checked, beforeAcceptance,
    CS39_3_valid_status_check_precedes_revocation.proof tr adm θ hθ v hv pid hp scred hs status revoked ⟨checked, events.2⟩⟩

#tamarin_check_axioms CS39_3_acceptance_rests_on_pre_revocation_status_check.proof
end Reference_SSI
