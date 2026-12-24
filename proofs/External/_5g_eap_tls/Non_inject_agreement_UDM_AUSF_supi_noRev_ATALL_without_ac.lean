import External._5g_eap_tls.pk_ausf_source.HonestPrefixes

namespace «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev_ATALL_without_ac
open Tamarin.Semantics GroundExecution HonestPrefixes
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev_ATALL_without_ac := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have required := claim (actionsTrace (initialSteps 52)) (valid 52) θ b.sorted
    m43.term m43.built m14.term m14.built m46.term m46.built 52
    (hasAction_sound (i := 51) («as» := initialSteps 52) (rep := executability_honest.rep)
      (name := "Commit") (args := [m43.term, m14.term, m152.term]) (by decide +kernel))
  rcases required with required | required
  · obtain ⟨time_j,required⟩ := required
    refine GroundPattern.absent signatureOK rfl (by decide +kernel) (by decide +kernel)
      (initialSteps 52) "Running" [(.fixed m14.term), (.fixed m43.term), (.pair (.fixed m58.term) (.pair (.fixed m52.term) (.pair (.fixed m133.term) (.fixed m46.term))))] (by decide +kernel)
      ?_ required
    exact ⟨rfl, rfl, (matchedPair rfl (matchedPair rfl (matchedPair rfl rfl))), True.intro⟩
  · obtain ⟨msg_C,_,time_r,required⟩ := required
    exact absent (steps := initialSteps 52) (by rfl) required

#tamarin_check_axioms refutation
end «5G_EAP_TLS».Non_inject_agreement_UDM_AUSF_supi_noRev_ATALL_without_ac
