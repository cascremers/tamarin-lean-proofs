import External._5g_eap_tls.pk_ausf_source.SessionConfusionTrace

namespace «5G_EAP_TLS».Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL_without_ac
open Tamarin.Semantics GroundExecution SessionConfusionTrace
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ «5G_EAP_TLS».Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL_without_ac := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted
    m1.term m1.built m43.term m43.built m46.term m46.built 109
    (hasAction_sound (i := 108) («as» := witness) (rep := rep)
      (name := "Commit") (args := [m1.term, m43.term, m_seaf_udm_supi.term]) (by decide +kernel))
  rcases required with required | required
  · obtain ⟨time_j, required⟩ := required
    refine GroundPattern.absent signatureOK rfl (by decide +kernel) (by decide +kernel)
      witness "Running" [(.fixed m43.term), (.fixed m1.term), (.pair (.fixed m53.term) (.pair (.fixed m58.term) (.pair (.fixed m_supi_tag.term) (.fixed m46.term))))] (by decide +kernel) ?_ required
    exact ⟨rfl, rfl, matchedPair rfl (matchedPair rfl (matchedPair rfl rfl)), True.intro⟩
  · obtain ⟨msg_C, _, time_r, required⟩ := required
    exact absent (steps := witness) (by rfl) required

#tamarin_check_axioms refutation
end «5G_EAP_TLS».Non_inject_agreement_SEAF_UDM_supi_noRev_ATALL_without_ac
