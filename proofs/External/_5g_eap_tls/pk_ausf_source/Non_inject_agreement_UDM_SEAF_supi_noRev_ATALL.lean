import External._5g_eap_tls.pk_ausf_source.SessionConfusionTrace

namespace «5G_EAP_TLS».Non_inject_agreement_UDM_SEAF_supi_noRev_ATALL
open Tamarin.Semantics GroundExecution SessionConfusionTrace
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ «5G_EAP_TLS».Non_inject_agreement_UDM_SEAF_supi_noRev_ATALL := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted
    m43.term m43.built m1_1.term m1_1.built m46.term m46.built 116
    (hasAction_sound (i := 115) («as» := witness) (rep := rep)
      (name := "CommitConf") (args := [m43.term, m1_1.term, m_udm_seaf_supi.term]) (by decide +kernel))
  rcases required with required | required
  · obtain ⟨time_j, required⟩ := required
    refine GroundPattern.absent signatureOK rfl (by decide +kernel) (by decide +kernel)
      witness "Running" [(.fixed m1_1.term), (.fixed m43.term), (.pair (.fixed m58.term) (.pair (.fixed m53.term) (.pair (.fixed m_supi_tag.term) (.fixed m46.term))))] (by decide +kernel) ?_ required
    exact ⟨rfl, rfl, matchedPair rfl (matchedPair rfl (matchedPair rfl rfl)), True.intro⟩
  · obtain ⟨msg_C, _, time_r, required⟩ := required
    exact absent (steps := witness) (by rfl) required

#tamarin_check_axioms refutation
end «5G_EAP_TLS».Non_inject_agreement_UDM_SEAF_supi_noRev_ATALL
