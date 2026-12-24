import External._5g_eap_tls.pk_ausf_source.SessionConfusionTrace

namespace «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev
open Tamarin.Semantics GroundExecution SessionConfusionTrace
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted
    m14.term m14.built m43.term m43.built m1.term m1.built 113
    (hasAction_sound (i := 112) («as» := witness) (rep := rep)
      (name := "CommitConf") (args := [m14.term, m43.term, m_ausf_udm_idsn.term]) (by decide +kernel))
  rcases required with required | required
  · obtain ⟨time_j, required⟩ := required
    refine GroundPattern.absent signatureOK rfl (by decide +kernel) (by decide +kernel)
      witness "Running" [(.fixed m43.term), (.fixed m14.term), (.pair (.fixed m52.term) (.pair (.fixed m58.term) (.pair (.fixed m_idsn_tag.term) (.fixed m1.term))))] (by decide +kernel) ?_ required
    exact ⟨rfl, rfl, matchedPair rfl (matchedPair rfl (matchedPair rfl rfl)), True.intro⟩
  · obtain ⟨msg_C, _, time_r, required⟩ := required
    exact absent (steps := witness) (by rfl) required

#tamarin_check_axioms refutation
end «5G_EAP_TLS».Non_inject_agreement_AUSF_UDM_idSN_noRev
