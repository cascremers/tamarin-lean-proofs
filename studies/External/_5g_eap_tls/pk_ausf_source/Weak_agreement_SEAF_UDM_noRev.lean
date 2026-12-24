import External._5g_eap_tls.pk_ausf_source.SessionConfusionTrace

namespace «5G_EAP_TLS».Weak_agreement_SEAF_UDM_noRev
open Tamarin.Semantics GroundExecution SessionConfusionTrace
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private def m_supi_tag_pair : Value sourceTheory.sig := .app "pair" [m_supi_tag, m46] (by decide)

theorem refutation : ¬ «5G_EAP_TLS».Weak_agreement_SEAF_UDM_noRev := by
  intro claim
  let b : GroundBindings sourceTheory.sig := {}
  let θ : Valuation FV PV := ⟨b.subst, fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted
    m1.term m1.built m43.term m43.built m_supi_tag_pair.term m_supi_tag_pair.built 119
    (hasAction_sound (i := 118) («as» := witness) (rep := rep)
      (name := "CommitConf") (args := [m1.term, m43.term, m_seaf_udm_supi.term]) (by decide +kernel))
  rcases required with required | required
  · obtain ⟨msg_t1, _, time_j, required⟩ := required
    refine GroundPattern.absent signatureOK rfl (by decide +kernel) (by decide +kernel)
      witness "Running" [(.fixed m43.term), (.fixed m1.term), (.pair (.fixed m53.term) (.pair (.fixed m58.term) .any))] (by decide +kernel) ?_ required
    exact ⟨rfl, rfl, matchedPair rfl (matchedPair rfl True.intro), True.intro⟩
  · obtain ⟨msg_C, _, time_r, required⟩ := required
    exact absent (steps := witness) (by rfl) required

#tamarin_check_axioms refutation
end «5G_EAP_TLS».Weak_agreement_SEAF_UDM_noRev
