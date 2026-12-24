import External._5g_eap_tls.pk_ausf_source.HonestPrefixes

namespace «5G_EAP_TLS».Inject_agreement_AUSF_SEAF_Kseaf_noRev_ATALL_without_ac
open Tamarin.Semantics GroundExecution HonestPrefixes
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ «5G_EAP_TLS».Inject_agreement_AUSF_SEAF_Kseaf_noRev_ATALL_without_ac := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have required := claim (actionsTrace (initialSteps 94)) (valid 94) θ b.sorted
    m14.term m14.built m1.term m1.built m113.term m113.built 94
    (hasAction_sound (i := 93) («as» := initialSteps 94) (rep := executability_honest.rep)
      (name := "Commit") (args := [m14.term, m1.term, m148.term]) (by decide +kernel))
  rcases required with required | required
  · obtain ⟨time_j,required⟩ := required
    replace required := required.1
    replace required := required.1
    refine GroundPattern.absent signatureOK rfl (by decide +kernel) (by decide +kernel)
      (initialSteps 94) "Running" [(.fixed m1.term), (.fixed m14.term), (.pair (.fixed m52.term) (.pair (.fixed m53.term) (.pair (.fixed m137.term) (.fixed m113.term))))] (by decide +kernel)
      ?_ required
    exact ⟨rfl, rfl, (matchedPair rfl (matchedPair rfl (matchedPair rfl rfl))), True.intro⟩
  · obtain ⟨msg_C,_,time_r,required⟩ := required
    exact absent (steps := initialSteps 94) (by rfl) required

#tamarin_check_axioms refutation
end «5G_EAP_TLS».Inject_agreement_AUSF_SEAF_Kseaf_noRev_ATALL_without_ac
