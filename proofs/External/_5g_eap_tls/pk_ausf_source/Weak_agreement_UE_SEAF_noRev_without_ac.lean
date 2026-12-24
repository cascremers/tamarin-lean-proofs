import External._5g_eap_tls.pk_ausf_source.HonestPrefixes

namespace «5G_EAP_TLS».Weak_agreement_UE_SEAF_noRev_without_ac
open Tamarin.Semantics GroundExecution HonestPrefixes
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ «5G_EAP_TLS».Weak_agreement_UE_SEAF_noRev_without_ac := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have required := claim (actionsTrace (initialSteps 88)) (valid 88) θ b.sorted
    m46.term m46.built m1.term m1.built m134.term m134.built 88
    (hasAction_sound (i := 87) («as» := initialSteps 88) (rep := executability_honest.rep)
      (name := "Commit") (args := [m46.term, m1.term, m136.term]) (by decide +kernel))
  rcases required with required | required
  · obtain ⟨msg_t1,_,time_j,required⟩ := required
    refine GroundPattern.absent signatureOK rfl (by decide +kernel) (by decide +kernel)
      (initialSteps 88) "Running" [(.fixed m1.term), (.fixed m46.term), (.pair (.fixed m114.term) (.pair (.fixed m53.term) .any))] (by decide +kernel)
      ?_ required
    exact ⟨rfl, rfl, (matchedPair rfl (matchedPair rfl True.intro)), True.intro⟩
  · obtain ⟨msg_C,_,time_r,required⟩ := required
    replace required := required.1
    exact absent (steps := initialSteps 88) (by rfl) required

#tamarin_check_axioms refutation
end «5G_EAP_TLS».Weak_agreement_UE_SEAF_noRev_without_ac
