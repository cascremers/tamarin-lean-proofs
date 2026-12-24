import External.mpinspector_gcp.gcptamarin.HonestRun

namespace GCPIOT.noninjective_agreement_serv_dev_DISCONNECT
open Tamarin.Semantics GroundExecution HonestRun
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem refutation : ¬ GCPIOT.noninjective_agreement_serv_dev_DISCONNECT := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have alternatives := claim (actionsTrace witness) admissible θ b.sorted m46.term m46.built m5.term m5.built m57.term m57.built 37 (hasAction_sound (i := 36) (rep := rep) («as» := witness) (name := "Commit") (args := [m46.term, m5.term, m60.term]) (by decide +kernel))
  rcases alternatives with evidence | ⟨_,_,_,_,_,disclosed,_⟩
  · obtain ⟨u,seen⟩ := evidence
    exact absentArgs signatureOK rfl witness "Running" [m5.term, m46.term, m60.term] (by decide +kernel) seen
  · exact absent (steps := witness) (by rfl) disclosed

#tamarin_check_axioms refutation
end GCPIOT.noninjective_agreement_serv_dev_DISCONNECT
