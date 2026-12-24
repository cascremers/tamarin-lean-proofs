import External.mpinspector_gcp.gcptamarin.HonestRun

namespace GCPIOT.weakagreement_dev_serv_CONNACK
open Tamarin.Semantics GroundExecution HonestRun
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem refutation : ¬ GCPIOT.weakagreement_dev_serv_CONNACK := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have alternatives := claim (actionsTrace witness) admissible θ b.sorted m5.term m5.built m46.term m46.built m19.term m19.built 17 (hasAction_sound (i := 16) (rep := rep) («as» := witness) (name := "Commit") (args := [m5.term, m46.term, m56.term]) (by decide +kernel))
  rcases alternatives with evidence | ⟨_,_,_,_,_,disclosed,_⟩
  · obtain ⟨value,_,u,seen⟩ := evidence
    exact noConnackRunning _ _ value u seen
  · exact absent (steps := witness) (by rfl) disclosed

#tamarin_check_axioms refutation
end GCPIOT.weakagreement_dev_serv_CONNACK
