import External.mpinspector_gcp.gcptamarin.HonestRun

namespace GCPIOT.injective_agreement_serv_dev_devId_CONNECT
open Tamarin.Semantics GroundExecution HonestRun
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem refutation : ¬ GCPIOT.injective_agreement_serv_dev_devId_CONNECT := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have alternatives := claim (actionsTrace witness) admissible θ b.sorted m46.term m46.built m5.term m5.built m5.term m5.built 14 (hasAction_sound (i := 13) (rep := rep) («as» := witness) (name := "Commit") (args := [m46.term, m5.term, m52.term]) (by decide +kernel))
  rcases alternatives with evidence | ⟨_,_,_,_,_,disclosed,_⟩
  · obtain ⟨_,_,_,once⟩ := evidence
    exact once ⟨m46.term, m46.built, m5.term, m5.built, 45, (hasAction_sound (i := 44) (rep := rep) («as» := witness) (name := "Commit") (args := [m46.term, m5.term, m52.term]) (by decide +kernel)), (by decide : (45 : Rat) ≠ 14)⟩
  · exact absent (steps := witness) (by rfl) disclosed

#tamarin_check_axioms refutation
end GCPIOT.injective_agreement_serv_dev_devId_CONNECT
