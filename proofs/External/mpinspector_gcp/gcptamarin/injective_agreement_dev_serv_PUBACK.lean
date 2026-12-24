import External.mpinspector_gcp.gcptamarin.HonestRun

namespace GCPIOT.injective_agreement_dev_serv_PUBACK
open Tamarin.Semantics GroundExecution HonestRun
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem refutation : ¬ GCPIOT.injective_agreement_dev_serv_PUBACK := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have alternatives := claim (actionsTrace witness) admissible θ b.sorted m5.term m5.built m46.term m46.built m19.term m19.built 25 (hasAction_sound (i := 24) (rep := rep) («as» := witness) (name := "Commit") (args := [m5.term, m46.term, m64.term]) (by decide +kernel))
  rcases alternatives with evidence | ⟨_,_,_,_,_,disclosed,_⟩
  · obtain ⟨_,_,_,once⟩ := evidence
    exact once ⟨m5.term, m5.built, m46.term, m46.built, 33, (hasAction_sound (i := 32) (rep := rep) («as» := witness) (name := "Commit") (args := [m5.term, m46.term, m64.term]) (by decide +kernel)), (by decide : (33 : Rat) ≠ 25)⟩
  · exact absent (steps := witness) (by rfl) disclosed

#tamarin_check_axioms refutation
end GCPIOT.injective_agreement_dev_serv_PUBACK
