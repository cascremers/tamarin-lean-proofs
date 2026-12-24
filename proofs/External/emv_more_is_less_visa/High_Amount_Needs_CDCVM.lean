import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth
import TamarinDyLean.ProtocolProofs.GroundExclusion

namespace Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM
open Tamarin.Semantics GroundExecution Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem refutation : ¬ Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM := by
  intro claim
  let b : GroundBindings Visa_PinPlasticAppleSamsung.deep.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have required := claim (actionsTrace witness) admissible θ b.sorted m46.term m46.built m21.term m21.built 40
    ⟨(hasAction_sound (i := 39) (rep := rep) («as» := witness) (name := "Bank_Accepts_Amount") (args := [m46.term, m21.term, m33.term]) (by decide +kernel)), fun ⟨_,bad⟩ => absent (steps := witness) (by rfl) bad⟩
  obtain ⟨_,seen,_⟩ := required
  exact absent (steps := witness) (by rfl) seen

#tamarin_check_axioms refutation
end Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM
