import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth

namespace Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM
open Tamarin.Semantics GroundExecution Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth
set_option maxRecDepth 16384

theorem proof : Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM := by
  refine ⟨actionsTrace witness,admissible,?_⟩
  intro θ _
  exact ⟨m21.term, m21.built, m46.term, m46.built, 40,
    ⟨⟨40, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, (by rintro ⟨_,event⟩; exact absent (steps := witness) (by rfl) event)⟩⟩

#tamarin_check_axioms proof
end Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM
