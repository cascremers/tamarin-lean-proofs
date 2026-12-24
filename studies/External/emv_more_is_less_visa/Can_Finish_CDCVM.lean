import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Retail_High_Auth

namespace Visa_PinPlasticAppleSamsung.Can_Finish_CDCVM
open Tamarin.Semantics GroundExecution Correctness_Samsung_NoAuthAiP_Retail_High_Auth
set_option maxRecDepth 16384

theorem proof : Visa_PinPlasticAppleSamsung.Can_Finish_CDCVM := by
  refine ⟨actionsTrace witness,admissible,?_⟩
  intro θ _
  exact ⟨m29.term, m29.built, m59.term, m59.built, 50, 43,
    ⟨⟨50, rfl, ⟨by decide, by decide⟩, (.tail _ (.head _))⟩, ⟨⟨43, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, (by decide : (43 : Rat) < 50)⟩⟩⟩

#tamarin_check_axioms proof
end Visa_PinPlasticAppleSamsung.Can_Finish_CDCVM
