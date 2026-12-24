import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth

namespace Visa_PinPlasticAppleSamsung.Samsung_Can_Finish_Transit_term_fDDA_mode_activelyIgnoringMagicBytes
open Tamarin.Semantics GroundExecution Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth
set_option maxRecDepth 16384

theorem proof : Visa_PinPlasticAppleSamsung.Samsung_Can_Finish_Transit_term_fDDA_mode_activelyIgnoringMagicBytes := by
  refine ⟨actionsTrace witness,admissible,?_⟩
  intro θ _
  exact ⟨m85.term, m85.built, m55.term, m55.built, m30.term, m30.built, m40.term, m40.built, m25.term, m25.built, m69.term, m69.built, 31, 32, 43, 46, 51, 53,
    ⟨⟨31, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨32, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨43, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨46, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨51, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨53, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (31 : Rat) < 32), ⟨(by decide : (32 : Rat) < 43), ⟨(by decide : (43 : Rat) < 46), ⟨(by decide : (46 : Rat) < 51), ⟨(by decide : (51 : Rat) < 53), ⟨(by rintro ⟨_,event⟩; exact absent (steps := witness) (by rfl) event), execOnce⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof
end Visa_PinPlasticAppleSamsung.Samsung_Can_Finish_Transit_term_fDDA_mode_activelyIgnoringMagicBytes
