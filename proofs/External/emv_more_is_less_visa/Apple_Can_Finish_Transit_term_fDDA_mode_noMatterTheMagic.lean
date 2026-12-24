import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth

namespace Visa_PinPlasticAppleSamsung.Apple_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic
open Tamarin.Semantics GroundExecution Correctness_Apple_NoAuthAiP_Transit_AnyAmount_NoAuth
set_option maxRecDepth 16384

theorem proof : Visa_PinPlasticAppleSamsung.Apple_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic := by
  refine ⟨actionsTrace witness,admissible,?_⟩
  intro θ _
  exact ⟨m76.term, m76.built, m1.term, m1.built, m46.term, m46.built, m21.term, m21.built, m33.term, m33.built, m16.term, m16.built, m60.term, m60.built, 21, 22, 30, 33, 38, 40,
    ⟨⟨21, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨22, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨30, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨33, rfl, ⟨by decide, by decide⟩, (.head _)⟩, ⟨⟨38, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.tail _ (.head _))))⟩, ⟨⟨40, rfl, ⟨by decide, by decide⟩, (.tail _ (.tail _ (.head _)))⟩, ⟨(by decide : (21 : Rat) < 22), ⟨(by decide : (22 : Rat) < 30), ⟨(by decide : (30 : Rat) < 33), ⟨(by decide : (33 : Rat) < 38), ⟨(by decide : (38 : Rat) < 40), ⟨(by rintro ⟨_,event⟩; exact absent (steps := witness) (by rfl) event), execOnce⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#tamarin_check_axioms proof
end Visa_PinPlasticAppleSamsung.Apple_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic
