import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.DeviceOrigin

namespace Visa_PinPlasticAppleSamsung.Samsung_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic
open Tamarin.Semantics GroundExecution DeviceOrigin

theorem refutation : ¬ Visa_PinPlasticAppleSamsung.Samsung_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic := by
  rintro ⟨tr,adm,claim⟩
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  obtain ⟨term, _, magicbytes, _, ac, _, track2, _, amount, _, mcc, _, sdad, _, t01, t02, i, k, l, m, poll, handledMagic, mode, _, _, _, _, _, _, _, _, _, once⟩ := claim θ b.sorted
  have one : OneDevice tr := fun i j h g => once (lit "Create_Visa_Phone_notAuthenticatedAIP") (.pub _) i j ⟨h,g⟩
  have first := handled adm.1 handledMagic
  have second := recordedMagic adm.1 mode (terminalMagic adm.1 poll)
  exact distinctFreeMessages (lit "Samsung") (lit "Apple") (by decide) (by decide) (by decide)
    (sameDevice adm.1 one first second)

#tamarin_check_axioms refutation
end Visa_PinPlasticAppleSamsung.Samsung_Can_Finish_Transit_term_fDDA_mode_noMatterTheMagic
