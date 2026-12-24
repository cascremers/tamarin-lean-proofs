import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode.deep :=
  Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode.refutation
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode.fails via Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_fDDA_mode.refutation
