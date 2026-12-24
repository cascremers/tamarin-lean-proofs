import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_emv_high
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_emv_high` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_emv_high.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_emv_high.deep :=
  Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_emv_high.refutation
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_emv_high.fails via Visa_PinPlasticAppleSamsung.Plastic_Can_Finish_emv_high.refutation
