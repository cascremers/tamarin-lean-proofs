import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack.deep :=
  Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack.refutation
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack.fails via Visa_PinPlasticAppleSamsung.Existence_Of_Timurs_Attack.refutation
