import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank.deep :=
  Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank.refutation
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank.fails via Visa_PinPlasticAppleSamsung.plastic_high_accepted_by_bank.refutation
