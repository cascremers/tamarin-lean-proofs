import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC.deep :=
  Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC.refutation
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC.fails via Visa_PinPlasticAppleSamsung.Bank_Gets_Correct_MCC.refutation
