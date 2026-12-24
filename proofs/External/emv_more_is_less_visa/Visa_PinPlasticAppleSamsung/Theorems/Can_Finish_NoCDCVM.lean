import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM.deep :=
  Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM.proof
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM.holds via Visa_PinPlasticAppleSamsung.Can_Finish_NoCDCVM.proof
