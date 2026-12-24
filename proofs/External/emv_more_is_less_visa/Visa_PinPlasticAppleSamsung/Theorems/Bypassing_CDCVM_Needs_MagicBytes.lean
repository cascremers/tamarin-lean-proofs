import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes.deep :=
  Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes.refutation
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes.fails via Visa_PinPlasticAppleSamsung.Bypassing_CDCVM_Needs_MagicBytes.refutation
