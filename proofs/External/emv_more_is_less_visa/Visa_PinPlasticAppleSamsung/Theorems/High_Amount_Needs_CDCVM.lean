import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Replay.High_Amount_Needs_CDCVM
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM.deep :=
  Visa_PinPlasticAppleSamsung.Replay.refutation
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.High_Amount_Needs_CDCVM.fails via Visa_PinPlasticAppleSamsung.Replay.refutation
