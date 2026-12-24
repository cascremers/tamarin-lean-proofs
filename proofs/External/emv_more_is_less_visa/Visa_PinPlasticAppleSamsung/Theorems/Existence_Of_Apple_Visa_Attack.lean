import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Replay.Existence_Of_Apple_Visa_Attack
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_PinPlasticAppleSamsung.Existence_Of_Apple_Visa_Attack` of `corpus-large/emv-more-is-less-visa/Visa_PinPlasticAppleSamsung.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Existence_Of_Apple_Visa_Attack.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_PinPlasticAppleSamsung.deep _root_.Visa_PinPlasticAppleSamsung.Existence_Of_Apple_Visa_Attack.deep :=
  Visa_PinPlasticAppleSamsung.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Existence_Of_Apple_Visa_Attack.holds via Visa_PinPlasticAppleSamsung.Replay.proof
