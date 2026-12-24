import External.emv_relay_mobile_visa.Mobile_Visa.Replay.correctness_samsung_high_nontransport
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Mobile_Visa_EMV_with_MagicBytes.correctness_samsung_high_nontransport` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.correctness_samsung_high_nontransport.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mobile_Visa_EMV_with_MagicBytes.deep _root_.Mobile_Visa_EMV_with_MagicBytes.correctness_samsung_high_nontransport.deep :=
  Mobile_Visa_EMV_with_MagicBytes.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.correctness_samsung_high_nontransport.holds via Mobile_Visa_EMV_with_MagicBytes.Replay.proof
