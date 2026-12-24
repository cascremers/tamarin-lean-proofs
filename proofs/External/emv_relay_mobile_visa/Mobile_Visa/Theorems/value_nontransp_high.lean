import External.emv_relay_mobile_visa.Mobile_Visa.Replay.value_nontransp_high
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Mobile_Visa_EMV_with_MagicBytes.value_nontransp_high` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.value_nontransp_high.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mobile_Visa_EMV_with_MagicBytes.deep _root_.Mobile_Visa_EMV_with_MagicBytes.value_nontransp_high.deep :=
  Mobile_Visa_EMV_with_MagicBytes.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.value_nontransp_high.holds via Mobile_Visa_EMV_with_MagicBytes.Replay.proof
