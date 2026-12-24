import External.emv_relay_mobile_visa.Mobile_Visa.bank_checking_CVR_stops_ModeChange
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Mobile_Visa_EMV_with_MagicBytes.bank_checking_CVR_stops_ModeChange` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.bank_checking_CVR_stops_ModeChange.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mobile_Visa_EMV_with_MagicBytes.deep _root_.Mobile_Visa_EMV_with_MagicBytes.bank_checking_CVR_stops_ModeChange.deep :=
  Mobile_Visa_EMV_with_MagicBytes.bank_checking_CVR_stops_ModeChange.proof
#semantics_holds_axioms TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.bank_checking_CVR_stops_ModeChange.holds via Mobile_Visa_EMV_with_MagicBytes.bank_checking_CVR_stops_ModeChange.proof
