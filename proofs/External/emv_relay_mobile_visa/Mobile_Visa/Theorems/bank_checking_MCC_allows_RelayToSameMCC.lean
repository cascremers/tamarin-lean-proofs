import External.emv_relay_mobile_visa.Mobile_Visa.Replay.bank_checking_MCC_allows_RelayToSameMCC
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_allows_RelayToSameMCC` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.bank_checking_MCC_allows_RelayToSameMCC.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mobile_Visa_EMV_with_MagicBytes.deep _root_.Mobile_Visa_EMV_with_MagicBytes.bank_checking_MCC_allows_RelayToSameMCC.deep :=
  Mobile_Visa_EMV_with_MagicBytes.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.bank_checking_MCC_allows_RelayToSameMCC.holds via Mobile_Visa_EMV_with_MagicBytes.Replay.proof
