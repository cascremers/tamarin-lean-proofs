import External.emv_relay_mobile_visa.Mobile_Visa.Replay.terminalModes_CDCVM_aligned_at_bankEnd
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Mobile_Visa_EMV_with_MagicBytes.terminalModes_CDCVM_aligned_at_bankEnd` of `corpus-large/emv-relay-mobile-visa/Mobile_Visa.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.terminalModes_CDCVM_aligned_at_bankEnd.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mobile_Visa_EMV_with_MagicBytes.deep _root_.Mobile_Visa_EMV_with_MagicBytes.terminalModes_CDCVM_aligned_at_bankEnd.deep :=
  Mobile_Visa_EMV_with_MagicBytes.Replay.refutation
#semantics_holds_axioms TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.terminalModes_CDCVM_aligned_at_bankEnd.fails via Mobile_Visa_EMV_with_MagicBytes.Replay.refutation
