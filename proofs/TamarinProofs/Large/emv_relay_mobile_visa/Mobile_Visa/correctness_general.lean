import TamarinSemanticsHolds.TamarinReplay.corpus_large.emv_relay_mobile_visa.Mobile_Visa.correctness_general

theorem TamarinProofs.Large.emv_relay_mobile_visa.Mobile_Visa.correctness_general.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mobile_Visa_EMV_with_MagicBytes.deep _root_.Mobile_Visa_EMV_with_MagicBytes.correctness_general.deep :=
  _root_.Mobile_Visa_EMV_with_MagicBytes.correctness_general.holds
