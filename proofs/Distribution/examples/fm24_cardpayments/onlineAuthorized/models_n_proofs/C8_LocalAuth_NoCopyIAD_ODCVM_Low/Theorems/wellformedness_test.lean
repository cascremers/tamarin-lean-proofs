import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_ODCVM_Low.Replay.wellformedness_test
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `C8_LocalAuth_NoCopyIAD_ODCVM_Low.wellformedness_test` of `examples/fm24-cardpayments/onlineAuthorized/models-n-proofs/C8_LocalAuth_NoCopyIAD_ODCVM_Low.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_ODCVM_Low.wellformedness_test.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.C8_LocalAuth_NoCopyIAD_ODCVM_Low.deep _root_.C8_LocalAuth_NoCopyIAD_ODCVM_Low.wellformedness_test.deep :=
  C8_LocalAuth_NoCopyIAD_ODCVM_Low.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_NoCopyIAD_ODCVM_Low.wellformedness_test.holds via C8_LocalAuth_NoCopyIAD_ODCVM_Low.Replay.proof
