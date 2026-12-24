import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_CopyIAD_ODCVM_High.Replay.wellformedness_test
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `C8_LocalAuth_CopyIAD_ODCVM_High.wellformedness_test` of `examples/fm24-cardpayments/onlineAuthorized/models-n-proofs/C8_LocalAuth_CopyIAD_ODCVM_High.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_CopyIAD_ODCVM_High.wellformedness_test.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.C8_LocalAuth_CopyIAD_ODCVM_High.deep _root_.C8_LocalAuth_CopyIAD_ODCVM_High.wellformedness_test.deep :=
  C8_LocalAuth_CopyIAD_ODCVM_High.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_LocalAuth_CopyIAD_ODCVM_High.wellformedness_test.holds via C8_LocalAuth_CopyIAD_ODCVM_High.Replay.proof
