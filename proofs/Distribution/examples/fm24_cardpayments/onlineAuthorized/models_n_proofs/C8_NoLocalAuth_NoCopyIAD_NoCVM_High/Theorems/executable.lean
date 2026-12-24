import Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_NoCVM_High.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `C8_NoLocalAuth_NoCopyIAD_NoCVM_High.executable` of `examples/fm24-cardpayments/onlineAuthorized/models-n-proofs/C8_NoLocalAuth_NoCopyIAD_NoCVM_High.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_NoCVM_High.executable.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.C8_NoLocalAuth_NoCopyIAD_NoCVM_High.deep _root_.C8_NoLocalAuth_NoCopyIAD_NoCVM_High.executable.deep :=
  C8_NoLocalAuth_NoCopyIAD_NoCVM_High.Replay.executable_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.fm24_cardpayments.onlineAuthorized.models_n_proofs.C8_NoLocalAuth_NoCopyIAD_NoCVM_High.executable.fails via C8_NoLocalAuth_NoCopyIAD_NoCVM_High.Replay.executable_refutation
