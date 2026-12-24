import Distribution.examples.fm24_cardpayments.onlineAuthorized.C8.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `C8.executable` of `examples/fm24-cardpayments/onlineAuthorized/C8.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.fm24_cardpayments.onlineAuthorized.C8.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.C8.deep _root_.C8.executable.deep :=
  C8.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.fm24_cardpayments.onlineAuthorized.C8.executable.holds via C8.Replay.executable_proof
