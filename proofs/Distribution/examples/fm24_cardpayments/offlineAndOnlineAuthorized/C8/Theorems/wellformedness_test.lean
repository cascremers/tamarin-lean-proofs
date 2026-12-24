import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.Replay.wellformedness_test
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `C8.wellformedness_test` of `examples/fm24-cardpayments/offlineAndOnlineAuthorized/C8.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.wellformedness_test.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.C8.deep _root_.C8.wellformedness_test.deep :=
  C8.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.wellformedness_test.holds via C8.Replay.proof
