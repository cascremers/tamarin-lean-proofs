import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.CardBothC8OfflineProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `C8.offlineAuth_executable` of `examples/fm24-cardpayments/offlineAndOnlineAuthorized/C8.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.offlineAuth_executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.C8.deep _root_.C8.offlineAuth_executable.deep :=
  C8.Replay.offlineAuth_executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.offlineAuth_executable.holds via C8.Replay.offlineAuth_executable_proof
