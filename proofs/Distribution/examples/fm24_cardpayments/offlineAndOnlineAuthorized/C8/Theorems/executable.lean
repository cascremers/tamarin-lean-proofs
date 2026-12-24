import Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.CardBothC8ExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `C8.executable` of `examples/fm24-cardpayments/offlineAndOnlineAuthorized/C8.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.C8.deep _root_.C8.executable.deep :=
  C8.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.fm24_cardpayments.offlineAndOnlineAuthorized.C8.executable.holds via C8.Replay.executable_proof
