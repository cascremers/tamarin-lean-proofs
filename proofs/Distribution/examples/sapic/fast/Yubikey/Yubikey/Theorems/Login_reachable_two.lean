import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicYubikeyLoginCountTwoProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.Login_reachable_two` of `examples/sapic/fast/Yubikey/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.Login_reachable_two.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.Login_reachable_two.deep :=
  Yubikey.Replay.SecondCounter.Login_reachable_two_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.Login_reachable_two.holds via Yubikey.Replay.SecondCounter.Login_reachable_two_proof
