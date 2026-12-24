import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicYubikeyLoginCountOneProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.Login_reachable` of `examples/sapic/fast/Yubikey/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.Login_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.Login_reachable.deep :=
  Yubikey.Replay.FirstCounter.Login_reachable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.Login_reachable.holds via Yubikey.Replay.FirstCounter.Login_reachable_proof
