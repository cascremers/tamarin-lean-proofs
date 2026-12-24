import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Replay.Login_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.Login_reachable` of `examples/related_work/YubiSecure_KS_STM12/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Login_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.Login_reachable.deep :=
  Yubikey.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Login_reachable.holds via Yubikey.Replay.proof
