import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.YubikeyProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.no_replay` of `examples/related_work/YubiSecure_KS_STM12/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.no_replay.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.no_replay.deep :=
  Yubikey.no_replay.semantics_iff.2 Yubikey.no_replay_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.no_replay.holds via Yubikey.no_replay_proof
