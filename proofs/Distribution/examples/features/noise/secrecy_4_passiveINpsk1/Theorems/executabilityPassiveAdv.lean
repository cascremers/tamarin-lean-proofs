import Distribution.examples.features.noise.secrecy_4_passiveINpsk1.Replay.executabilityPassiveAdv
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_4_passive_INpsk1.executabilityPassiveAdv` of `examples/features/noise/secrecy_4_passiveINpsk1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.noise.secrecy_4_passiveINpsk1.executabilityPassiveAdv.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_4_passive_INpsk1.deep _root_.secrecy_4_passive_INpsk1.executabilityPassiveAdv.deep :=
  secrecy_4_passive_INpsk1.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.noise.secrecy_4_passiveINpsk1.executabilityPassiveAdv.holds via secrecy_4_passive_INpsk1.Replay.proof
