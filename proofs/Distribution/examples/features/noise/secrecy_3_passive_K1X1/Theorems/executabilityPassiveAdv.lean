import Distribution.examples.features.noise.secrecy_3_passive_K1X1.Replay.executabilityPassiveAdv
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_3_passive_K1X1.executabilityPassiveAdv` of `examples/features/noise/secrecy_3_passive_K1X1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.noise.secrecy_3_passive_K1X1.executabilityPassiveAdv.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_3_passive_K1X1.deep _root_.secrecy_3_passive_K1X1.executabilityPassiveAdv.deep :=
  secrecy_3_passive_K1X1.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.noise.secrecy_3_passive_K1X1.executabilityPassiveAdv.holds via secrecy_3_passive_K1X1.Replay.proof
