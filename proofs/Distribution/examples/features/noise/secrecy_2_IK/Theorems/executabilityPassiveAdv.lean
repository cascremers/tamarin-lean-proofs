import Distribution.examples.features.noise.secrecy_2_IK.Replay.executabilityPassiveAdv
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_2_IK.executabilityPassiveAdv` of `examples/features/noise/secrecy_2_IK.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.noise.secrecy_2_IK.executabilityPassiveAdv.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_2_IK.deep _root_.secrecy_2_IK.executabilityPassiveAdv.deep :=
  secrecy_2_IK.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.noise.secrecy_2_IK.executabilityPassiveAdv.holds via secrecy_2_IK.Replay.proof
