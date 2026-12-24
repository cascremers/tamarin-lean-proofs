import Distribution.examples.features.noise.secrecy_2_IK_proof.NoiseSecrecy2IKPrintedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_2_IK.executabilityPassiveAdv` of `examples/features/noise/secrecy_2_IK_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.noise.secrecy_2_IK_proof.executabilityPassiveAdv.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_2_IK.deep _root_.secrecy_2_IK.executabilityPassiveAdv.deep :=
  secrecy_2_IK.Replay.executabilityPassiveAdv_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.noise.secrecy_2_IK_proof.executabilityPassiveAdv.holds via secrecy_2_IK.Replay.executabilityPassiveAdv_proof
