import Distribution.examples.sapic.fast.feature_locations.OTP.Replay.reachV
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTP.reachV` of `examples/sapic/fast/feature-locations/OTP.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.OTP.reachV.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTP.deep _root_.OTP.reachV.deep :=
  OTP.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.OTP.reachV.holds via OTP.Replay.proof
