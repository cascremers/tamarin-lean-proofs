import Distribution.examples.sapic.fast.feature_locations.SOC.Replay.Reach
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SOC.Reach` of `examples/sapic/fast/feature-locations/SOC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.SOC.Reach.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SOC.deep _root_.SOC.Reach.deep :=
  SOC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.SOC.Reach.holds via SOC.Replay.proof
