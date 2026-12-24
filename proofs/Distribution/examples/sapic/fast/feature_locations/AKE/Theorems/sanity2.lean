import Distribution.examples.sapic.fast.feature_locations.AKE.Replay.sanity2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AKE.sanity2` of `examples/sapic/fast/feature-locations/AKE.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.AKE.sanity2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AKE.deep _root_.AKE.sanity2.deep :=
  AKE.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.AKE.sanity2.holds via AKE.Replay.proof
