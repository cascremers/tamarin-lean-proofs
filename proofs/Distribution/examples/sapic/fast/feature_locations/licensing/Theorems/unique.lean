import Distribution.examples.sapic.fast.feature_locations.licensing.Proofs
import Distribution.examples.sapic.fast.feature_locations.licensing.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `licensing.unique` of `examples/sapic/fast/feature-locations/licensing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.licensing.unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.licensing.deep _root_.licensing.unique.deep :=
  licensing.unique.semantics_iff.2 licensing.unique_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.licensing.unique.holds via licensing.unique_proof
