import Distribution.examples.sapic.fast.feature_locations.licensing.Proofs
import Distribution.examples.sapic.fast.feature_locations.licensing.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `licensing.final` of `examples/sapic/fast/feature-locations/licensing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.licensing.final.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.licensing.deep _root_.licensing.final.deep :=
  licensing.final.semantics_iff.2 licensing.final_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.licensing.final.holds via licensing.final_proof
