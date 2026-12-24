import Distribution.examples.sapic.fast.feature_locations.licensing.Proofs
import Distribution.examples.sapic.fast.feature_locations.licensing.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `licensing.attested_comput` of `examples/sapic/fast/feature-locations/licensing.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.licensing.attested_comput.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.licensing.deep _root_.licensing.attested_comput.deep :=
  licensing.attested_comput.semantics_iff.2 licensing.attested_comput_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.licensing.attested_comput.holds via licensing.attested_comput_proof
