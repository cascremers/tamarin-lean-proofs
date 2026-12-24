import Distribution.examples.sapic.fast.feature_locations.AC.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.feature_locations.AC.Theory
import TamarinDyLean.SemanticsHolds

/-- `AttestedComputation.attested_comput` of `examples/sapic/fast/feature-locations/AC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.AC.attested_comput.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AttestedComputation.deep _root_.AttestedComputation.attested_comput.deep :=
  AttestedComputation.attested_comput.semantics_iff.2 AttestedComputation.attested_comput_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.AC.attested_comput.holds via AttestedComputation.attested_comput_proof
