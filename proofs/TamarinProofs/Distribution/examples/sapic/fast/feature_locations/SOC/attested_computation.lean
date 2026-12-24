import Distribution.examples.sapic.fast.feature_locations.SOC.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.feature_locations.SOC.Theory
import TamarinDyLean.SemanticsHolds

/-- `SOC.attested_computation` of `examples/sapic/fast/feature-locations/SOC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.SOC.attested_computation.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SOC.deep _root_.SOC.attested_computation.deep :=
  SOC.attested_computation.semantics_iff.2 SOC.attested_computation_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.SOC.attested_computation.holds via SOC.attested_computation_proof
