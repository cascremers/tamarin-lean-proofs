import Distribution.examples.sapic.fast.feature_locations.report_let_location.Proofs
import Distribution.examples.sapic.fast.feature_locations.report_let_location.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ReportLetLocation.attested_comput` of `examples/sapic/fast/feature-locations/report_let_location.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.report_let_location.attested_comput.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ReportLetLocation.deep _root_.ReportLetLocation.attested_comput.deep :=
  ReportLetLocation.attested_comput.semantics_iff.2 ReportLetLocation.attested_comput_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.report_let_location.attested_comput.holds via ReportLetLocation.attested_comput_proof
