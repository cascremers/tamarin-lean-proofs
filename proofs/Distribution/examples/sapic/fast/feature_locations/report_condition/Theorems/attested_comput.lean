import Distribution.examples.sapic.fast.feature_locations.report_condition.Proofs
import Distribution.examples.sapic.fast.feature_locations.report_condition.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ReportCondition.attested_comput` of `examples/sapic/fast/feature-locations/report_condition.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.report_condition.attested_comput.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ReportCondition.deep _root_.ReportCondition.attested_comput.deep :=
  ReportCondition.attested_comput.semantics_iff.2 ReportCondition.attested_comput_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.report_condition.attested_comput.holds via ReportCondition.attested_comput_proof
