import Distribution.examples.sapic.fast.feature_locations.report_condition.Replay.can_run_v
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ReportCondition.can_run_v` of `examples/sapic/fast/feature-locations/report_condition.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.report_condition.can_run_v.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ReportCondition.deep _root_.ReportCondition.can_run_v.deep :=
  ReportCondition.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.report_condition.can_run_v.holds via ReportCondition.Replay.proof
