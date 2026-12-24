import Distribution.examples.sapic.fast.feature_locations.report_let_location.Replay.can_run_v
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ReportLetLocation.can_run_v` of `examples/sapic/fast/feature-locations/report_let_location.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_locations.report_let_location.can_run_v.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ReportLetLocation.deep _root_.ReportLetLocation.can_run_v.deep :=
  ReportLetLocation.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_locations.report_let_location.can_run_v.holds via ReportLetLocation.Replay.proof
