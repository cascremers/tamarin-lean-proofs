import Distribution.examples.sapic.fast.regression_tests.issue909_temporal_restrict.Replay.reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `R4.reachable` of `examples/sapic/fast/regression-tests/issue909-temporal-restrict.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.regression_tests.issue909_temporal_restrict.reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.R4.deep _root_.R4.reachable.deep :=
  R4.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.regression_tests.issue909_temporal_restrict.reachable.holds via R4.Replay.proof
