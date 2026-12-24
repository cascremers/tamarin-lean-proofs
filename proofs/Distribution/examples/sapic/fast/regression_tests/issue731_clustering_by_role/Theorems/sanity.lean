import Distribution.examples.sapic.fast.regression_tests.issue731_clustering_by_role.Replay.sanity
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `issue731.sanity` of `examples/sapic/fast/regression-tests/issue731-clustering-by-role.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.regression_tests.issue731_clustering_by_role.sanity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.issue731.deep _root_.issue731.sanity.deep :=
  issue731.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.regression_tests.issue731_clustering_by_role.sanity.holds via issue731.Replay.proof
