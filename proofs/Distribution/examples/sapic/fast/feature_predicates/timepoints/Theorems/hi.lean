import Distribution.examples.sapic.fast.feature_predicates.timepoints.Replay.hi
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TestPredicate.hi` of `examples/sapic/fast/feature-predicates/timepoints.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.timepoints.hi.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TestPredicate.deep _root_.TestPredicate.hi.deep :=
  TestPredicate.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.timepoints.hi.holds via TestPredicate.Replay.proof
