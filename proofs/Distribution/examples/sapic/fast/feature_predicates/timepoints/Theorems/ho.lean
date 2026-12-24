import Distribution.examples.sapic.fast.feature_predicates.timepoints.Replay.ho
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TestPredicate.ho` of `examples/sapic/fast/feature-predicates/timepoints.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.timepoints.ho.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TestPredicate.deep _root_.TestPredicate.ho.deep :=
  TestPredicate.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.timepoints.ho.holds via TestPredicate.Replay.proof
