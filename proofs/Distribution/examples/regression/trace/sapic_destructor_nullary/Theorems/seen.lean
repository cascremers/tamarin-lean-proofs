import Distribution.examples.regression.trace.sapic_destructor_nullary.Replay.seen
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorNullary.seen` of `examples/regression/trace/sapic-destructor-nullary.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary.seen.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorNullary.deep _root_.SapicDestructorNullary.seen.deep :=
  SapicDestructorNullary.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary.seen.holds via SapicDestructorNullary.Replay.proof
