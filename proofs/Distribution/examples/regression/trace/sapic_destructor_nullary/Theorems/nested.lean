import Distribution.examples.regression.trace.sapic_destructor_nullary.Replay.nested
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorNullary.nested` of `examples/regression/trace/sapic-destructor-nullary.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary.nested.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorNullary.deep _root_.SapicDestructorNullary.nested.deep :=
  SapicDestructorNullary.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary.nested.holds via SapicDestructorNullary.Replay.proof
