import Distribution.examples.regression.trace.sapic_destructor_nullary.Variants.PROGRESS.Replay.nested
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorNullary_PROGRESS.nested` of `examples/regression/trace/sapic-destructor-nullary+PROGRESS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary_PROGRESS.nested.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorNullary_PROGRESS.deep _root_.SapicDestructorNullary_PROGRESS.nested.deep :=
  SapicDestructorNullary_PROGRESS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary_PROGRESS.nested.holds via SapicDestructorNullary_PROGRESS.Replay.proof
