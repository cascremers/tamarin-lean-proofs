import Distribution.examples.regression.trace.sapic_destructor_nullary.Variants.PROGRESS.Replay.mismatch
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorNullary_PROGRESS.mismatch` of `examples/regression/trace/sapic-destructor-nullary+PROGRESS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary_PROGRESS.mismatch.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorNullary_PROGRESS.deep _root_.SapicDestructorNullary_PROGRESS.mismatch.deep :=
  SapicDestructorNullary_PROGRESS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary_PROGRESS.mismatch.holds via SapicDestructorNullary_PROGRESS.Replay.proof
