import Distribution.examples.regression.trace.sapic_destructor_nullary.Replay.missing
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorNullary.missing` of `examples/regression/trace/sapic-destructor-nullary.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary.missing.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorNullary.deep _root_.SapicDestructorNullary.missing.deep :=
  SapicDestructorNullary.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary.missing.holds via SapicDestructorNullary.Replay.proof
