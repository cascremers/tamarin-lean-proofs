import Distribution.examples.regression.trace.sapic_destructor_nullary.Variants.PROGRESS.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorNullary_PROGRESS.no_wrong` of `examples/regression/trace/sapic-destructor-nullary+PROGRESS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary_PROGRESS.no_wrong.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorNullary_PROGRESS.deep _root_.SapicDestructorNullary_PROGRESS.no_wrong.deep :=
  SapicDestructorNullary_PROGRESS.no_wrong_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary_PROGRESS.no_wrong.holds via SapicDestructorNullary_PROGRESS.no_wrong_proof
