import Distribution.examples.regression.trace.sapic_destructor_nullary.Proofs
import Generated.Correspondence.Distribution.examples.regression.trace.sapic_destructor_nullary.Theory
import TamarinDyLean.SemanticsHolds

/-- `SapicDestructorNullary.no_wrong` of `examples/regression/trace/sapic-destructor-nullary.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary.no_wrong.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorNullary.deep _root_.SapicDestructorNullary.no_wrong.deep :=
  SapicDestructorNullary.no_wrong.semantics_iff.2 SapicDestructorNullary.no_wrong_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.sapic_destructor_nullary.no_wrong.holds via SapicDestructorNullary.no_wrong_proof
