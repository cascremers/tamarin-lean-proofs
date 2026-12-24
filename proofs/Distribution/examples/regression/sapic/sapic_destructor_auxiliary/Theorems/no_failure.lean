import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Proofs
import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorAuxiliary.no_failure` of `examples/regression/sapic/sapic-destructor-auxiliary.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary.no_failure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorAuxiliary.deep _root_.SapicDestructorAuxiliary.no_failure.deep :=
  SapicDestructorAuxiliary.no_failure.semantics_iff.2 SapicDestructorAuxiliary.no_failure_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary.no_failure.holds via SapicDestructorAuxiliary.no_failure_proof
