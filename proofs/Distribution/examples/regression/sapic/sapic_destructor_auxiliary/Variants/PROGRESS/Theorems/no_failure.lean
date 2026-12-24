import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Variants.PROGRESS.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorAuxiliary_PROGRESS.no_failure` of `examples/regression/sapic/sapic-destructor-auxiliary+PROGRESS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary_PROGRESS.no_failure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorAuxiliary_PROGRESS.deep _root_.SapicDestructorAuxiliary_PROGRESS.no_failure.deep :=
  SapicDestructorAuxiliary_PROGRESS.no_failure_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary_PROGRESS.no_failure.holds via SapicDestructorAuxiliary_PROGRESS.no_failure_proof
