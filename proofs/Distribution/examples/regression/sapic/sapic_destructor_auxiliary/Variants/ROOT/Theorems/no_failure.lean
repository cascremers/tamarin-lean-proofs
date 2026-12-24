import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Variants.ROOT.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorAuxiliary_ROOT.no_failure` of `examples/regression/sapic/sapic-destructor-auxiliary+ROOT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary_ROOT.no_failure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorAuxiliary_ROOT.deep _root_.SapicDestructorAuxiliary_ROOT.no_failure.deep :=
  SapicDestructorAuxiliary_ROOT.no_failure_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary_ROOT.no_failure.holds via SapicDestructorAuxiliary_ROOT.no_failure_proof
