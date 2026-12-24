import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Replay.seen
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorAuxiliary.seen` of `examples/regression/sapic/sapic-destructor-auxiliary.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary.seen.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorAuxiliary.deep _root_.SapicDestructorAuxiliary.seen.deep :=
  SapicDestructorAuxiliary.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary.seen.holds via SapicDestructorAuxiliary.Replay.proof
