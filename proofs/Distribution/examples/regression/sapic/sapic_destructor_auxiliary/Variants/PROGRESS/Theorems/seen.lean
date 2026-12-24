import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Variants.PROGRESS.Replay.seen
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorAuxiliary_PROGRESS.seen` of `examples/regression/sapic/sapic-destructor-auxiliary+PROGRESS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary_PROGRESS.seen.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorAuxiliary_PROGRESS.deep _root_.SapicDestructorAuxiliary_PROGRESS.seen.deep :=
  SapicDestructorAuxiliary_PROGRESS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary_PROGRESS.seen.holds via SapicDestructorAuxiliary_PROGRESS.Replay.proof
