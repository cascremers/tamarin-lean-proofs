import Distribution.examples.regression.sapic.sapic_destructor_auxiliary.Variants.ROOT.Replay.seen
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicDestructorAuxiliary_ROOT.seen` of `examples/regression/sapic/sapic-destructor-auxiliary+ROOT.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary_ROOT.seen.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicDestructorAuxiliary_ROOT.deep _root_.SapicDestructorAuxiliary_ROOT.seen.deep :=
  SapicDestructorAuxiliary_ROOT.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_destructor_auxiliary_ROOT.seen.holds via SapicDestructorAuxiliary_ROOT.Replay.proof
