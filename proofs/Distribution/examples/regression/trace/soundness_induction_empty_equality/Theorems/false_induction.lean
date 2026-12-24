import Distribution.examples.regression.trace.soundness_induction_empty_equality.Replay.false_induction
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessInductionEmptyEquality.false_induction` of `examples/regression/trace/soundness-induction-empty-equality.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.false_induction.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessInductionEmptyEquality.deep _root_.SoundnessInductionEmptyEquality.false_induction.deep :=
  SoundnessInductionEmptyEquality.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.false_induction.fails via SoundnessInductionEmptyEquality.Replay.refutation
