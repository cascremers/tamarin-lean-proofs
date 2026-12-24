import Distribution.examples.regression.trace.soundness_induction_empty_equality.Replay.false_direct
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessInductionEmptyEquality.false_direct` of `examples/regression/trace/soundness-induction-empty-equality.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.false_direct.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessInductionEmptyEquality.deep _root_.SoundnessInductionEmptyEquality.false_direct.deep :=
  SoundnessInductionEmptyEquality.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.false_direct.fails via SoundnessInductionEmptyEquality.Replay.refutation
