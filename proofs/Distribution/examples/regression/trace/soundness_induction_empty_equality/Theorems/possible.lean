import Distribution.examples.regression.trace.soundness_induction_empty_equality.Replay.possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessInductionEmptyEquality.possible` of `examples/regression/trace/soundness-induction-empty-equality.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessInductionEmptyEquality.deep _root_.SoundnessInductionEmptyEquality.possible.deep :=
  SoundnessInductionEmptyEquality.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.possible.holds via SoundnessInductionEmptyEquality.Replay.proof
