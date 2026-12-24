import Distribution.examples.regression.trace.soundness_sapic_destructor_variable_clash.Replay.no_dec
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorVariableClash.no_dec` of `examples/regression/trace/soundness-sapic-destructor-variable-clash.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_variable_clash.no_dec.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorVariableClash.deep _root_.SoundnessSapicDestructorVariableClash.no_dec.deep :=
  SoundnessSapicDestructorVariableClash.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_variable_clash.no_dec.fails via SoundnessSapicDestructorVariableClash.Replay.refutation
