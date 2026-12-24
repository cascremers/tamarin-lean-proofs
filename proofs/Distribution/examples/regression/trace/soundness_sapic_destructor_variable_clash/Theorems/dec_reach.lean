import Distribution.examples.regression.trace.soundness_sapic_destructor_variable_clash.Replay.dec_reach
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorVariableClash.dec_reach` of `examples/regression/trace/soundness-sapic-destructor-variable-clash.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_variable_clash.dec_reach.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorVariableClash.deep _root_.SoundnessSapicDestructorVariableClash.dec_reach.deep :=
  SoundnessSapicDestructorVariableClash.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_variable_clash.dec_reach.holds via SoundnessSapicDestructorVariableClash.Replay.proof
