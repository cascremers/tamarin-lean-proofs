import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Replay.pattern_fails
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructors.pattern_fails` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.pattern_fails.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructors.deep _root_.SoundnessSapicNestedDestructors.pattern_fails.deep :=
  SoundnessSapicNestedDestructors.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.pattern_fails.holds via SoundnessSapicNestedDestructors.Replay.proof
