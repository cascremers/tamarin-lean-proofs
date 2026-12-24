import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Replay.left_fails
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructors.left_fails` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.left_fails.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructors.deep _root_.SoundnessSapicNestedDestructors.left_fails.deep :=
  SoundnessSapicNestedDestructors.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.left_fails.holds via SoundnessSapicNestedDestructors.Replay.proof
