import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Replay.nested_fails
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructors.nested_fails` of `examples/regression/trace/soundness-sapic-nested-destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.nested_fails.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructors.deep _root_.SoundnessSapicNestedDestructors.nested_fails.deep :=
  SoundnessSapicNestedDestructors.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructors.nested_fails.holds via SoundnessSapicNestedDestructors.Replay.proof
