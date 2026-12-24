import Distribution.examples.regression.trace.soundness_sapic_nested_destructor_failure_chain.Replay.finished
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructorFailureChain.finished` of `examples/regression/trace/soundness-sapic-nested-destructor-failure-chain.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructor_failure_chain.finished.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructorFailureChain.deep _root_.SoundnessSapicNestedDestructorFailureChain.finished.deep :=
  SoundnessSapicNestedDestructorFailureChain.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructor_failure_chain.finished.holds via SoundnessSapicNestedDestructorFailureChain.Replay.proof
