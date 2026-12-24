import Distribution.examples.regression.trace.soundness_sapic_destructor_failure_chain.Replay.final_failure_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorFailureChain.final_failure_reachable` of `examples/regression/trace/soundness-sapic-destructor-failure-chain.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_failure_chain.final_failure_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorFailureChain.deep _root_.SoundnessSapicDestructorFailureChain.final_failure_reachable.deep :=
  SoundnessSapicDestructorFailureChain.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_failure_chain.final_failure_reachable.holds via SoundnessSapicDestructorFailureChain.Replay.proof
