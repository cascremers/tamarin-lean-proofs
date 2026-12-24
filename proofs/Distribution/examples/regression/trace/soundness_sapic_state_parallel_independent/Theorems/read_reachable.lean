import Distribution.examples.regression.trace.soundness_sapic_state_parallel_independent.Replay.read_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateParallelIndependent.read_reachable` of `examples/regression/trace/soundness-sapic-state-parallel-independent.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_parallel_independent.read_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateParallelIndependent.deep _root_.SoundnessSapicStateParallelIndependent.read_reachable.deep :=
  SoundnessSapicStateParallelIndependent.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_parallel_independent.read_reachable.holds via SoundnessSapicStateParallelIndependent.Replay.proof
