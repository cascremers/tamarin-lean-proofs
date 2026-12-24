import Distribution.examples.regression.trace.soundness_sapic_state_parallel_boundaries.Replay.repeated_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateParallelBoundaries.repeated_reachable` of `examples/regression/trace/soundness-sapic-state-parallel-boundaries.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_parallel_boundaries.repeated_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateParallelBoundaries.deep _root_.SoundnessSapicStateParallelBoundaries.repeated_reachable.deep :=
  SoundnessSapicStateParallelBoundaries.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_parallel_boundaries.repeated_reachable.holds via SoundnessSapicStateParallelBoundaries.Replay.proof
