import Distribution.examples.regression.trace.soundness_sapic_state_parallel_independent.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_parallel_independent.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateParallelIndependent.latest` of `examples/regression/trace/soundness-sapic-state-parallel-independent.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_parallel_independent.latest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateParallelIndependent.deep _root_.SoundnessSapicStateParallelIndependent.latest.deep :=
  SoundnessSapicStateParallelIndependent.latest.semantics_iff.2 SoundnessSapicStateParallelIndependent.latest_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_parallel_independent.latest.holds via SoundnessSapicStateParallelIndependent.latest_proof
