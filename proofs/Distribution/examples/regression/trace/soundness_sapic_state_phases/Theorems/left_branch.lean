import Distribution.examples.regression.trace.soundness_sapic_state_phases.Replay.left_branch
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStatePhases.left_branch` of `examples/regression/trace/soundness-sapic-state-phases.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.left_branch.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStatePhases.deep _root_.SoundnessSapicStatePhases.left_branch.deep :=
  SoundnessSapicStatePhases.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.left_branch.holds via SoundnessSapicStatePhases.Replay.proof
