import Distribution.examples.regression.trace.soundness_sapic_state_equivalent_key.Replay.setup_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateEquivalentKey.setup_reachable` of `examples/regression/trace/soundness-sapic-state-equivalent-key.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_equivalent_key.setup_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateEquivalentKey.deep _root_.SoundnessSapicStateEquivalentKey.setup_reachable.deep :=
  SoundnessSapicStateEquivalentKey.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_equivalent_key.setup_reachable.holds via SoundnessSapicStateEquivalentKey.Replay.proof
