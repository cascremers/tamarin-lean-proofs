import Distribution.examples.regression.trace.soundness_sapic_state_equivalent_key.Replay.deletion_reaches_else
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateEquivalentKey.deletion_reaches_else` of `examples/regression/trace/soundness-sapic-state-equivalent-key.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_equivalent_key.deletion_reaches_else.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateEquivalentKey.deep _root_.SoundnessSapicStateEquivalentKey.deletion_reaches_else.deep :=
  SoundnessSapicStateEquivalentKey.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_equivalent_key.deletion_reaches_else.holds via SoundnessSapicStateEquivalentKey.Replay.proof
