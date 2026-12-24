import Distribution.examples.regression.trace.soundness_sapic_state_alias.Replay.alias_read
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateAlias.alias_read` of `examples/regression/trace/soundness-sapic-state-alias.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_alias.alias_read.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateAlias.deep _root_.SoundnessSapicStateAlias.alias_read.deep :=
  SoundnessSapicStateAlias.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_alias.alias_read.holds via SoundnessSapicStateAlias.Replay.proof
