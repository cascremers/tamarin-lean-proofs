import Distribution.examples.regression.trace.soundness_sapic_channel_alias.Replay.injection
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicChannelAlias.injection` of `examples/regression/trace/soundness-sapic-channel-alias.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_alias.injection.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicChannelAlias.deep _root_.SoundnessSapicChannelAlias.injection.deep :=
  SoundnessSapicChannelAlias.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_alias.injection.holds via SoundnessSapicChannelAlias.Replay.proof
