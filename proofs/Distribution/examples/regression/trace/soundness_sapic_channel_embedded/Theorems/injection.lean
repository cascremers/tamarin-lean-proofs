import Distribution.examples.regression.trace.soundness_sapic_channel_embedded.Replay.injection
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicChannelEmbedded.injection` of `examples/regression/trace/soundness-sapic-channel-embedded.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_embedded.injection.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicChannelEmbedded.deep _root_.SoundnessSapicChannelEmbedded.injection.deep :=
  SoundnessSapicChannelEmbedded.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_embedded.injection.holds via SoundnessSapicChannelEmbedded.Replay.proof
