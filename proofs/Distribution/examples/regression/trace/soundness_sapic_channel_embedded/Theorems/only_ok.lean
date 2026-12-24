import Distribution.examples.regression.trace.soundness_sapic_channel_embedded.Replay.only_ok
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicChannelEmbedded.only_ok` of `examples/regression/trace/soundness-sapic-channel-embedded.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_embedded.only_ok.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicChannelEmbedded.deep _root_.SoundnessSapicChannelEmbedded.only_ok.deep :=
  SoundnessSapicChannelEmbedded.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_embedded.only_ok.fails via SoundnessSapicChannelEmbedded.Replay.refutation
