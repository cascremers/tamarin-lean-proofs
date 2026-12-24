import Distribution.examples.regression.trace.soundness_sapic_channel_pattern.Replay.only_ok
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicChannelPattern.only_ok` of `examples/regression/trace/soundness-sapic-channel-pattern.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_pattern.only_ok.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicChannelPattern.deep _root_.SoundnessSapicChannelPattern.only_ok.deep :=
  SoundnessSapicChannelPattern.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_pattern.only_ok.fails via SoundnessSapicChannelPattern.Replay.refutation
