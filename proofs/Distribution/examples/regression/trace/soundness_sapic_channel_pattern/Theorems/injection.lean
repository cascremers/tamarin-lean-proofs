import Distribution.examples.regression.trace.soundness_sapic_channel_pattern.Replay.injection
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicChannelPattern.injection` of `examples/regression/trace/soundness-sapic-channel-pattern.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_pattern.injection.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicChannelPattern.deep _root_.SoundnessSapicChannelPattern.injection.deep :=
  SoundnessSapicChannelPattern.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_pattern.injection.holds via SoundnessSapicChannelPattern.Replay.proof
