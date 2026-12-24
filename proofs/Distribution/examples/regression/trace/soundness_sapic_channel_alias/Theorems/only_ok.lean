import Distribution.examples.regression.trace.soundness_sapic_channel_alias.Replay.only_ok
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicChannelAlias.only_ok` of `examples/regression/trace/soundness-sapic-channel-alias.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_alias.only_ok.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicChannelAlias.deep _root_.SoundnessSapicChannelAlias.only_ok.deep :=
  SoundnessSapicChannelAlias.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_channel_alias.only_ok.fails via SoundnessSapicChannelAlias.Replay.refutation
