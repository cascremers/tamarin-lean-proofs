import Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.Replay.accept
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelsTestOne.accept` of `examples/sapic/fast/feature-secret-channel/secret-channel.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.accept.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelsTestOne.deep _root_.ChannelsTestOne.accept.deep :=
  ChannelsTestOne.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.accept.holds via ChannelsTestOne.Replay.proof
