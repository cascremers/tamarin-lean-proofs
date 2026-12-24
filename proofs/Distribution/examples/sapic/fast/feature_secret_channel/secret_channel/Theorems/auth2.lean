import Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.Proofs
import Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelsTestOne.auth2` of `examples/sapic/fast/feature-secret-channel/secret-channel.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.auth2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelsTestOne.deep _root_.ChannelsTestOne.auth2.deep :=
  ChannelsTestOne.auth2.semantics_iff.2 ChannelsTestOne.auth2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_secret_channel.secret_channel.auth2.holds via ChannelsTestOne.auth2_proof
