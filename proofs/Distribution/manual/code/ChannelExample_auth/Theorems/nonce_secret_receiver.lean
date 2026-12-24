import Distribution.manual.code.ChannelExample_auth.Replay.nonce_secret_receiver
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample_auth.nonce_secret_receiver` of `manual/code/ChannelExample_auth.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample_auth.nonce_secret_receiver.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample_auth.deep _root_.ChannelExample_auth.nonce_secret_receiver.deep :=
  ChannelExample_auth.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample_auth.nonce_secret_receiver.fails via ChannelExample_auth.Replay.refutation
