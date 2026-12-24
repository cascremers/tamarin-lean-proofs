import Distribution.manual.code.ChannelExample_conf.Replay.nonce_secret_receiver
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample_conf.nonce_secret_receiver` of `manual/code/ChannelExample_conf.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample_conf.nonce_secret_receiver.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample_conf.deep _root_.ChannelExample_conf.nonce_secret_receiver.deep :=
  ChannelExample_conf.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample_conf.nonce_secret_receiver.fails via ChannelExample_conf.Replay.refutation
