import Distribution.manual.code.ChannelExample_conf.Replay.message_authentication
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample_conf.message_authentication` of `manual/code/ChannelExample_conf.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample_conf.message_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample_conf.deep _root_.ChannelExample_conf.message_authentication.deep :=
  ChannelExample_conf.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample_conf.message_authentication.fails via ChannelExample_conf.Replay.refutation
