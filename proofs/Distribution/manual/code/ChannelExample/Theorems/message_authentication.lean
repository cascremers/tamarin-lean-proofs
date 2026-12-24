import Distribution.manual.code.ChannelExample.Replay.message_authentication
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample.message_authentication` of `manual/code/ChannelExample.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample.message_authentication.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample.deep _root_.ChannelExample.message_authentication.deep :=
  ChannelExample.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample.message_authentication.fails via ChannelExample.Replay.refutation
