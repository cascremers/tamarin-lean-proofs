import Distribution.manual.code.ChannelExample.Replay.nonce_secret_initiator
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample.nonce_secret_initiator` of `manual/code/ChannelExample.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample.nonce_secret_initiator.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample.deep _root_.ChannelExample.nonce_secret_initiator.deep :=
  ChannelExample.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample.nonce_secret_initiator.fails via ChannelExample.Replay.refutation
