import Distribution.examples.sapic.fast.basic.reliable_channel.Replay.A_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `reliableChannels.A_possible` of `examples/sapic/fast/basic/reliable-channel.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.reliable_channel.A_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.reliableChannels.deep _root_.reliableChannels.A_possible.deep :=
  reliableChannels.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.reliable_channel.A_possible.holds via reliableChannels.Replay.proof
