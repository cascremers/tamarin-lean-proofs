import Distribution.examples.sapic.fast.basic.reliable_channel.Replay.B_multiple
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `reliableChannels.B_multiple` of `examples/sapic/fast/basic/reliable-channel.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.reliable_channel.B_multiple.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.reliableChannels.deep _root_.reliableChannels.B_multiple.deep :=
  reliableChannels.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.reliable_channel.B_multiple.holds via reliableChannels.Replay.proof
