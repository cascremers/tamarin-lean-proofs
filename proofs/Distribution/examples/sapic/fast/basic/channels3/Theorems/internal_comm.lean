import Distribution.examples.sapic.fast.basic.channels3.Replay.internal_comm
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelsTestThree.internal_comm` of `examples/sapic/fast/basic/channels3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.channels3.internal_comm.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelsTestThree.deep _root_.ChannelsTestThree.internal_comm.deep :=
  ChannelsTestThree.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.channels3.internal_comm.holds via ChannelsTestThree.Replay.proof
