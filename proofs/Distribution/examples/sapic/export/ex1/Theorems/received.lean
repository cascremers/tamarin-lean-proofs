import Distribution.examples.sapic.export.ex1.Replay.received
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelsTestOne.received` of `examples/sapic/export/ex1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.ex1.received.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelsTestOne.deep _root_.ChannelsTestOne.received.deep :=
  ChannelsTestOne.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.ex1.received.holds via ChannelsTestOne.Replay.proof
