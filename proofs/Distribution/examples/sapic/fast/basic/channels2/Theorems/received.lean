import Distribution.examples.sapic.fast.basic.channels2.Proofs
import Distribution.examples.sapic.fast.basic.channels2.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelTestTwo.received` of `examples/sapic/fast/basic/channels2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.channels2.received.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelTestTwo.deep _root_.ChannelTestTwo.received.deep :=
  ChannelTestTwo.received.semantics_iff.2 ChannelTestTwo.received_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.channels2.received.holds via ChannelTestTwo.received_proof
