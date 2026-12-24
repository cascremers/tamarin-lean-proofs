import Distribution.examples.sapic.fast.basic.reliable_channel.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.basic.reliable_channel.Theory
import TamarinDyLean.SemanticsHolds

/-- `reliableChannels.A_once` of `examples/sapic/fast/basic/reliable-channel.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.reliable_channel.A_once.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.reliableChannels.deep _root_.reliableChannels.A_once.deep :=
  reliableChannels.A_once.semantics_iff.2 reliableChannels.A_once_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.reliable_channel.A_once.holds via reliableChannels.A_once_proof
