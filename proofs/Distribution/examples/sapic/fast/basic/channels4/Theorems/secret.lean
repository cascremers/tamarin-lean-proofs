import Distribution.examples.sapic.fast.basic.channels4.Proofs
import Distribution.examples.sapic.fast.basic.channels4.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelsTestOne.secret` of `examples/sapic/fast/basic/channels4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.channels4.secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelsTestOne.deep _root_.ChannelsTestOne.secret.deep :=
  ChannelsTestOne.secret.semantics_iff.2 ChannelsTestOne.secret_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.channels4.secret.holds via ChannelsTestOne.secret_proof
