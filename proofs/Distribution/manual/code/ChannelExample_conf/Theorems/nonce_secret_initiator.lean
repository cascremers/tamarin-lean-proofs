import Distribution.manual.code.ChannelExample_conf.Proofs
import Distribution.manual.code.ChannelExample_conf.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample_conf.nonce_secret_initiator` of `manual/code/ChannelExample_conf.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample_conf.nonce_secret_initiator.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample_conf.deep _root_.ChannelExample_conf.nonce_secret_initiator.deep :=
  ChannelExample_conf.nonce_secret_initiator.semantics_iff.2 ChannelExample_conf.nonce_secret_initiator_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample_conf.nonce_secret_initiator.holds via ChannelExample_conf.nonce_secret_initiator_proof
