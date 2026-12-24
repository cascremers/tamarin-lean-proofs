import Distribution.manual.code.ChannelExample_sec.Proofs
import Distribution.manual.code.ChannelExample_sec.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample_sec.nonce_secret_receiver` of `manual/code/ChannelExample_sec.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample_sec.nonce_secret_receiver.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample_sec.deep _root_.ChannelExample_sec.nonce_secret_receiver.deep :=
  ChannelExample_sec.nonce_secret_receiver.semantics_iff.2 ChannelExample_sec.nonce_secret_receiver_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample_sec.nonce_secret_receiver.holds via ChannelExample_sec.nonce_secret_receiver_proof
