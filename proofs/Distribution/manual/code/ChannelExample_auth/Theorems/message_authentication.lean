import Distribution.manual.code.ChannelExample_auth.Proofs
import Distribution.manual.code.ChannelExample_auth.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample_auth.message_authentication` of `manual/code/ChannelExample_auth.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample_auth.message_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample_auth.deep _root_.ChannelExample_auth.message_authentication.deep :=
  ChannelExample_auth.message_authentication.semantics_iff.2 ChannelExample_auth.message_authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample_auth.message_authentication.holds via ChannelExample_auth.message_authentication_proof
