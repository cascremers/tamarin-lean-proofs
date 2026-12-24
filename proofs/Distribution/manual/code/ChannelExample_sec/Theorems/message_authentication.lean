import Distribution.manual.code.ChannelExample_sec.Proofs
import Distribution.manual.code.ChannelExample_sec.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ChannelExample_sec.message_authentication` of `manual/code/ChannelExample_sec.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.ChannelExample_sec.message_authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ChannelExample_sec.deep _root_.ChannelExample_sec.message_authentication.deep :=
  ChannelExample_sec.message_authentication.semantics_iff.2 ChannelExample_sec.message_authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.ChannelExample_sec.message_authentication.holds via ChannelExample_sec.message_authentication_proof
