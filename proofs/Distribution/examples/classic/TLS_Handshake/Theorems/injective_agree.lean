import Distribution.examples.classic.TLS_Handshake.TLSHandshakeAgreeProofs
import Distribution.examples.classic.TLS_Handshake.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_Handshake.injective_agree` of `examples/classic/TLS_Handshake.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.classic.TLS_Handshake.injective_agree.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_Handshake.deep _root_.TLS_Handshake.injective_agree.deep :=
  TLS_Handshake.injective_agree.semantics_iff.2 TLS_Handshake.injective_agree_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.classic.TLS_Handshake.injective_agree.holds via TLS_Handshake.injective_agree_proof
