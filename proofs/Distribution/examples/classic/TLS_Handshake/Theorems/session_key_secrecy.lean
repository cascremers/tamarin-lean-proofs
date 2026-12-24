import Distribution.examples.classic.TLS_Handshake.TLSHandshakeProofs
import Distribution.examples.classic.TLS_Handshake.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_Handshake.session_key_secrecy` of `examples/classic/TLS_Handshake.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.classic.TLS_Handshake.session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_Handshake.deep _root_.TLS_Handshake.session_key_secrecy.deep :=
  TLS_Handshake.session_key_secrecy.semantics_iff.2 TLS_Handshake.session_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.classic.TLS_Handshake.session_key_secrecy.holds via TLS_Handshake.session_key_secrecy_proof
