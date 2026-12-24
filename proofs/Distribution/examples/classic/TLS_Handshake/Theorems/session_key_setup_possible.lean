import Distribution.examples.classic.TLS_Handshake.Replay.session_key_setup_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_Handshake.session_key_setup_possible` of `examples/classic/TLS_Handshake.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.classic.TLS_Handshake.session_key_setup_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_Handshake.deep _root_.TLS_Handshake.session_key_setup_possible.deep :=
  TLS_Handshake.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.classic.TLS_Handshake.session_key_setup_possible.holds via TLS_Handshake.Replay.proof
