import Distribution.examples.Tutorial.Proofs
import Distribution.examples.Tutorial.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Tutorial.Client_session_key_secrecy` of `examples/Tutorial.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.Tutorial.Client_session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Tutorial.deep _root_.Tutorial.Client_session_key_secrecy.deep :=
  Tutorial.Client_session_key_secrecy.semantics_iff.2 Tutorial.client_session_key_secrecy
#semantics_holds_axioms TamarinProofs.Distribution.examples.Tutorial.Client_session_key_secrecy.holds via Tutorial.client_session_key_secrecy
