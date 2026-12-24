import External.tls13_draft21.proofs.injective_auth.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_lemmas.unique_session_keys` of `corpus-large/tls13-draft21/proofs/injective_auth.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.injective_auth.unique_session_keys.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.unique_session_keys.deep :=
  TLS_13_lemmas.unique_session_keys.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.injective_auth.unique_session_keys.holds via TLS_13_lemmas.unique_session_keys.proof
