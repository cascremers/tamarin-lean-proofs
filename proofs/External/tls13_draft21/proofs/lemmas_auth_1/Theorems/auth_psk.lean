import External.tls13_draft21.proofs.lemmas_auth_1.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_lemmas.auth_psk` of `corpus-large/tls13-draft21/proofs/lemmas_auth.1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.lemmas_auth_1.auth_psk.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.auth_psk.deep :=
  TLS_13_lemmas.auth_psk.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.lemmas_auth_1.auth_psk.holds via TLS_13_lemmas.auth_psk.proof
