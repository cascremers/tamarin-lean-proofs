import External.tls13_draft21.proofs.lemmas_auth_1.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_lemmas.session_key_agreement` of `corpus-large/tls13-draft21/proofs/lemmas_auth.1.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.lemmas_auth_1.session_key_agreement.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.session_key_agreement.deep :=
  TLS_13_lemmas.session_key_agreement.refutation
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.lemmas_auth_1.session_key_agreement.fails via TLS_13_lemmas.session_key_agreement.refutation
