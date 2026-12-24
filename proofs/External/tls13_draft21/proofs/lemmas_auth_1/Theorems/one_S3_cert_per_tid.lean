import External.tls13_draft21.proofs.lemmas_auth_1.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_lemmas.one_S3_cert_per_tid` of `corpus-large/tls13-draft21/proofs/lemmas_auth.1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.lemmas_auth_1.one_S3_cert_per_tid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.one_S3_cert_per_tid.deep :=
  TLS_13_lemmas.one_S3_cert_per_tid.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.lemmas_auth_1.one_S3_cert_per_tid.holds via TLS_13_lemmas.one_S3_cert_per_tid.proof
