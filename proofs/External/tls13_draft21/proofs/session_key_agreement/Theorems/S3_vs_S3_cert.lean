import External.tls13_draft21.proofs.session_key_agreement.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_lemmas.S3_vs_S3_cert` of `corpus-large/tls13-draft21/proofs/session_key_agreement.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.session_key_agreement.S3_vs_S3_cert.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.S3_vs_S3_cert.deep :=
  TLS_13_lemmas.S3_vs_S3_cert.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.session_key_agreement.S3_vs_S3_cert.holds via TLS_13_lemmas.S3_vs_S3_cert.proof
