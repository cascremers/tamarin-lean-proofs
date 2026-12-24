import External.tls13_draft21.proofs.secret_helpers_3.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secret_helpers.one_S3_cert_per_tid` of `corpus-large/tls13-draft21/proofs/secret_helpers.3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_3.one_S3_cert_per_tid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.one_S3_cert_per_tid.deep :=
  TLS_13_secret_helpers.one_S3_cert_per_tid.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_3.one_S3_cert_per_tid.holds via TLS_13_secret_helpers.one_S3_cert_per_tid.proof
