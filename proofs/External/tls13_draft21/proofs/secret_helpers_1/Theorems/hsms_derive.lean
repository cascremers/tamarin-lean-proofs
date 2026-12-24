import External.tls13_draft21.proofs.secret_helpers_1.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secret_helpers.hsms_derive` of `corpus-large/tls13-draft21/proofs/secret_helpers.1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_1.hsms_derive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.hsms_derive.deep :=
  TLS_13_secret_helpers.hsms_derive.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_1.hsms_derive.holds via TLS_13_secret_helpers.hsms_derive.proof
