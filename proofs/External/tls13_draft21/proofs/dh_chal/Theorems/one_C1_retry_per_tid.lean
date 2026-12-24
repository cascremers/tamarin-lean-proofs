import External.tls13_draft21.proofs.dh_chal.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_dh_chal.one_C1_retry_per_tid` of `corpus-large/tls13-draft21/proofs/dh_chal.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.dh_chal.one_C1_retry_per_tid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_dh_chal.deep _root_.TLS_13_dh_chal.one_C1_retry_per_tid.deep :=
  TLS_13_dh_chal.one_C1_retry_per_tid.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.dh_chal.one_C1_retry_per_tid.holds via TLS_13_dh_chal.one_C1_retry_per_tid.proof
