import External.tls13_draft21.proofs.dh_chal.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_dh_chal.one_dh_per_x` of `corpus-large/tls13-draft21/proofs/dh_chal.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.dh_chal.one_dh_per_x.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_dh_chal.deep _root_.TLS_13_dh_chal.one_dh_per_x.deep :=
  TLS_13_dh_chal.one_dh_per_x.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.dh_chal.one_dh_per_x.holds via TLS_13_dh_chal.one_dh_per_x.proof
