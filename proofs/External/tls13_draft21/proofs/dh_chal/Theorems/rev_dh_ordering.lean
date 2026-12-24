import External.tls13_draft21.proofs.dh_chal.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_dh_chal.rev_dh_ordering` of `corpus-large/tls13-draft21/proofs/dh_chal.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.dh_chal.rev_dh_ordering.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_dh_chal.deep _root_.TLS_13_dh_chal.rev_dh_ordering.deep :=
  TLS_13_dh_chal.rev_dh_ordering.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.dh_chal.rev_dh_ordering.holds via TLS_13_dh_chal.rev_dh_ordering.proof
