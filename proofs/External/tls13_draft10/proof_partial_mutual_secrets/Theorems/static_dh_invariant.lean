import External.tls13_draft10.proof_partial_mutual_secrets.static_dh_invariant
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secrets.static_dh_invariant` of `corpus-large/tls13-draft10/proof-partial-mutual_secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.static_dh_invariant.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secrets.deep _root_.TLS_13_secrets.static_dh_invariant.deep :=
  TLS_13_secrets.static_dh_invariant.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.static_dh_invariant.holds via TLS_13_secrets.static_dh_invariant.proof
