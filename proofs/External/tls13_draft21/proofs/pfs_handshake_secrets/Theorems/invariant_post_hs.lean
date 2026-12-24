import External.tls13_draft21.proofs.pfs_handshake_secrets.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secret_helpers.invariant_post_hs` of `corpus-large/tls13-draft21/proofs/pfs_handshake_secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.pfs_handshake_secrets.invariant_post_hs.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.invariant_post_hs.deep :=
  TLS_13_secret_helpers.invariant_post_hs.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.pfs_handshake_secrets.invariant_post_hs.holds via TLS_13_secret_helpers.invariant_post_hs.proof
