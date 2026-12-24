import External.tls13_draft21.proofs.pfs_handshake_secrets.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secret_helpers.matching_rms_actors` of `corpus-large/tls13-draft21/proofs/pfs_handshake_secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.pfs_handshake_secrets.matching_rms_actors.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.matching_rms_actors.deep :=
  TLS_13_secret_helpers.matching_rms_actors.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.pfs_handshake_secrets.matching_rms_actors.holds via TLS_13_secret_helpers.matching_rms_actors.proof
