import External.tls13_draft10.proof_partial_mutual_secrets.server_config_origin
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secrets.server_config_origin` of `corpus-large/tls13-draft10/proof-partial-mutual_secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.server_config_origin.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secrets.deep _root_.TLS_13_secrets.server_config_origin.deep :=
  TLS_13_secrets.server_config_origin.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.server_config_origin.holds via TLS_13_secrets.server_config_origin.proof
