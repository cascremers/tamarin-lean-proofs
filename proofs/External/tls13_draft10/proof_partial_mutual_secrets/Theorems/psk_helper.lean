import External.tls13_draft10.proof_partial_mutual_secrets.psk_helper
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secrets.psk_helper` of `corpus-large/tls13-draft10/proof-partial-mutual_secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.psk_helper.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secrets.deep _root_.TLS_13_secrets.psk_helper.deep :=
  TLS_13_secrets.psk_helper.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.psk_helper.holds via TLS_13_secrets.psk_helper.proof
