import External.tls13_draft10.proof_partial_mutual_secrets.one_start_per_tid
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secrets.one_start_per_tid` of `corpus-large/tls13-draft10/proof-partial-mutual_secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.one_start_per_tid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secrets.deep _root_.TLS_13_secrets.one_start_per_tid.deep :=
  TLS_13_secrets.one_start_per_tid.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.one_start_per_tid.holds via TLS_13_secrets.one_start_per_tid.proof
