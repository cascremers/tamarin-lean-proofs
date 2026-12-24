import External.tls13_draft21.proofs.secret_helpers_misc.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secret_helpers.rev_dh_before_hs` of `corpus-large/tls13-draft21/proofs/secret_helpers.misc.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_misc.rev_dh_before_hs.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.rev_dh_before_hs.deep :=
  TLS_13_secret_helpers.rev_dh_before_hs.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_misc.rev_dh_before_hs.holds via TLS_13_secret_helpers.rev_dh_before_hs.proof
