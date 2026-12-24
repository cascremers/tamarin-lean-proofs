import External.tls13_draft21.proofs.secret_helpers_misc.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TLS_13_secret_helpers.posths_rms_weak` of `corpus-large/tls13-draft21/proofs/secret_helpers.misc.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_misc.posths_rms_weak.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.posths_rms_weak.deep :=
  TLS_13_secret_helpers.posths_rms_weak.proof
#semantics_holds_axioms TamarinProofs.Large.tls13_draft21.proofs.secret_helpers_misc.posths_rms_weak.holds via TLS_13_secret_helpers.posths_rms_weak.proof
