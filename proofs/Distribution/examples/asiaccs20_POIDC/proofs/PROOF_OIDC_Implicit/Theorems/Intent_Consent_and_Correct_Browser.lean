import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_Implicit.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_Implicit.Intent_Consent_and_Correct_Browser` of `examples/asiaccs20-POIDC/proofs/PROOF_OIDC_Implicit.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_Implicit.Intent_Consent_and_Correct_Browser.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_Implicit.deep _root_.OIDC_Implicit.Intent_Consent_and_Correct_Browser.deep :=
  OIDC_Implicit.Intent_Consent_and_Correct_Browser_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_Implicit.Intent_Consent_and_Correct_Browser.holds via OIDC_Implicit.Intent_Consent_and_Correct_Browser_proof
