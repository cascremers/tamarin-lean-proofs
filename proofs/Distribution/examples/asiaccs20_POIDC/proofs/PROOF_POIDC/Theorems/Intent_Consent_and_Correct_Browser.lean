import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC.PrivateLoginAsiaPrintedProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC.Intent_Consent_and_Correct_Browser` of `examples/asiaccs20-POIDC/proofs/PROOF_POIDC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC.Intent_Consent_and_Correct_Browser.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC.deep _root_.POIDC.Intent_Consent_and_Correct_Browser.deep :=
  POIDC.Intent_Consent_and_Correct_Browser_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC.Intent_Consent_and_Correct_Browser.holds via POIDC.Intent_Consent_and_Correct_Browser_proof
