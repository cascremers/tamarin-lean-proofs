import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC_pairwise.PairwiseLoginAsiaPrintedProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_pairwise.Intent_Consent_and_Correct_Browser` of `examples/asiaccs20-POIDC/proofs/PROOF_POIDC_pairwise.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC_pairwise.Intent_Consent_and_Correct_Browser.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_pairwise.deep _root_.POIDC_pairwise.Intent_Consent_and_Correct_Browser.deep :=
  POIDC_pairwise.Intent_Consent_and_Correct_Browser_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC_pairwise.Intent_Consent_and_Correct_Browser.holds via POIDC_pairwise.Intent_Consent_and_Correct_Browser_proof
