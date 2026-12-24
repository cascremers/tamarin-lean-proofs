import Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_no_ClientSecret.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_CodeFlow_no_ClientSecret.User_Authentication` of `examples/thesis-SvenHammann-POIDC/OIDC_CodeFlow_no_ClientSecret.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_no_ClientSecret.User_Authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_CodeFlow_no_ClientSecret.deep _root_.OIDC_CodeFlow_no_ClientSecret.User_Authentication.deep :=
  OIDC_CodeFlow_no_ClientSecret.User_Authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_no_ClientSecret.User_Authentication.holds via OIDC_CodeFlow_no_ClientSecret.User_Authentication_proof
