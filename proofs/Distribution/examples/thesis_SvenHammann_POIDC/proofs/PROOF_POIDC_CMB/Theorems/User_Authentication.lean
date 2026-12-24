import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_CMB.PrivateLoginCombinedPrintedProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_CMB.User_Authentication` of `examples/thesis-SvenHammann-POIDC/proofs/PROOF_POIDC_CMB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_CMB.User_Authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_CMB.deep _root_.POIDC_CMB.User_Authentication.deep :=
  POIDC_CMB.User_Authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_CMB.User_Authentication.holds via POIDC_CMB.User_Authentication_proof
