import Distribution.examples.thesis_SvenHammann_POIDC.POIDC_enc_U.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_enc_U.User_Authentication` of `examples/thesis-SvenHammann-POIDC/POIDC_enc_U.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.POIDC_enc_U.User_Authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_enc_U.deep _root_.POIDC_enc_U.User_Authentication.deep :=
  POIDC_enc_U.User_Authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.POIDC_enc_U.User_Authentication.holds via POIDC_enc_U.User_Authentication_proof
