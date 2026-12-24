import Distribution.examples.thesis_SvenHammann_POIDC.POIDC_H.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_H.User_Authentication` of `examples/thesis-SvenHammann-POIDC/POIDC_H.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.POIDC_H.User_Authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_H.deep _root_.POIDC_H.User_Authentication.deep :=
  POIDC_H.User_Authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.POIDC_H.User_Authentication.holds via POIDC_H.User_Authentication_proof
