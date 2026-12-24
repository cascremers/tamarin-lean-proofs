import Distribution.examples.features.auto_sources.tamarin_repo.thesis_SvenHammann_POIDC.OIDC_Implicit_without_SL.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_Implicit.User_Authentication` of `examples/features/auto-sources/tamarin-repo/thesis-SvenHammann-POIDC/OIDC_Implicit-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.thesis_SvenHammann_POIDC.OIDC_Implicit_without_SL.User_Authentication.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_Implicit.deep _root_.OIDC_Implicit.User_Authentication.deep :=
  OIDC_Implicit.User_Authentication_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.thesis_SvenHammann_POIDC.OIDC_Implicit_without_SL.User_Authentication.holds via OIDC_Implicit.User_Authentication_proof
