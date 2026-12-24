import Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_with_ClientSecret.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_CodeFlow_with_ClientSecret.executable` of `examples/thesis-SvenHammann-POIDC/OIDC_CodeFlow_with_ClientSecret.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_with_ClientSecret.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_CodeFlow_with_ClientSecret.deep _root_.OIDC_CodeFlow_with_ClientSecret.executable.deep :=
  OIDC_CodeFlow_with_ClientSecret.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.OIDC_CodeFlow_with_ClientSecret.executable.holds via OIDC_CodeFlow_with_ClientSecret.Replay.proof
