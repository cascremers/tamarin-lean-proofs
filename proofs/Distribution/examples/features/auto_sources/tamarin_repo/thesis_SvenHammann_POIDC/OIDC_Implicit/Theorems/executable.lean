import Distribution.examples.features.auto_sources.tamarin_repo.thesis_SvenHammann_POIDC.OIDC_Implicit.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_Implicit.executable` of `examples/features/auto-sources/tamarin-repo/thesis-SvenHammann-POIDC/OIDC_Implicit.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.thesis_SvenHammann_POIDC.OIDC_Implicit.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_Implicit.deep _root_.OIDC_Implicit.executable.deep :=
  OIDC_Implicit.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.thesis_SvenHammann_POIDC.OIDC_Implicit.executable.holds via OIDC_Implicit.Replay.proof
