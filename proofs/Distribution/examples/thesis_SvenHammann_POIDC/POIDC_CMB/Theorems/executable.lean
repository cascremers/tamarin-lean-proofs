import Distribution.examples.thesis_SvenHammann_POIDC.POIDC_CMB.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_CMB.executable` of `examples/thesis-SvenHammann-POIDC/POIDC_CMB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.POIDC_CMB.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_CMB.deep _root_.POIDC_CMB.executable.deep :=
  POIDC_CMB.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.POIDC_CMB.executable.holds via POIDC_CMB.Replay.proof
