import Distribution.examples.thesis_SvenHammann_POIDC.POIDC_enc_U.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_enc_U.executable` of `examples/thesis-SvenHammann-POIDC/POIDC_enc_U.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.POIDC_enc_U.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_enc_U.deep _root_.POIDC_enc_U.executable.deep :=
  POIDC_enc_U.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.POIDC_enc_U.executable.holds via POIDC_enc_U.Replay.proof
