import Distribution.examples.thesis_SvenHammann_POIDC.Pairwise_POIDC_enc_A.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Pairwise_POIDC_enc_A.executable` of `examples/thesis-SvenHammann-POIDC/Pairwise_POIDC_enc_A.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.Pairwise_POIDC_enc_A.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Pairwise_POIDC_enc_A.deep _root_.Pairwise_POIDC_enc_A.executable.deep :=
  Pairwise_POIDC_enc_A.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.Pairwise_POIDC_enc_A.executable.holds via Pairwise_POIDC_enc_A.Replay.proof
