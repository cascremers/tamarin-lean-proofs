import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_Pairwise_POIDC_H.ThesisPairwisePOIDCHPrintedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Pairwise_POIDC_H.executable` of `examples/thesis-SvenHammann-POIDC/proofs/PROOF_Pairwise_POIDC_H.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_Pairwise_POIDC_H.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Pairwise_POIDC_H.deep _root_.Pairwise_POIDC_H.executable.deep :=
  Pairwise_POIDC_H.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_Pairwise_POIDC_H.executable.holds via Pairwise_POIDC_H.Replay.executable_proof
