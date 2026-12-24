import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_A.ThesisPOIDCencAPrintedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_enc_A.executable` of `examples/thesis-SvenHammann-POIDC/proofs/PROOF_POIDC_enc_A.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_A.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_enc_A.deep _root_.POIDC_enc_A.executable.deep :=
  POIDC_enc_A.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_A.executable.holds via POIDC_enc_A.Replay.executable_proof
