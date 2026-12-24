import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_U.ThesisPOIDCencUPrintedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_enc_U.executable` of `examples/thesis-SvenHammann-POIDC/proofs/PROOF_POIDC_enc_U.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_U.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_enc_U.deep _root_.POIDC_enc_U.executable.deep :=
  POIDC_enc_U.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_enc_U.executable.holds via POIDC_enc_U.Replay.executable_proof
