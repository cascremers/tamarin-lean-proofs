import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_OIDC_CodeFlow_no_ClientSecret.ThesisOIDCCodeFlownoClientSecretPrintedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_CodeFlow_no_ClientSecret.executable` of `examples/thesis-SvenHammann-POIDC/proofs/PROOF_OIDC_CodeFlow_no_ClientSecret.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_OIDC_CodeFlow_no_ClientSecret.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_CodeFlow_no_ClientSecret.deep _root_.OIDC_CodeFlow_no_ClientSecret.executable.deep :=
  OIDC_CodeFlow_no_ClientSecret.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_OIDC_CodeFlow_no_ClientSecret.executable.holds via OIDC_CodeFlow_no_ClientSecret.Replay.executable_proof
