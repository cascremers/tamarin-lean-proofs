import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_CodeFlow_with_ClientSecret.AsiaCCS20OIDCCodeFlowwithClientSecretPrintedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_CodeFlow_with_ClientSecret.executable` of `examples/asiaccs20-POIDC/proofs/PROOF_OIDC_CodeFlow_with_ClientSecret.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_CodeFlow_with_ClientSecret.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_CodeFlow_with_ClientSecret.deep _root_.OIDC_CodeFlow_with_ClientSecret.executable.deep :=
  OIDC_CodeFlow_with_ClientSecret.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_CodeFlow_with_ClientSecret.executable.holds via OIDC_CodeFlow_with_ClientSecret.Replay.executable_proof
