import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_Implicit.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OIDC_Implicit.executable` of `examples/asiaccs20-POIDC/proofs/PROOF_OIDC_Implicit.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_Implicit.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OIDC_Implicit.deep _root_.OIDC_Implicit.executable.deep :=
  OIDC_Implicit.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_OIDC_Implicit.executable.holds via OIDC_Implicit.Replay.proof
