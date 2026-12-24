import Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC_pairwise.AsiaCCS20POIDCpairwisePrintedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_pairwise.executable` of `examples/asiaccs20-POIDC/proofs/PROOF_POIDC_pairwise.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC_pairwise.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_pairwise.deep _root_.POIDC_pairwise.executable.deep :=
  POIDC_pairwise.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_POIDC.proofs.PROOF_POIDC_pairwise.executable.holds via POIDC_pairwise.Replay.executable_proof
