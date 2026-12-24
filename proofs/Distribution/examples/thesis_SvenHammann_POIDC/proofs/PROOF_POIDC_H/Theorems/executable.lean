import Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_H.ThesisPOIDCHPrintedExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `POIDC_H.executable` of `examples/thesis-SvenHammann-POIDC/proofs/PROOF_POIDC_H.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_H.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.POIDC_H.deep _root_.POIDC_H.executable.deep :=
  POIDC_H.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_SvenHammann_POIDC.proofs.PROOF_POIDC_H.executable.holds via POIDC_H.Replay.executable_proof
