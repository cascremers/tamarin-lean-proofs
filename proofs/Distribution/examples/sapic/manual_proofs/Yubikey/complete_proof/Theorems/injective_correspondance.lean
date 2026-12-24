import Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.YubiCompleteCorrespondenceProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.injective_correspondance` of `examples/sapic/manual-proofs/Yubikey/complete_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.injective_correspondance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.injective_correspondance.deep :=
  Yubikey.injective_correspondance_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.injective_correspondance.holds via Yubikey.injective_correspondance_proof
