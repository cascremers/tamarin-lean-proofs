import Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.YubiModelProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.slightly_weaker_invariant` of `examples/sapic/manual-proofs/Yubikey/model_used_in_proofs.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.slightly_weaker_invariant.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.slightly_weaker_invariant.deep :=
  Yubikey.slightly_weaker_invariant_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.slightly_weaker_invariant.holds via Yubikey.slightly_weaker_invariant_proof
