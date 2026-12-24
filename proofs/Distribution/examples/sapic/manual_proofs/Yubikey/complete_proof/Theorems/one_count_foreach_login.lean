import Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.YubiCompleteCorrespondenceProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.one_count_foreach_login` of `examples/sapic/manual-proofs/Yubikey/complete_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.one_count_foreach_login.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.one_count_foreach_login.deep :=
  Yubikey.one_count_foreach_login_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.complete_proof.one_count_foreach_login.holds via Yubikey.one_count_foreach_login_proof
