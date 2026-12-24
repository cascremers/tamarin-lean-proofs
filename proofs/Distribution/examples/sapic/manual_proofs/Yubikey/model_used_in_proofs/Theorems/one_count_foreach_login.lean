import Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.YubiModelCorrespondenceProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.one_count_foreach_login` of `examples/sapic/manual-proofs/Yubikey/model_used_in_proofs.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.one_count_foreach_login.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.one_count_foreach_login.deep :=
  Yubikey.one_count_foreach_login_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.one_count_foreach_login.holds via Yubikey.one_count_foreach_login_proof
