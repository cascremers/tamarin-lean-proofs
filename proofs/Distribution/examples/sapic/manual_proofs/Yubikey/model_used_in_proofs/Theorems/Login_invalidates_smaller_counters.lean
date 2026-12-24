import Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.YubiModelProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.Login_invalidates_smaller_counters` of `examples/sapic/manual-proofs/Yubikey/model_used_in_proofs.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.Login_invalidates_smaller_counters.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.Login_invalidates_smaller_counters.deep :=
  Yubikey.Login_invalidates_smaller_counters_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.model_used_in_proofs.Login_invalidates_smaller_counters.holds via Yubikey.Login_invalidates_smaller_counters_proof
