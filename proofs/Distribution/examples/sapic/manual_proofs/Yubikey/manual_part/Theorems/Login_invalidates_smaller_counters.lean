import Distribution.examples.sapic.manual_proofs.Yubikey.manual_part.YubiManualProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.Login_invalidates_smaller_counters` of `examples/sapic/manual-proofs/Yubikey/manual_part.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.manual_part.Login_invalidates_smaller_counters.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.Login_invalidates_smaller_counters.deep :=
  Yubikey.Login_invalidates_smaller_counters_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.manual_proofs.Yubikey.manual_part.Login_invalidates_smaller_counters.holds via Yubikey.Login_invalidates_smaller_counters_proof
