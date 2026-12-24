import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.YubikeyProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.Login_invalidates_smaller_counters` of `examples/related_work/YubiSecure_KS_STM12/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Login_invalidates_smaller_counters.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.Login_invalidates_smaller_counters.deep :=
  Yubikey.Login_invalidates_smaller_counters.semantics_iff.2 Yubikey.Login_invalidates_smaller_counters_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey.Login_invalidates_smaller_counters.holds via Yubikey.Login_invalidates_smaller_counters_proof
