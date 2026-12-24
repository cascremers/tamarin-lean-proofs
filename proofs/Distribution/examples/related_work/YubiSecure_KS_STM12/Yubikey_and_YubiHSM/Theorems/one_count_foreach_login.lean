import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.YubikeyHSMDYProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YubikeyHSM.one_count_foreach_login` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.one_count_foreach_login.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyHSM.deep _root_.YubikeyHSM.one_count_foreach_login.deep :=
  YubikeyHSM.one_count_foreach_login.semantics_iff.2 YubikeyHSM.one_count_foreach_login_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.one_count_foreach_login.holds via YubikeyHSM.one_count_foreach_login_proof
