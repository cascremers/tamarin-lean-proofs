import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.YubikeyHSMProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YubikeyHSM.adv_can_guess_counter` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.adv_can_guess_counter.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyHSM.deep _root_.YubikeyHSM.adv_can_guess_counter.deep :=
  YubikeyHSM.adv_can_guess_counter.semantics_iff.2 YubikeyHSM.adv_can_guess_counter_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM.adv_can_guess_counter.holds via YubikeyHSM.adv_can_guess_counter_proof
