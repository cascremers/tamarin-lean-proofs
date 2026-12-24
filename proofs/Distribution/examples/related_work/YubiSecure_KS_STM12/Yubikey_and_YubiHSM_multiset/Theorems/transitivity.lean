import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.YubikeyHSMMultisetProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YubikeyHSMmultiset.transitivity` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.transitivity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyHSMmultiset.deep _root_.YubikeyHSMmultiset.transitivity.deep :=
  YubikeyHSMmultiset.transitivity.semantics_iff.2 YubikeyHSMmultiset.transitivity_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.transitivity.holds via YubikeyHSMmultiset.transitivity_proof
