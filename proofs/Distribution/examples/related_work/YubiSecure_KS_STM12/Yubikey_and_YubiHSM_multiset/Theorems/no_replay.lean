import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.YubikeyHSMMultisetProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YubikeyHSMmultiset.no_replay` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.no_replay.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyHSMmultiset.deep _root_.YubikeyHSMmultiset.no_replay.deep :=
  YubikeyHSMmultiset.no_replay.semantics_iff.2 YubikeyHSMmultiset.no_replay_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.no_replay.holds via YubikeyHSMmultiset.no_replay_proof
