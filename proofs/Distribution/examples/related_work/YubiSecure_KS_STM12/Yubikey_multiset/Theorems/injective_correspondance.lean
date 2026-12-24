import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.YubikeyMultisetDYProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YubikeyMultisets.injective_correspondance` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.injective_correspondance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.injective_correspondance.deep :=
  YubikeyMultisets.injective_correspondance.semantics_iff.2 YubikeyMultisets.injective_correspondance_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.injective_correspondance.holds via YubikeyMultisets.injective_correspondance_proof
