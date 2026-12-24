import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.YubikeyMultisetProofs
import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `YubikeyMultisets.slightly_weaker_invariant` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.slightly_weaker_invariant.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.slightly_weaker_invariant.deep :=
  YubikeyMultisets.slightly_weaker_invariant.semantics_iff.2 YubikeyMultisets.slightly_weaker_invariant_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.slightly_weaker_invariant.holds via YubikeyMultisets.slightly_weaker_invariant_proof
