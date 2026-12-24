import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.YubikeyMultisetProofs
import Generated.Correspondence.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.Theory
import TamarinDyLean.SemanticsHolds

/-- `YubikeyMultisets.transitivity` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.transitivity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.transitivity.deep :=
  YubikeyMultisets.transitivity.semantics_iff.2 YubikeyMultisets.transitivity_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.transitivity.holds via YubikeyMultisets.transitivity_proof
