import Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.YubikeyMultisetProofs
import Generated.Correspondence.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.Theory
import TamarinDyLean.SemanticsHolds

/-- `YubikeyMultisets.no_replay` of `examples/related_work/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.no_replay.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.YubikeyMultisets.deep _root_.YubikeyMultisets.no_replay.deep :=
  YubikeyMultisets.no_replay.semantics_iff.2 YubikeyMultisets.no_replay_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.YubiSecure_KS_STM12.Yubikey_multiset.no_replay.holds via YubikeyMultisets.no_replay_proof
