import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.ACYubikeyHSMMultisetProofs
import Generated.Correspondence.Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Theory
import TamarinDyLean.SemanticsHolds

/-- `Yubikey_and_YubiHSM_multiset.no_replay` of `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.no_replay.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey_and_YubiHSM_multiset.deep _root_.Yubikey_and_YubiHSM_multiset.no_replay.deep :=
  Yubikey_and_YubiHSM_multiset.no_replay.semantics_iff.2 Yubikey_and_YubiHSM_multiset.no_replay_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.no_replay.holds via Yubikey_and_YubiHSM_multiset.no_replay_proof
