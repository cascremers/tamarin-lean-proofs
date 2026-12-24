import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.ACYubikeyHSMMultisetProofs
import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey_and_YubiHSM_multiset.transitivity` of `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.transitivity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey_and_YubiHSM_multiset.deep _root_.Yubikey_and_YubiHSM_multiset.transitivity.deep :=
  Yubikey_and_YubiHSM_multiset.transitivity.semantics_iff.2 Yubikey_and_YubiHSM_multiset.transitivity_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.transitivity.holds via Yubikey_and_YubiHSM_multiset.transitivity_proof
