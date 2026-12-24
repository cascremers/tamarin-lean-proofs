import Distribution.examples.csf26_ac.Shared.ACYubikeyMultisetReplayProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACYubikeyMultiset
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACYubikeyMultisetReplayProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `YubikeyMultisets.Login_reachable` of `examples/csf26-ac/fast/Yubikey_multiset.spthy`, `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem YubikeyMultisets.Login_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV YubikeyMultisets.deep YubikeyMultisets.Login_reachable.deep :=
  YubikeyMultisets.Login_reachable.semantics_iff.2 YubikeyMultisets.Login_reachable_proof
#semantics_holds_axioms YubikeyMultisets.Login_reachable.holds via YubikeyMultisets.Login_reachable_proof
