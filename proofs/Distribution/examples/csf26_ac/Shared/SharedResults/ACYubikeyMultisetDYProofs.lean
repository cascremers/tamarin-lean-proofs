import Distribution.examples.csf26_ac.Shared.ACYubikeyMultisetDYProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACYubikeyMultiset
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACYubikeyMultisetDYProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `YubikeyMultisets.injective_correspondance` of `examples/csf26-ac/fast/Yubikey_multiset.spthy`, `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem YubikeyMultisets.injective_correspondance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV YubikeyMultisets.deep YubikeyMultisets.injective_correspondance.deep :=
  YubikeyMultisets.injective_correspondance.semantics_iff.2 YubikeyMultisets.injective_correspondance_proof
#semantics_holds_axioms YubikeyMultisets.injective_correspondance.holds via YubikeyMultisets.injective_correspondance_proof
