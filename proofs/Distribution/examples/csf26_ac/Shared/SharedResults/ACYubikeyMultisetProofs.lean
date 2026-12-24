import Distribution.examples.csf26_ac.Shared.ACYubikeyMultisetProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACYubikeyMultiset
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACYubikeyMultisetProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `YubikeyMultisets.Login_invalidates_smaller_counters` of `examples/csf26-ac/fast/Yubikey_multiset.spthy`, `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem YubikeyMultisets.Login_invalidates_smaller_counters.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV YubikeyMultisets.deep YubikeyMultisets.Login_invalidates_smaller_counters.deep :=
  YubikeyMultisets.Login_invalidates_smaller_counters.semantics_iff.2 YubikeyMultisets.Login_invalidates_smaller_counters_proof
#semantics_holds_axioms YubikeyMultisets.Login_invalidates_smaller_counters.holds via YubikeyMultisets.Login_invalidates_smaller_counters_proof

/-- `YubikeyMultisets.no_replay` of `examples/csf26-ac/fast/Yubikey_multiset.spthy`, `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem YubikeyMultisets.no_replay.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV YubikeyMultisets.deep YubikeyMultisets.no_replay.deep :=
  YubikeyMultisets.no_replay.semantics_iff.2 YubikeyMultisets.no_replay_proof
#semantics_holds_axioms YubikeyMultisets.no_replay.holds via YubikeyMultisets.no_replay_proof

/-- `YubikeyMultisets.slightly_weaker_invariant` of `examples/csf26-ac/fast/Yubikey_multiset.spthy`, `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem YubikeyMultisets.slightly_weaker_invariant.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV YubikeyMultisets.deep YubikeyMultisets.slightly_weaker_invariant.deep :=
  YubikeyMultisets.slightly_weaker_invariant.semantics_iff.2 YubikeyMultisets.slightly_weaker_invariant_proof
#semantics_holds_axioms YubikeyMultisets.slightly_weaker_invariant.holds via YubikeyMultisets.slightly_weaker_invariant_proof

/-- `YubikeyMultisets.transitivity` of `examples/csf26-ac/fast/Yubikey_multiset.spthy`, `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_multiset.spthy` holds in Tamarin's trace semantics. -/
theorem YubikeyMultisets.transitivity.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV YubikeyMultisets.deep YubikeyMultisets.transitivity.deep :=
  YubikeyMultisets.transitivity.semantics_iff.2 YubikeyMultisets.transitivity_proof
#semantics_holds_axioms YubikeyMultisets.transitivity.holds via YubikeyMultisets.transitivity_proof
