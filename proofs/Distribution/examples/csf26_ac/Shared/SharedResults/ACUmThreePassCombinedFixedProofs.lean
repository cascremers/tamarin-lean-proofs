import Distribution.examples.csf26_ac.Shared.ACUmThreePassCombinedFixedProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACUmThreePassCombinedFixed
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACUmThreePassCombinedFixedProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `UM_three_pass_combined_fixed.CK_secure` of `examples/csf26-ac/fast/UM_three_pass_combined_fixed.spthy`, `examples/csf26-ac/multiset-UD/dh/UM_three_pass_combined_fixed.spthy` holds in Tamarin's trace semantics. -/
theorem UM_three_pass_combined_fixed.CK_secure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV UM_three_pass_combined_fixed.deep UM_three_pass_combined_fixed.CK_secure.deep :=
  UM_three_pass_combined_fixed.CK_secure.semantics_iff.2 UM_three_pass_combined_fixed.CK_secure_proof
#semantics_holds_axioms UM_three_pass_combined_fixed.CK_secure.holds via UM_three_pass_combined_fixed.CK_secure_proof

/-- `UM_three_pass_combined_fixed.CK_secure_UM3` of `examples/csf26-ac/fast/UM_three_pass_combined_fixed.spthy`, `examples/csf26-ac/multiset-UD/dh/UM_three_pass_combined_fixed.spthy` holds in Tamarin's trace semantics. -/
theorem UM_three_pass_combined_fixed.CK_secure_UM3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV UM_three_pass_combined_fixed.deep UM_three_pass_combined_fixed.CK_secure_UM3.deep :=
  UM_three_pass_combined_fixed.CK_secure_UM3.semantics_iff.2 UM_three_pass_combined_fixed.CK_secure_UM3_proof
#semantics_holds_axioms UM_three_pass_combined_fixed.CK_secure_UM3.holds via UM_three_pass_combined_fixed.CK_secure_UM3_proof
