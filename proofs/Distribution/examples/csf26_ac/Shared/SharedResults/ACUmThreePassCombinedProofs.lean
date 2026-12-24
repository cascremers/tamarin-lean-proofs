import Distribution.examples.csf26_ac.Shared.ACUmThreePassCombinedProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACUmThreePassCombined
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACUmThreePassCombinedProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `UM_three_pass_combined.CK_secure_UM3` of `examples/csf26-ac/fast/UM_three_pass_combined.spthy`, `examples/csf26-ac/multiset-UD/dh/UM_three_pass_combined.spthy` does not hold in Tamarin's trace semantics. -/
theorem UM_three_pass_combined.CK_secure_UM3.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV UM_three_pass_combined.deep UM_three_pass_combined.CK_secure_UM3.deep :=
  fun h => UM_three_pass_combined.CK_secure_UM3_proof (UM_three_pass_combined.CK_secure_UM3.semantics_iff.1 h)
#semantics_holds_axioms UM_three_pass_combined.CK_secure_UM3.fails via UM_three_pass_combined.CK_secure_UM3_proof
