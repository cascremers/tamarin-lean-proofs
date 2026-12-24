import Distribution.examples.csf26_ac.Shared.ACUmThreePassProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACUmThreePass
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACUmThreePassProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `UM_three_pass.CK_secure_UM3` of `examples/csf26-ac/fast/UM_three_pass.spthy`, `examples/csf26-ac/multiset-UD/dh/UM_three_pass.spthy` holds in Tamarin's trace semantics. -/
theorem UM_three_pass.CK_secure_UM3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV UM_three_pass.deep UM_three_pass.CK_secure_UM3.deep :=
  UM_three_pass.CK_secure_UM3.semantics_iff.2 UM_three_pass.CK_secure_UM3_proof
#semantics_holds_axioms UM_three_pass.CK_secure_UM3.holds via UM_three_pass.CK_secure_UM3_proof
