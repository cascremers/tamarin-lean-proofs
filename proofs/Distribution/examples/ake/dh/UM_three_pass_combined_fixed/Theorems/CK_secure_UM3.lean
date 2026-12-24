import Distribution.examples.ake.dh.UM_three_pass_combined_fixed.Proofs
import Distribution.examples.ake.dh.UM_three_pass_combined_fixed.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_three_pass_combined.CK_secure_UM3` of `examples/ake/dh/UM_three_pass_combined_fixed.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.dh.UM_three_pass_combined_fixed.CK_secure_UM3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_three_pass_combined.deep _root_.UM_three_pass_combined.CK_secure_UM3.deep :=
  UM_three_pass_combined.CK_secure_UM3.semantics_iff.2 UM_three_pass_combined.CK_secure_UM3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.dh.UM_three_pass_combined_fixed.CK_secure_UM3.holds via UM_three_pass_combined.CK_secure_UM3_proof
