import Distribution.examples.ake.dh.UM_three_pass_combined.Proofs
import Generated.Correspondence.Distribution.examples.ake.dh.UM_three_pass_combined.Theory
import TamarinDyLean.SemanticsHolds

/-- `UM_three_pass_combined.CK_secure_UM3` of `examples/ake/dh/UM_three_pass_combined.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.dh.UM_three_pass_combined.CK_secure_UM3.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_three_pass_combined.deep _root_.UM_three_pass_combined.CK_secure_UM3.deep :=
  fun h => UM_three_pass_combined.CK_secure_UM3_proof (UM_three_pass_combined.CK_secure_UM3.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.dh.UM_three_pass_combined.CK_secure_UM3.fails via UM_three_pass_combined.CK_secure_UM3_proof
