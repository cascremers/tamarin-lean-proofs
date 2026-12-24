import Distribution.examples.ake.dh.UM_three_pass.Proofs
import Distribution.examples.ake.dh.UM_three_pass.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_three_pass.CK_secure_UM3` of `examples/ake/dh/UM_three_pass.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.dh.UM_three_pass.CK_secure_UM3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_three_pass.deep _root_.UM_three_pass.CK_secure_UM3.deep :=
  UM_three_pass.CK_secure_UM3.semantics_iff.2 UM_three_pass.CK_secure_UM3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.dh.UM_three_pass.CK_secure_UM3.holds via UM_three_pass.CK_secure_UM3_proof
