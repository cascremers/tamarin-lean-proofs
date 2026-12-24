import Distribution.examples.ake.dh.UM_one_pass_fix.Proofs
import Distribution.examples.ake.dh.UM_one_pass_fix.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `UM_one_pass_fix.CK_secure` of `examples/ake/dh/UM_one_pass_fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.dh.UM_one_pass_fix.CK_secure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_one_pass_fix.deep _root_.UM_one_pass_fix.CK_secure.deep :=
  UM_one_pass_fix.CK_secure.semantics_iff.2 UM_one_pass_fix.CK_secure_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.dh.UM_one_pass_fix.CK_secure.holds via UM_one_pass_fix.CK_secure_proof
