import Distribution.examples.experiments.SignedDH_test_no_builtin.Proofs
import Distribution.examples.experiments.SignedDH_test_no_builtin.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SignedDH.Perfect_Forward_Secrecy` of `examples/experiments/SignedDH_test_no_builtin.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.SignedDH_test_no_builtin.Perfect_Forward_Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SignedDH.deep _root_.SignedDH.Perfect_Forward_Secrecy.deep :=
  SignedDH.Perfect_Forward_Secrecy.semantics_iff.2 SignedDH.Perfect_Forward_Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.SignedDH_test_no_builtin.Perfect_Forward_Secrecy.holds via SignedDH.Perfect_Forward_Secrecy_proof
