import Distribution.examples.experiments.verify_checksign_test.Proofs
import Distribution.examples.experiments.verify_checksign_test.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SignTest.test1` of `examples/experiments/verify_checksign_test.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.verify_checksign_test.test1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SignTest.deep _root_.SignTest.test1.deep :=
  SignTest.test1.semantics_iff.2 SignTest.test1_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.verify_checksign_test.test1.holds via SignTest.test1_proof
