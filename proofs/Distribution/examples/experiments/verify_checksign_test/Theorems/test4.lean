import Distribution.examples.experiments.verify_checksign_test.Replay.test4
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SignTest.test4` of `examples/experiments/verify_checksign_test.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.verify_checksign_test.test4.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SignTest.deep _root_.SignTest.test4.deep :=
  SignTest.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.verify_checksign_test.test4.fails via SignTest.Replay.refutation
