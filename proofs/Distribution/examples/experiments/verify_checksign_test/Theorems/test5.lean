import Distribution.examples.experiments.verify_checksign_test.Replay.test5
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SignTest.test5` of `examples/experiments/verify_checksign_test.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.verify_checksign_test.test5.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SignTest.deep _root_.SignTest.test5.deep :=
  SignTest.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.verify_checksign_test.test5.fails via SignTest.Replay.refutation
