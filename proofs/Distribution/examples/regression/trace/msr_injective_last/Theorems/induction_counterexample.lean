import Distribution.examples.regression.trace.msr_injective_last.Replay.induction_counterexample
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InjectiveLast.induction_counterexample` of `examples/regression/trace/msr-injective-last.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.induction_counterexample.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InjectiveLast.deep _root_.InjectiveLast.induction_counterexample.deep :=
  InjectiveLast.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.induction_counterexample.fails via InjectiveLast.Replay.refutation
