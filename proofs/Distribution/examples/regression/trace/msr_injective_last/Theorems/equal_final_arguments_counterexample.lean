import Distribution.examples.regression.trace.msr_injective_last.Replay.equal_final_arguments_counterexample
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InjectiveLast.equal_final_arguments_counterexample` of `examples/regression/trace/msr-injective-last.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.equal_final_arguments_counterexample.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InjectiveLast.deep _root_.InjectiveLast.equal_final_arguments_counterexample.deep :=
  InjectiveLast.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.equal_final_arguments_counterexample.fails via InjectiveLast.Replay.refutation
