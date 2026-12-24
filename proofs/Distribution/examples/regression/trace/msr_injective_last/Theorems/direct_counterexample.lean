import Distribution.examples.regression.trace.msr_injective_last.Replay.direct_counterexample
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `InjectiveLast.direct_counterexample` of `examples/regression/trace/msr-injective-last.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.direct_counterexample.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.InjectiveLast.deep _root_.InjectiveLast.direct_counterexample.deep :=
  InjectiveLast.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_injective_last.direct_counterexample.fails via InjectiveLast.Replay.refutation
