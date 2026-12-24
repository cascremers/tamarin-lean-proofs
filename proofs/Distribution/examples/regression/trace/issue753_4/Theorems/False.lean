import Distribution.examples.regression.trace.issue753_4.Replay.False
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SameFunctionsInBuiltins.False` of `examples/regression/trace/issue753-4.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue753_4.False.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SameFunctionsInBuiltins.deep _root_.SameFunctionsInBuiltins.False.deep :=
  SameFunctionsInBuiltins.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue753_4.False.fails via SameFunctionsInBuiltins.Replay.refutation
