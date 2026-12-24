import Distribution.examples.regression.trace.msr_macro_injectivity.Replay.identity_once
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroInjectivity.identity_once` of `examples/regression/trace/msr-macro-injectivity.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_macro_injectivity.identity_once.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroInjectivity.deep _root_.MacroInjectivity.identity_once.deep :=
  MacroInjectivity.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_macro_injectivity.identity_once.fails via MacroInjectivity.Replay.refutation
