import Distribution.examples.regression.trace.msr_macro_injectivity.Replay.constant_twice
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroInjectivity.constant_twice` of `examples/regression/trace/msr-macro-injectivity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_macro_injectivity.constant_twice.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroInjectivity.deep _root_.MacroInjectivity.constant_twice.deep :=
  MacroInjectivity.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_macro_injectivity.constant_twice.holds via MacroInjectivity.Replay.proof
