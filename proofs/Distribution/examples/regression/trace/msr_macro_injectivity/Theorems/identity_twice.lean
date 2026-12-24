import Distribution.examples.regression.trace.msr_macro_injectivity.Replay.identity_twice
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MacroInjectivity.identity_twice` of `examples/regression/trace/msr-macro-injectivity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.msr_macro_injectivity.identity_twice.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MacroInjectivity.deep _root_.MacroInjectivity.identity_twice.deep :=
  MacroInjectivity.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.msr_macro_injectivity.identity_twice.holds via MacroInjectivity.Replay.proof
