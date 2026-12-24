import Distribution.examples.regression.sapic.sapic_let_macros.Replay.pattern_macro
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLetMacros.pattern_macro` of `examples/regression/sapic/sapic-let-macros.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.pattern_macro.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLetMacros.deep _root_.SapicLetMacros.pattern_macro.deep :=
  SapicLetMacros.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.pattern_macro.holds via SapicLetMacros.Replay.proof
