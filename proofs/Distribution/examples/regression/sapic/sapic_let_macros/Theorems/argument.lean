import Distribution.examples.regression.sapic.sapic_let_macros.Replay.argument
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLetMacros.argument` of `examples/regression/sapic/sapic-let-macros.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.argument.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLetMacros.deep _root_.SapicLetMacros.argument.deep :=
  SapicLetMacros.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.argument.holds via SapicLetMacros.Replay.proof
