import Distribution.examples.regression.sapic.sapic_let_macros.Replay.destructor_failure
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLetMacros.destructor_failure` of `examples/regression/sapic/sapic-let-macros.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.destructor_failure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLetMacros.deep _root_.SapicLetMacros.destructor_failure.deep :=
  SapicLetMacros.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.destructor_failure.holds via SapicLetMacros.Replay.proof
