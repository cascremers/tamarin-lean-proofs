import Distribution.examples.regression.sapic.sapic_let_macros.Variants.PROGRESS.Replay.destructor_failure
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLetMacros_PROGRESS.destructor_failure` of `examples/regression/sapic/sapic-let-macros+PROGRESS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros_PROGRESS.destructor_failure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLetMacros_PROGRESS.deep _root_.SapicLetMacros_PROGRESS.destructor_failure.deep :=
  SapicLetMacros_PROGRESS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros_PROGRESS.destructor_failure.holds via SapicLetMacros_PROGRESS.Replay.proof
