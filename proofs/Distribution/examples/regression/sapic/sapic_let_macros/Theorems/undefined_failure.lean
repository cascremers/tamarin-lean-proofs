import Distribution.examples.regression.sapic.sapic_let_macros.Replay.undefined_failure
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLetMacros.undefined_failure` of `examples/regression/sapic/sapic-let-macros.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.undefined_failure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLetMacros.deep _root_.SapicLetMacros.undefined_failure.deep :=
  SapicLetMacros.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.undefined_failure.holds via SapicLetMacros.Replay.proof
