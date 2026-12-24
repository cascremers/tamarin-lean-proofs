import Distribution.examples.regression.sapic.sapic_let_macros.Replay.root
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLetMacros.root` of `examples/regression/sapic/sapic-let-macros.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.root.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLetMacros.deep _root_.SapicLetMacros.root.deep :=
  SapicLetMacros.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.root.holds via SapicLetMacros.Replay.proof
