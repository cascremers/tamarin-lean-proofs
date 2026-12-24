import Distribution.examples.regression.sapic.sapic_let_macros.Proofs
import Distribution.examples.regression.sapic.sapic_let_macros.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLetMacros.values` of `examples/regression/sapic/sapic-let-macros.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.values.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLetMacros.deep _root_.SapicLetMacros.values.deep :=
  SapicLetMacros.values.semantics_iff.2 SapicLetMacros.values_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.values.holds via SapicLetMacros.values_proof
