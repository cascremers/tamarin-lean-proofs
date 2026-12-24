import Distribution.examples.regression.sapic.sapic_let_macros.Proofs
import Distribution.examples.regression.sapic.sapic_let_macros.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SapicLetMacros.no_wrong` of `examples/regression/sapic/sapic-let-macros.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.no_wrong.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SapicLetMacros.deep _root_.SapicLetMacros.no_wrong.deep :=
  SapicLetMacros.no_wrong.semantics_iff.2 SapicLetMacros.no_wrong_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.sapic.sapic_let_macros.no_wrong.holds via SapicLetMacros.no_wrong_proof
