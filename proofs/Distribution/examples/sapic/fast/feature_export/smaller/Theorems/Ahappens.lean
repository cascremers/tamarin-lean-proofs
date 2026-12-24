import Distribution.examples.sapic.fast.feature_export.smaller.Proofs
import Distribution.examples.sapic.fast.feature_export.smaller.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SmallerSyntax.Ahappens` of `examples/sapic/fast/feature-export/smaller.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_export.smaller.Ahappens.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SmallerSyntax.deep _root_.SmallerSyntax.Ahappens.deep :=
  SmallerSyntax.Ahappens.semantics_iff.2 SmallerSyntax.Ahappens_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_export.smaller.Ahappens.holds via SmallerSyntax.Ahappens_proof
