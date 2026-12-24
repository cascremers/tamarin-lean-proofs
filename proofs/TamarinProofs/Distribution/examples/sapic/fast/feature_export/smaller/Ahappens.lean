import Distribution.examples.sapic.fast.feature_export.smaller.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.feature_export.smaller.Theory
import TamarinDyLean.SemanticsHolds

/-- `SmallerSyntax.Ahappens` of `examples/sapic/fast/feature-export/smaller.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_export.smaller.Ahappens.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SmallerSyntax.deep _root_.SmallerSyntax.Ahappens.deep :=
  SmallerSyntax.Ahappens.semantics_iff.2 SmallerSyntax.Ahappens_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_export.smaller.Ahappens.holds via SmallerSyntax.Ahappens_proof
