import Distribution.examples.sapic.fast.basic.ndc_nested.Proofs
import Distribution.examples.sapic.fast.basic.ndc_nested.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC.B_excludesAC` of `examples/sapic/fast/basic/ndc-nested.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.B_excludesAC.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC.deep _root_.nestedNDC.B_excludesAC.deep :=
  nestedNDC.B_excludesAC.semantics_iff.2 nestedNDC.B_excludesAC_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.B_excludesAC.holds via nestedNDC.B_excludesAC_proof
