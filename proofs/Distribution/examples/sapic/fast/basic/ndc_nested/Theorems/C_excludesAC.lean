import Distribution.examples.sapic.fast.basic.ndc_nested.Proofs
import Distribution.examples.sapic.fast.basic.ndc_nested.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC.C_excludesAC` of `examples/sapic/fast/basic/ndc-nested.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.C_excludesAC.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC.deep _root_.nestedNDC.C_excludesAC.deep :=
  nestedNDC.C_excludesAC.semantics_iff.2 nestedNDC.C_excludesAC_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.C_excludesAC.holds via nestedNDC.C_excludesAC_proof
