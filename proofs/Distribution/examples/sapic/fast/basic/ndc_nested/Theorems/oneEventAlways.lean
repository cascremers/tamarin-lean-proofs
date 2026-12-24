import Distribution.examples.sapic.fast.basic.ndc_nested.Proofs
import Distribution.examples.sapic.fast.basic.ndc_nested.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC.oneEventAlways` of `examples/sapic/fast/basic/ndc-nested.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.oneEventAlways.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC.deep _root_.nestedNDC.oneEventAlways.deep :=
  nestedNDC.oneEventAlways.semantics_iff.2 nestedNDC.oneEventAlways_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.oneEventAlways.holds via nestedNDC.oneEventAlways_proof
