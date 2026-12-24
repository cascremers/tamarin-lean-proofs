import Distribution.examples.sapic.fast.basic.ndc_nested_3.Proofs
import Distribution.examples.sapic.fast.basic.ndc_nested_3.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC3.oneEventAlways` of `examples/sapic/fast/basic/ndc-nested-3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_3.oneEventAlways.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC3.deep _root_.nestedNDC3.oneEventAlways.deep :=
  nestedNDC3.oneEventAlways.semantics_iff.2 nestedNDC3.oneEventAlways_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_3.oneEventAlways.holds via nestedNDC3.oneEventAlways_proof
