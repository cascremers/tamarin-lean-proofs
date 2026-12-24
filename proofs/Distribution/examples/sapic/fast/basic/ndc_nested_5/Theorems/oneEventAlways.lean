import Distribution.examples.sapic.fast.basic.ndc_nested_5.Proofs
import Distribution.examples.sapic.fast.basic.ndc_nested_5.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC5.oneEventAlways` of `examples/sapic/fast/basic/ndc-nested-5.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_5.oneEventAlways.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC5.deep _root_.nestedNDC5.oneEventAlways.deep :=
  nestedNDC5.oneEventAlways.semantics_iff.2 nestedNDC5.oneEventAlways_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_5.oneEventAlways.holds via nestedNDC5.oneEventAlways_proof
