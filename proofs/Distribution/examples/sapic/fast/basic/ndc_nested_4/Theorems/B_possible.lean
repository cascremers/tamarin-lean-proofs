import Distribution.examples.sapic.fast.basic.ndc_nested_4.Replay.B_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC3.B_possible` of `examples/sapic/fast/basic/ndc-nested-4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_4.B_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC3.deep _root_.nestedNDC3.B_possible.deep :=
  nestedNDC3.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_4.B_possible.holds via nestedNDC3.Replay.proof
