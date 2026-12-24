import Distribution.examples.sapic.fast.basic.ndc_nested_5.Replay.B_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC5.B_possible` of `examples/sapic/fast/basic/ndc-nested-5.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_5.B_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC5.deep _root_.nestedNDC5.B_possible.deep :=
  nestedNDC5.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_5.B_possible.holds via nestedNDC5.Replay.proof
