import Distribution.examples.sapic.fast.basic.ndc_nested_2.Replay.A_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC2.A_possible` of `examples/sapic/fast/basic/ndc-nested-2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_2.A_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC2.deep _root_.nestedNDC2.A_possible.deep :=
  nestedNDC2.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested_2.A_possible.holds via nestedNDC2.Replay.proof
