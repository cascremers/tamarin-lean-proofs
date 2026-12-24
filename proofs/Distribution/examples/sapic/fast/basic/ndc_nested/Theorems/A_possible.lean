import Distribution.examples.sapic.fast.basic.ndc_nested.Replay.A_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nestedNDC.A_possible` of `examples/sapic/fast/basic/ndc-nested.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.A_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC.deep _root_.nestedNDC.A_possible.deep :=
  nestedNDC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.A_possible.holds via nestedNDC.Replay.proof
