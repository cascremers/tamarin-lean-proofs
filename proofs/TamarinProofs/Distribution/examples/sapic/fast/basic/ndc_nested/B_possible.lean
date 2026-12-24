import Distribution.examples.sapic.fast.basic.ndc_nested.Replay.B_possible
import TamarinDyLean.SemanticsHolds

/-- `nestedNDC.B_possible` of `examples/sapic/fast/basic/ndc-nested.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.B_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC.deep _root_.nestedNDC.B_possible.deep :=
  nestedNDC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.B_possible.holds via nestedNDC.Replay.proof
