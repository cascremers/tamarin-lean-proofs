import Distribution.examples.sapic.fast.basic.ndc_two_replications.Replay.B_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NDCTwoReplications.B_possible` of `examples/sapic/fast/basic/ndc-two-replications.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_two_replications.B_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NDCTwoReplications.deep _root_.NDCTwoReplications.B_possible.deep :=
  NDCTwoReplications.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_two_replications.B_possible.holds via NDCTwoReplications.Replay.proof
