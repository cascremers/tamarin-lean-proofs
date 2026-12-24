import Distribution.examples.sapic.fast.basic.ndc_two_replications.Replay.A_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NDCTwoReplications.A_possible` of `examples/sapic/fast/basic/ndc-two-replications.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_two_replications.A_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NDCTwoReplications.deep _root_.NDCTwoReplications.A_possible.deep :=
  NDCTwoReplications.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_two_replications.A_possible.holds via NDCTwoReplications.Replay.proof
