import Distribution.examples.sapic.fast.basic.ndc_two_replications.Replay.no_progress_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NDCTwoReplications.no_progress_possible` of `examples/sapic/fast/basic/ndc-two-replications.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_two_replications.no_progress_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NDCTwoReplications.deep _root_.NDCTwoReplications.no_progress_possible.deep :=
  NDCTwoReplications.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_two_replications.no_progress_possible.holds via NDCTwoReplications.Replay.proof
