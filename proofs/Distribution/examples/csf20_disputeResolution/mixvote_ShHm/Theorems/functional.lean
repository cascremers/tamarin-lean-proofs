import Distribution.examples.csf20_disputeResolution.mixvote_ShHm.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_ShHm.functional` of `examples/csf20-disputeResolution/mixvote_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHm.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHm.deep _root_.mixvote_ShHm.functional.deep :=
  mixvote_ShHm.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHm.functional.holds via mixvote_ShHm.Replay.proof
