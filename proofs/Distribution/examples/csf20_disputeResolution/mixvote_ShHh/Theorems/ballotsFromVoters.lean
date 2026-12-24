import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.MixvoteShHhBallotProofs
import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_ShHh.ballotsFromVoters` of `examples/csf20-disputeResolution/mixvote_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.ballotsFromVoters.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHh.deep _root_.mixvote_ShHh.ballotsFromVoters.deep :=
  mixvote_ShHh.ballotsFromVoters.semantics_iff.2 mixvote_ShHh.ballotsFromVoters_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.ballotsFromVoters.holds via mixvote_ShHh.ballotsFromVoters_proof
