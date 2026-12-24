import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.MixvoteSmHhBallotProofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `mixvote_SmHh.ballotsFromVoters` of `examples/csf20-disputeResolution/mixvote_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.ballotsFromVoters.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_SmHh.deep _root_.mixvote_SmHh.ballotsFromVoters.deep :=
  mixvote_SmHh.ballotsFromVoters.semantics_iff.2 mixvote_SmHh.ballotsFromVoters_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.ballotsFromVoters.holds via mixvote_SmHh.ballotsFromVoters_proof
