import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.MixvoteSmHhVoterProofs
import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_SmHh.TimelyP` of `examples/csf20-disputeResolution/mixvote_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.TimelyP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_SmHh.deep _root_.mixvote_SmHh.TimelyP.deep :=
  mixvote_SmHh.TimelyP.semantics_iff.2 mixvote_SmHh.TimelyP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.TimelyP.holds via mixvote_SmHh.TimelyP_proof
