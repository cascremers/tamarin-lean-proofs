import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.MixvoteShHhBallotProofs
import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_ShHh.EligVerif` of `examples/csf20-disputeResolution/mixvote_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.EligVerif.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHh.deep _root_.mixvote_ShHh.EligVerif.deep :=
  mixvote_ShHh.EligVerif.semantics_iff.2 mixvote_ShHh.EligVerif_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.EligVerif.holds via mixvote_ShHh.EligVerif_proof
