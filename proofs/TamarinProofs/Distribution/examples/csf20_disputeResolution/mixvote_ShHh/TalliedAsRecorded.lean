import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.MixvoteShHhVerifProofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `mixvote_ShHh.TalliedAsRecorded` of `examples/csf20-disputeResolution/mixvote_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.TalliedAsRecorded.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHh.deep _root_.mixvote_ShHh.TalliedAsRecorded.deep :=
  mixvote_ShHh.TalliedAsRecorded.semantics_iff.2 mixvote_ShHh.TalliedAsRecorded_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.TalliedAsRecorded.holds via mixvote_ShHh.TalliedAsRecorded_proof
