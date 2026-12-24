import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.MixvoteSmHhVerifProofs
import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_SmHh.TalliedAsRecorded` of `examples/csf20-disputeResolution/mixvote_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.TalliedAsRecorded.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_SmHh.deep _root_.mixvote_SmHh.TalliedAsRecorded.deep :=
  mixvote_SmHh.TalliedAsRecorded.semantics_iff.2 mixvote_SmHh.TalliedAsRecorded_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.TalliedAsRecorded.holds via mixvote_SmHh.TalliedAsRecorded_proof
