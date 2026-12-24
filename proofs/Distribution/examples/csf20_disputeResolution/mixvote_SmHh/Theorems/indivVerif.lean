import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.MixvoteSmHhVerifProofs
import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_SmHh.indivVerif` of `examples/csf20-disputeResolution/mixvote_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.indivVerif.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_SmHh.deep _root_.mixvote_SmHh.indivVerif.deep :=
  mixvote_SmHh.indivVerif.semantics_iff.2 mixvote_SmHh.indivVerif_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.indivVerif.holds via mixvote_SmHh.indivVerif_proof
