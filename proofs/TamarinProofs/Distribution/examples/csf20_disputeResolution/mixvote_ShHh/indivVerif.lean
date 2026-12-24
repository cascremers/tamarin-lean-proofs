import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.MixvoteShHhVerifProofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `mixvote_ShHh.indivVerif` of `examples/csf20-disputeResolution/mixvote_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.indivVerif.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHh.deep _root_.mixvote_ShHh.indivVerif.deep :=
  mixvote_ShHh.indivVerif.semantics_iff.2 mixvote_ShHh.indivVerif_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.indivVerif.holds via mixvote_ShHh.indivVerif_proof
