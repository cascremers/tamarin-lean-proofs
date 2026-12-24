import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.MixvoteShHhProofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `mixvote_ShHh.onlyonce6` of `examples/csf20-disputeResolution/mixvote_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.onlyonce6.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHh.deep _root_.mixvote_ShHh.onlyonce6.deep :=
  mixvote_ShHh.onlyonce6.semantics_iff.2 mixvote_ShHh.onlyonce6_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.onlyonce6.holds via mixvote_ShHh.onlyonce6_proof
