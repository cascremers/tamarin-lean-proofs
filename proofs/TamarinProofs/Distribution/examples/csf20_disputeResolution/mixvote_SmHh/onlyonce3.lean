import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.MixvoteSmHhProofs
import Generated.Correspondence.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.Theory
import TamarinDyLean.SemanticsHolds

/-- `mixvote_SmHh.onlyonce3` of `examples/csf20-disputeResolution/mixvote_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.onlyonce3.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_SmHh.deep _root_.mixvote_SmHh.onlyonce3.deep :=
  mixvote_SmHh.onlyonce3.semantics_iff.2 mixvote_SmHh.onlyonce3_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.onlyonce3.holds via mixvote_SmHh.onlyonce3_proof
