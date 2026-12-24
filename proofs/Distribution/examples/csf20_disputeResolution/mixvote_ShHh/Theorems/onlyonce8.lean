import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.MixvoteShHhProofs
import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_ShHh.onlyonce8` of `examples/csf20-disputeResolution/mixvote_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.onlyonce8.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHh.deep _root_.mixvote_ShHh.onlyonce8.deep :=
  mixvote_ShHh.onlyonce8.semantics_iff.2 mixvote_ShHh.onlyonce8_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.onlyonce8.holds via mixvote_ShHh.onlyonce8_proof
