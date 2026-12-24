import Distribution.examples.csf20_disputeResolution.mixvote_ShHm.MixvoteShHmProofs
import Distribution.examples.csf20_disputeResolution.mixvote_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_ShHm.onlyonce8` of `examples/csf20-disputeResolution/mixvote_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHm.onlyonce8.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHm.deep _root_.mixvote_ShHm.onlyonce8.deep :=
  mixvote_ShHm.onlyonce8.semantics_iff.2 mixvote_ShHm.onlyonce8_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHm.onlyonce8.holds via mixvote_ShHm.onlyonce8_proof
