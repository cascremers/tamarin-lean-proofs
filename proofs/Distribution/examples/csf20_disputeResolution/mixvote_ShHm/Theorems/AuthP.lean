import Distribution.examples.csf20_disputeResolution.mixvote_ShHm.MixvoteShHmAuthProofs
import Distribution.examples.csf20_disputeResolution.mixvote_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_ShHm.AuthP` of `examples/csf20-disputeResolution/mixvote_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHm.AuthP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHm.deep _root_.mixvote_ShHm.AuthP.deep :=
  mixvote_ShHm.AuthP.semantics_iff.2 mixvote_ShHm.AuthP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHm.AuthP.holds via mixvote_ShHm.AuthP_proof
