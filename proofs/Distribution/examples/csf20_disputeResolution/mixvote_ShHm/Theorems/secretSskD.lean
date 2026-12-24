import Distribution.examples.csf20_disputeResolution.mixvote_ShHm.MixvoteShHmSecretProofs
import Distribution.examples.csf20_disputeResolution.mixvote_ShHm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_ShHm.secretSskD` of `examples/csf20-disputeResolution/mixvote_ShHm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHm.secretSskD.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHm.deep _root_.mixvote_ShHm.secretSskD.deep :=
  mixvote_ShHm.secretSskD.semantics_iff.2 mixvote_ShHm.secretSskD_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHm.secretSskD.holds via mixvote_ShHm.secretSskD_proof
