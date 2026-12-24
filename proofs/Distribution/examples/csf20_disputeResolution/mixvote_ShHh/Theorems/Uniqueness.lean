import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.MixvoteShHhBallotProofs
import Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_ShHh.Uniqueness` of `examples/csf20-disputeResolution/mixvote_ShHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_ShHh.deep _root_.mixvote_ShHh.Uniqueness.deep :=
  mixvote_ShHh.Uniqueness.semantics_iff.2 mixvote_ShHh.Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_ShHh.Uniqueness.holds via mixvote_ShHh.Uniqueness_proof
