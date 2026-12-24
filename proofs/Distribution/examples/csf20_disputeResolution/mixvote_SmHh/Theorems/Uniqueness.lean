import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.MixvoteSmHhBallotProofs
import Distribution.examples.csf20_disputeResolution.mixvote_SmHh.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `mixvote_SmHh.Uniqueness` of `examples/csf20-disputeResolution/mixvote_SmHh.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.Uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.mixvote_SmHh.deep _root_.mixvote_SmHh.Uniqueness.deep :=
  mixvote_SmHh.Uniqueness.semantics_iff.2 mixvote_SmHh.Uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf20_disputeResolution.mixvote_SmHh.Uniqueness.holds via mixvote_SmHh.Uniqueness_proof
