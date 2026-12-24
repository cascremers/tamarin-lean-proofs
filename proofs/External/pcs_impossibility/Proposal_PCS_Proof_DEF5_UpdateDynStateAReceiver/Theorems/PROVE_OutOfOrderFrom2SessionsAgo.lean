import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_OutOfOrderFrom2SessionsAgo
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Proposal.PROVE_OutOfOrderFrom2SessionsAgo` of `corpus-large/pcs-impossibility/Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_OutOfOrderFrom2SessionsAgo.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Proposal.deep _root_.Proposal.PROVE_OutOfOrderFrom2SessionsAgo.deep :=
  Proposal.PROVE_OutOfOrderFrom2SessionsAgo.refutation
#semantics_holds_axioms TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_OutOfOrderFrom2SessionsAgo.fails via Proposal.PROVE_OutOfOrderFrom2SessionsAgo.refutation
