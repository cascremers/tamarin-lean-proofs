import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_StepBTotallyOrdered
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Proposal.PROVE_StepBTotallyOrdered` of `corpus-large/pcs-impossibility/Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_StepBTotallyOrdered.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Proposal.deep _root_.Proposal.PROVE_StepBTotallyOrdered.deep :=
  Proposal.PROVE_StepBTotallyOrdered.proof
#semantics_holds_axioms TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_StepBTotallyOrdered.holds via Proposal.PROVE_StepBTotallyOrdered.proof
