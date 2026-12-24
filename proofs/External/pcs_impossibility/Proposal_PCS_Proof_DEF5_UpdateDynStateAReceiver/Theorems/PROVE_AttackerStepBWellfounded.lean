import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_AttackerStepBWellfounded
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Proposal.PROVE_AttackerStepBWellfounded` of `corpus-large/pcs-impossibility/Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_AttackerStepBWellfounded.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Proposal.deep _root_.Proposal.PROVE_AttackerStepBWellfounded.deep :=
  Proposal.PROVE_AttackerStepBWellfounded.proof
#semantics_holds_axioms TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.PROVE_AttackerStepBWellfounded.holds via Proposal.PROVE_AttackerStepBWellfounded.proof
