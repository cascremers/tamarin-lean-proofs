import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Replay.SANITY_DynamicStateLossBPossible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Proposal.SANITY_DynamicStateLossBPossible` of `corpus-large/pcs-impossibility/Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.SANITY_DynamicStateLossBPossible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Proposal.deep _root_.Proposal.SANITY_DynamicStateLossBPossible.deep :=
  Proposal.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.SANITY_DynamicStateLossBPossible.holds via Proposal.Replay.proof
