import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.Replay.SANITY_RatchetCompromisedASender
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Proposal.SANITY_RatchetCompromisedASender` of `corpus-large/pcs-impossibility/Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.SANITY_RatchetCompromisedASender.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Proposal.deep _root_.Proposal.SANITY_RatchetCompromisedASender.deep :=
  Proposal.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.SANITY_RatchetCompromisedASender.holds via Proposal.Replay.proof
