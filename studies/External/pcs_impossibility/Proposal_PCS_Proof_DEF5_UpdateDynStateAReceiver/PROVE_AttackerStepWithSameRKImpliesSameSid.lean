import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.RootOrigin

namespace Proposal.PROVE_AttackerStepWithSameRKImpliesSameSid
open Tamarin.Semantics RootOrigin

theorem proof : Proposal.PROVE_AttackerStepWithSameRKImpliesSameSid := by
  intro tr adm θ _ msg_cid1 _ msg_cid2 _ msg_sid1 _ msg_sid2 _ msg_uidA1 _ msg_uidA2 _ msg_idA1 _ msg_idA2 _ msg_uidB1 _ msg_uidB2 _ msg_idB1 _ msg_idB2 _ msg_rk _ time_i time_j ⟨a,b⟩
  exact Msg.cls_eq_iff.mp (determinesAttackerStep adm.1 a b rfl)

#tamarin_check_axioms proof
end Proposal.PROVE_AttackerStepWithSameRKImpliesSameSid
