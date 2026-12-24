import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.RecoveryClaim

namespace Proposal.NOPROVE_SessionPCS_FullCompromise
open Tamarin.Semantics GroundExecution ConversationKeys ConversationSessions CompromiseHistory
set_option maxHeartbeats 2600000

theorem proof : Proposal.NOPROVE_SessionPCS_FullCompromise := by
  intro tr adm θ _ ua _ da _ ub _ db _ rk1 _ rk2 _ rk3 _ rk4 _ rk5 _ rk6 _ s1 _ t2 t3 t4 t5
    ⟨⟨⟨⟨⟨ij,ju⟩,sent⟩,received⟩,updated⟩,known⟩
  change RecoveryClaim.Disclosed tr t2 (cls ua) (cls da) (cls ub) (cls db) (∃ v, t2 < v ∧ tr.actionOccursAt (row "CompromiseDevice" [cls ua,cls da]) v)
  apply Classical.byContradiction
  intro absent
  obtain ⟨ex,valid,rfl⟩ := adm.1
  change ex.trace.actionOccursAt (row "UpdateDynamicStateA_Sender" [cls s1,cls ua,cls da,cls ub,cls db,cls rk1,cls rk2]) t2 at sent
  change ex.trace.actionOccursAt (row "UpdateDynamicStateA_Receiver" [cls s1,cls ua,cls da,cls ub,cls db,cls rk3,cls rk4]) t3 at received
  change ex.trace.actionOccursAt (row "ReceiveOrSend" [cls s1,cls ua,cls da,cls ub,cls db,cls rk5,cls rk6]) t4 at updated
  change ex.trace.actionOccursAt (row "AttackerKnows" [cls rk5]) t5 at known
  change t2 < t3 at ij
  change t3 < t4 at ju
  apply RecoveryClaim.resolve adm.2 valid ij ju sent received updated known
  intro i eq
  exact Or.inr ⟨rfl,rfl,RecoveryClaim.sessionQuiet valid (extra := ∃ v, t2 < v ∧ ex.trace.actionOccursAt (row "CompromiseDevice" [cls ua,cls da]) v)
    (by rw [← eq]; exact absent)⟩

#tamarin_check_axioms proof
end Proposal.NOPROVE_SessionPCS_FullCompromise
