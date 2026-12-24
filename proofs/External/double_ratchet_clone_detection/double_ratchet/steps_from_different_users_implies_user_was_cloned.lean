import External.double_ratchet_clone_detection.double_ratchet.Association

namespace double_ratchet.steps_from_different_users_implies_user_was_cloned
open Tamarin.Semantics ThreadOrigin

theorem proof : double_ratchet.steps_from_different_users_implies_user_was_cloned := by
  intro tr adm θ sorted msg_thread1 hthread1 msg_thread2 hthread2 msg_user huser msg_partner hpartner time_j1 time_j2 ⟨a,b,_loss1,_loss2,diff⟩
  exact Association.steps adm θ sorted _ _ huser hpartner a b (fun h => diff (Msg.cls_eq_iff.mp h))

#tamarin_check_axioms proof
end double_ratchet.steps_from_different_users_implies_user_was_cloned
