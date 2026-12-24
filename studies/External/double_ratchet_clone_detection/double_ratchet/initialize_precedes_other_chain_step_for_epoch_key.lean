import External.double_ratchet_clone_detection.double_ratchet.EpochBudget

import External.double_ratchet_clone_detection.double_ratchet.EpochOrigin

namespace double_ratchet.initialize_precedes_other_chain_step_for_epoch_key
open Tamarin.Semantics ThreadOrigin

theorem proof : double_ratchet.initialize_precedes_other_chain_step_for_epoch_key := by
  intro tr adm θ sorted msg_userThread huserThread msg_user huser msg_partner hpartner msg_epochKey hepochKey msg_sndCtr hsndCtr msg_rcvCtr hrcvCtr time_i time_j ⟨initialized,step,noClone⟩
  obtain ⟨q,order,prior⟩ := (EpochOrigin.chain adm θ sorted step).resolve_right (fun ⟨j,lt,a⟩ => noClone ⟨j,lt,a⟩)
  have same := EpochBudget.unique adm θ sorted _ _ _ _ huserThread huser hpartner prior initialized
  change time_i = time_j ∨ time_j < time_i
  change q = time_j at same
  subst q
  exact order.imp_left Eq.symm

#tamarin_check_axioms proof
end double_ratchet.initialize_precedes_other_chain_step_for_epoch_key
