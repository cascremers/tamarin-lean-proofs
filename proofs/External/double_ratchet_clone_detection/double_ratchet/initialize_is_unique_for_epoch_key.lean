import External.double_ratchet_clone_detection.double_ratchet.EpochBudget

namespace double_ratchet.initialize_is_unique_for_epoch_key
open Tamarin.Semantics

theorem proof : double_ratchet.initialize_is_unique_for_epoch_key := by
  intro tr adm θ sorted msg_user huser msg_userThread huserThread msg_partner hpartner msg_epochKey hepochKey time_i time_j ⟨a,b⟩
  exact EpochBudget.unique adm θ sorted _ _ _ _ huserThread huser hpartner a b

#tamarin_check_axioms proof
end double_ratchet.initialize_is_unique_for_epoch_key
