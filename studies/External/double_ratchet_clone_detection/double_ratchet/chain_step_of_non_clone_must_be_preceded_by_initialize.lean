import External.double_ratchet_clone_detection.double_ratchet.EpochOrigin

namespace double_ratchet.chain_step_of_non_clone_must_be_preceded_by_initialize
open Tamarin.Semantics ThreadOrigin

theorem proof : double_ratchet.chain_step_of_non_clone_must_be_preceded_by_initialize := by
  intro tr adm θ sorted msg_userThread huserThread msg_user huser msg_partner hpartner msg_epochKey hepochKey msg_sndCtr hsndCtr msg_rcvCtr hrcvCtr time_i ⟨step,_,noClone⟩
  exact (EpochOrigin.chain adm θ sorted step).resolve_right (fun ⟨j,lt,a⟩ => noClone ⟨j,lt,a⟩)

#tamarin_check_axioms proof
end double_ratchet.chain_step_of_non_clone_must_be_preceded_by_initialize
