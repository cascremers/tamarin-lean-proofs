import External.double_ratchet_clone_detection.double_ratchet.EpochOrigin

namespace double_ratchet.chain_step_of_non_clone_must_be_preceded_by_unique_initialize
open Tamarin.Semantics ThreadOrigin

theorem proof : double_ratchet.chain_step_of_non_clone_must_be_preceded_by_unique_initialize := by
  intro tr adm θ sorted msg_userThread huserThread msg_user huser msg_partner hpartner msg_epochKey hepochKey msg_sndCtr hsndCtr msg_rcvCtr hrcvCtr time_i ⟨step,noClone,_⟩
  obtain ⟨j,order,init,gap⟩ := (EpochOrigin.latest adm θ sorted step).resolve_right
    (fun ⟨k,lt,a⟩ => noClone ⟨k,lt,a⟩)
  refine ⟨j,order,init,?_⟩
  rintro ⟨other,_,k,jk,ki,seen⟩
  exact gap seen rfl jk ki

#tamarin_check_axioms proof
end double_ratchet.chain_step_of_non_clone_must_be_preceded_by_unique_initialize
