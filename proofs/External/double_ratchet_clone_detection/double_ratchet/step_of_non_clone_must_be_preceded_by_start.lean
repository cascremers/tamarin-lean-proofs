import External.double_ratchet_clone_detection.double_ratchet.ThreadOrigin
import TamarinDyLean.ProtocolProofs.Coaction

namespace double_ratchet.step_of_non_clone_must_be_preceded_by_start
open Tamarin.Semantics ThreadOrigin

theorem proof : double_ratchet.step_of_non_clone_must_be_preceded_by_start := by
  intro tr adm θ _ msg_senderThread _ msg_sender _ msg_receiver _ time_i ⟨seen,noClone⟩
  obtain ⟨q,lt,born⟩ := start_or_clone adm.1 seen
  rcases born with start | clone
  · exact ⟨q,lt,start⟩
  · exact (noClone ⟨q,lt,clone⟩).elim

#tamarin_check_axioms proof
end double_ratchet.step_of_non_clone_must_be_preceded_by_start
