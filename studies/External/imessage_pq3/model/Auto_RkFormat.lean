import External.imessage_pq3.model.RatchetKeys

namespace iMessagePQ3.Auto_RkFormat
open Tamarin.Semantics SessionIndex RatchetKeys

theorem proof : iMessagePQ3.Auto_RkFormat := by
  intro tr adm θ _ msg_rk _ msg_a _ msg_b _ msg_c _ msg_d _ msg_e _ msg_f _ msg_g _ msg_h _ msg_i _ msg_k _ msg_l _ time_t seen
  obtain ⟨m,shape,_⟩ := (keysLink adm.1 seen).material
  exact ⟨m.seed.term,m.seed.built,Msg.cls_eq_iff.mp shape⟩

#tamarin_check_axioms proof
end iMessagePQ3.Auto_RkFormat
