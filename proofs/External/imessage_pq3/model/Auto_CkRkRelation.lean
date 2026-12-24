import External.imessage_pq3.model.RatchetKeys

namespace iMessagePQ3.Auto_CkRkRelation
open Tamarin.Semantics SessionIndex RatchetKeys

theorem proof : iMessagePQ3.Auto_CkRkRelation := by
  intro tr adm θ _ msg_a1 _ msg_b1 _ msg_c1 _ msg_d1 _ msg_e1 _ msg_f1 _ msg_g1 _ msg_h1 _ msg_i1 _ msg_j1 _ msg_a2 _ msg_b2 _ msg_c2 _ msg_d2 _ msg_e2 _ msg_f2 _ msg_g2 _ msg_h2 _ msg_i2 _ msg_j2 _ msg_rk1 _ msg_rk2 _ msg_ck _ time_t1 time_t2 ⟨first,second⟩
  exact Msg.cls_eq_iff.mp ((keysLink adm.1 first).sameRoot (keysLink adm.1 second) rfl)

#tamarin_check_axioms proof
end iMessagePQ3.Auto_CkRkRelation
