import External.imessage_pq3.model.KemRatchet

namespace iMessagePQ3.RkFixesKEMSS
open Tamarin.Semantics KemRatchet

theorem proof : iMessagePQ3.RkFixesKEMSS := by
  intro tr adm θ _ msg_rk _ msg_kemSS1 _ msg_kemSS2 _ msg_a1 _ msg_b1 _ msg_c1 _ msg_d1 _ msg_e1 _ msg_f1 _ msg_g1 _ msg_h1 _ msg_i1 _ msg_j1 _ msg_a2 _ msg_b2 _ msg_c2 _ msg_d2 _ msg_e2 _ msg_f2 _ msg_g2 _ msg_h2 _ msg_i2 _ msg_j2 _ msg_id1 _ msg_li1 _ msg_me1 _ msg_them1 _ msg_id2 _ msg_li2 _ msg_me2 _ msg_them2 _ time_t1 time_t2 ⟨_,first,_,second⟩
  exact Msg.cls_eq_iff.mp ((fromKeys adm first).functional (fromKeys adm second) rfl)

#tamarin_check_axioms proof
end iMessagePQ3.RkFixesKEMSS
