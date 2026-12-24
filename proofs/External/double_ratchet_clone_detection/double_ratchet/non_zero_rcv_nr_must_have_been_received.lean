import External.double_ratchet_clone_detection.double_ratchet.CounterOrigin

namespace double_ratchet.non_zero_rcv_nr_must_have_been_received
open Tamarin.Semantics ThreadOrigin

theorem proof : double_ratchet.non_zero_rcv_nr_must_have_been_received := by
  intro tr adm θ sorted msg_thread hthread msg_sender hsender msg_receiver hreceiver msg_sndCtr hsndCtr msg_rcvCtr hrcvCtr msg_epochKey hepochKey time_j ⟨step,nonzero,_,noClone⟩
  rcases CounterOrigin.counter adm.1 step with zero | ⟨m,hm,i,le,event⟩ | ⟨i,lt,clone⟩
  · exact (nonzero (Msg.cls_eq_iff.mp zero)).elim
  · exact ⟨m,hm,i,by change i = time_j ∨ i < time_j; exact (Rat.le_iff_lt_or_eq.mp le).symm,event⟩
  · exact (noClone ⟨i,lt,clone⟩).elim

#tamarin_check_axioms proof
end double_ratchet.non_zero_rcv_nr_must_have_been_received
