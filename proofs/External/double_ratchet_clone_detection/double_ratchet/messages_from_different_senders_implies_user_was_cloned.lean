import External.double_ratchet_clone_detection.double_ratchet.Association

namespace double_ratchet.messages_from_different_senders_implies_user_was_cloned
open Tamarin.Semantics ThreadOrigin

theorem proof : double_ratchet.messages_from_different_senders_implies_user_was_cloned := by
  intro tr adm θ sorted msg_thread1 hthread1 msg_thread2 hthread2 msg_sender hsender msg_receiver hreceiver msg_m1 hm1 msg_m2 hm2 msg_sndCtr1 hsndCtr1 msg_sndCtr2 hsndCtr2 msg_epochKey1 hepochKey1 msg_epochKey2 hepochKey2 time_j1 time_j2 ⟨a,b,diff⟩
  have s1 := Theory.coaction_prefix adm.1 "SendsMessage" "Step" 3 (by decide +kernel) a
  have s2 := Theory.coaction_prefix adm.1 "SendsMessage" "Step" 3 (by decide +kernel) b
  exact Association.steps adm θ sorted _ _ hsender hreceiver s1 s2 (fun h => diff (Msg.cls_eq_iff.mp h))

#tamarin_check_axioms proof
end double_ratchet.messages_from_different_senders_implies_user_was_cloned
