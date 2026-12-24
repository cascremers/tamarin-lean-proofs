/-
  Proof of `secret_k_amf` for `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2KeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

open KeyInv

private theorem keyDerived_fresh_s {tr : ExecTrace} (hr : tr.Reachable (theoryTransition rules))
    {d p r s : Bytes} {j : Nat} (hj : ActionAt tr j (LAction.user (Action.KeyDerived d p r s))) :
    isFresh s = true := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, R, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  have hwf := hstep.wf
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [init_UE, List.mem_cons, Action.KeyDerived.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> exact hwf.1
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Action.KeyDerived.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    obtain ⟨-, -, -, rfl⟩ := hact
    simp only [cn_fwd_ho_req_hkd_new_kamf] at hwf
    exact hwf.2.2.2.2.2.2.2.2.2.1
  · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Action.KeyDerived.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    obtain ⟨-, -, -, rfl⟩ := hact
    exact hwf.1
  · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Action.KeyDerived.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> exact hwf.1
  · simp only [init_next_handover, List.mem_cons, Action.KeyDerived.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> exact hwf.2.2.1

theorem secret_k_amf_proof : secret_k_amf := by
  rintro tr h - - p q r s i j ⟨hi, hj⟩
  have hfs : isFresh s = true := keyDerived_fresh_s h hj
  obtain ⟨trP, rfl, hinv⟩ := reachable_n2_inv tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨S, K, hq_sec, hs, hk, hS⟩ := hsec.2.2.1 q rfl
  obtain ⟨_, _, _, hkd⟩ := act_inv hinv hj
  have hkd1 := hkd.1 q rfl
  by_cases hK : ∃ k, ActionAt trP.erase k (LAction.K q : LAction Action)
  · obtain ⟨k, hKk⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hKk
    have hs' := supiOk_later (Trace.prefix_le trP i) hs
    have hk' := seafOk_later (Trace.prefix_le trP i) hk
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji)] at hjc
    rcases hq_sec with rfl | rfl
    · rcases hkd1 with ⟨heq, rfl⟩ | ⟨rfl, heq⟩
      · obtain ⟨rfl, rfl⟩ := kdf_inj heq
        rcases k_amf0_corrupt hinv hs' hk' hjc with ⟨k', hk'⟩ | ⟨⟨k1, hk1⟩, hsc⟩
        · exact .inr (.inl ⟨S, k', hk', ri, hri, hS⟩)
        · rcases hsc with ⟨k2, hk2⟩ | ⟨j', k', X, sk, hj', hk'⟩
          · exact .inr (.inr (.inr ⟨⟨S, k1, hk1, ri, hri, hS⟩, .inl ⟨S, k2, hk2, ri, hri, hS⟩⟩))
          · exact .inr (.inr (.inr ⟨⟨S, k1, hk1, ri, hri, hS⟩, .inr ⟨sk, j', hj', X, k', hk'⟩⟩))
      · exact absurd (kdf_inj heq).1 (fresh_ne_kdf hk.1)
    · rcases hkd1 with ⟨heq, -⟩ | ⟨rfl, heq⟩
      · exact absurd (kdf_inj heq).2 (fresh_ne_pub hfs |>.symm)
      · obtain ⟨h1, -⟩ := kdf_inj heq
        obtain ⟨rfl, rfl⟩ := kdf_inj h1
        rcases k_amf1_corrupt hinv hs' hk' hjc with ⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨⟨k1, hk1⟩, hsc⟩
        · exact .inr (.inl ⟨S, k', hk', ri, hri, hS⟩)
        · exact .inr (.inr (.inl ⟨S, k', hk', ri, hri, hS⟩))
        · rcases hsc with ⟨k2, hk2⟩ | ⟨j', k', X, sk, hj', hk'⟩
          · exact .inr (.inr (.inr ⟨⟨S, k1, hk1, ri, hri, hS⟩, .inl ⟨S, k2, hk2, ri, hri, hS⟩⟩))
          · exact .inr (.inr (.inr ⟨⟨S, k1, hk1, ri, hri, hS⟩, .inr ⟨sk, j', hj', X, k', hk'⟩⟩))
  · exact .inl hK

end «5G_n2_handover»
