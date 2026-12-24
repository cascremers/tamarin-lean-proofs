/-
  Design document §16 (D70, D81): the lemmas `injectiveagreement_ue_enb_k_enb` and
  `injectiveagreement_enb_ue_k_enb` of
  `examples/wisec21-5G-handover/inter-5G/5GS_to_EPS_over_N26/5G_handover.spthy`, proven with Bob
  DyLean's methodology, without hypotheses (the labels and invariants are those of
  `Handover5gsToEpsProofs`, whose encryption predicate of `K_gNB` names the gNB step that forwarded a
  `ho_cmd`: `gnbFwd`, D81 and §17 item 8).

  The origin lemmas say which step stored each fact of the chain from the UE's `ho_cmd` back to the
  eNB step that logs `Running`: the gNB's `St_2_gNB` (`st2gnb_prod`, `st1gnb_prod`: the UE's session,
  by its fresh `K_AMF`), the `ho_cmd` (`hocmd_prod`: the AMF step of the session's `St_1_AMF`, by its
  fresh `gNB_UE_ID`), the `ffr_res` (`ffrres_prod`, `st1mme_prod`), the MME's `fr_req`
  (`frreq_full`), the `s1_ho_req_ack` (`ack_prod`) and the `s1_ho_req` (`s1req_prod`, `mme_nh`: the
  MME's fresh `MME_UE_S1AP_ID`). The AMF step of a `K_AMF` is unique (`amf_step_unique`: it consumes the
  `St_1_AMF` that `init_UE` stores once, in a linear trace), so the stored `!Handover_Session`s of the
  chain agree. A message injected into a secure channel names an honest party of the commit
  (`Rev(_, 'secureChannel')`), and a known `K_gNB` was revealed (`gnb_key`).

  The eNB's direction: the UE's `handover_complete` under `K_eNB*` names the UE step that logged
  `Running` (the encryption predicate's second form), and a known `K_eNB*` reveals `NH` (`kenb_core`,
  `nh_core`, as in `secret_k_enb_star`). Two eNB commits of one `K_eNB*` need two `s1_ho_req`s of one
  `NH`; one `SndS` is received at most once in a linear trace (`rcvs_sec`, `sec_src`, `rcvs_same`), and
  the `fr_req`s of an `NH` all come from the session's one AMF step, so one of the messages was injected:
  into the eNB's channel (`Rev(eNB, 'secureChannel')`), or as an `fr_req`, which reveals `NH`.
-/
import Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.Theory
import Distribution.examples.wisec21_5G_handover.inter_5G._5GS_to_EPS_over_N26._5G_handover.Handover5gsToEpsProofs

open DY Tamarin
open Tamarin.Notation

namespace «5gs_to_eps_over_n26_handover»

section Origin

variable {es : List (Entry Fact Action)}

/-- A stored `ho_cmd` was sent by the AMF step `amf_rcv_fr_res_snd_ho_cmd`, with its stored `St_2_AMF` and its received `ffr_res`. -/
theorem hocmd_prod (hes : ReachableE rules es) {i : Nat} {cid A B gid n a : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cid A B ⟪pub "ho_cmd", gid, n, a⟫)))) :
    ∃ (u u3 : Nat) (Ka K NH M e S cid' : Bytes),
      es[u]? = some (.st (.user (Fact.St_2_AMF A Ka K a NH n M e B S gid))) ∧
      es[u3]? = some (.st (.user (Fact.RcvS cid' M A ⟪pub "ffr_res", gid, n⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [amf_rcv_fr_res_snd_ho_cmd, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [amf_rcv_fr_res_snd_ho_cmd] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [amf_rcv_fr_res_snd_ho_cmd]))
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [amf_rcv_fr_res_snd_ho_cmd]))
      simp only [amf_rcv_fr_res_snd_ho_cmd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
        Prem.fact] at hu0 hu3
      match c, hc with
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, rfl, rfl, rfl⟩ := this
        exact ⟨u0, u3, _, _, _, _, _, _, _, hu0, hu3⟩
      | 0, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `ffr_res` was sent by the MME step `mme_rcv_ack_snd_fr_res`, with its stored `St_1_MME` and its received `s1_ho_req_ack` over its S1 channel. -/
theorem ffrres_prod (hes : ReachableE rules es) {i : Nat} {cid M A gid n : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cid M A ⟪pub "ffr_res", gid, n⟫)))) :
    ∃ (u u2 u3 : Nat) (Ka NH e mid cs eid : Bytes),
      es[u]? = some (.st (.user (Fact.St_1_MME M Ka NH n A gid e mid))) ∧
      es[u2]? = some (.st (.user (Fact.S1 cs e M))) ∧
      es[u3]? = some (.st (.user (Fact.RcvS cs e M ⟪pub "s1_ho_req_ack", mid, eid, n⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [mme_rcv_ack_snd_fr_res, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [mme_rcv_ack_snd_fr_res] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_ack_snd_fr_res]))
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [mme_rcv_ack_snd_fr_res]))
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [mme_rcv_ack_snd_fr_res]))
      simp only [mme_rcv_ack_snd_fr_res, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
        Prem.fact] at hu0 hu2 hu3
      match c, hc with
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, rfl, rfl⟩ := this
        exact ⟨u0, u2, u3, _, _, _, _, _, _, hu0, hu2, hu3⟩
      | 0, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `s1_ho_req_ack` was sent by the eNB step `enb_rcv_s1_ho_req_snd_ack`, which logged `Running` and read a stored `!Handover_Session` and the `s1_ho_req` from the same S1 channel. -/
theorem ack_prod (hes : ReachableE rules es) {i : Nat} {cs e M mid eid n : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cs e M ⟪pub "s1_ho_req_ack", mid, eid, n⟫)))) :
    ∃ (ev u2 u3 : Nat) (NH A g S : Bytes),
      ActionAt (build es) ev (LAction.user (Action.Running e S ⟪pub "UE", pub "eNB", ⟪pub "K_eNB_star", KDF NH e⟫⟫)) ∧
      es[u2]? = some (.st (.user (Fact.Handover_Session NH ⟪A, M, g, e, S⟫))) ∧
      es[u3]? = some (.st (.user (Fact.RcvS cs M e ⟪pub "s1_ho_req", mid, NH, n⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [enb_rcv_s1_ho_req_snd_ack, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [enb_rcv_s1_ho_req_snd_ack] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [enb_rcv_s1_ho_req_snd_ack]))
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [enb_rcv_s1_ho_req_snd_ack]))
      simp only [enb_rcv_s1_ho_req_snd_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
        Prem.fact] at hu2 hu3
      match c, hc with
      | 2, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, rfl, rfl, rfl⟩ := this
        refine ⟨pre.length + enb_rcv_s1_ho_req_snd_ack.nFresh, u2, u3, _, _, _, _, ?_, hu2, hu3⟩
        rw [actionAt_build trace_disjoint]
        exact ⟨_, hstep.event, by simp [Rule.instAt, mkInstance, enb_rcv_s1_ho_req_snd_ack,
          enb_rcv_s1_ho_req_snd_ack.K_eNB_star]⟩
      | 0, _ | 1, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `s1_ho_req` was sent by an MME step `mme_rcv_fr_req_snd_s1_ho_req`, whose fresh `MME_UE_S1AP_ID` it carries. -/
theorem s1req_prod (hes : ReachableE rules es) {i : Nat} {cs M e mid NH n : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cs M e ⟪pub "s1_ho_req", mid, NH, n⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : mme_rcv_fr_req_snd_s1_ho_req.Vars) (hs : List Nat),
      StepAt rules es p mme_rcv_fr_req_snd_s1_ho_req σ hs ∧ σ.NH = NH ∧ mid = freshValue (p.length + 0) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [mme_rcv_fr_req_snd_s1_ho_req, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [mme_rcv_fr_req_snd_s1_ho_req] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      match c, hc with
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, h5, rfl, -⟩ := this
        refine ⟨pre, σ, _, hstep, rfl, ?_⟩
        rw [← h5]
        (try dsimp only [mme_rcv_fr_req_snd_s1_ho_req.MME_UE_S1AP_ID])
        exact freshVec_get _ _ 0 (by decide)
      | 0, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `St_1_MME` is the first conclusion of an MME step, with its fresh `MME_UE_S1AP_ID` and its received `fr_req`. -/
theorem st1mme_prod (hes : ReachableE rules es) {u : Nat} {M Ka NH n A gid e mid : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_MME M Ka NH n A gid e mid)))) :
    ∃ (p : List (Entry Fact Action)) (σ : mme_rcv_fr_req_snd_s1_ho_req.Vars) (hs : List Nat),
      StepAt rules es p mme_rcv_fr_req_snd_s1_ho_req σ hs ∧ mid = freshValue (p.length + 0) 32 ∧ σ.NH = NH ∧
      ∃ (u3 : Nat) (c26 : Bytes), es[u3]? = some (.st (.user (Fact.RcvS c26 A M ⟪pub "fr_req", Ka, gid, e, NH, n⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [mme_rcv_fr_req_snd_s1_ho_req, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [mme_rcv_fr_req_snd_s1_ho_req] using this
  match hs, hln with
  | [u0, u1, u2, u3, u4], _ =>
    obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [mme_rcv_fr_req_snd_s1_ho_req]))
    simp only [mme_rcv_fr_req_snd_s1_ho_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu3
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_MME.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8⟩ := hf
      refine ⟨pre, σ, _, hstep, ?_, rfl, u3, _, hu3⟩
      rw [← h8]
      (try dsimp only [mme_rcv_fr_req_snd_s1_ho_req.MME_UE_S1AP_ID])
      exact freshVec_get _ _ 0 (by decide)
    | 1, _ => simp at hf

/-- A stored `St_2_gNB` was stored by `gnb_snd_ho_req`, which consumed a `St_1_gNB` with the same values. -/
theorem st2gnb_prod (hes : ReachableE rules es) {u : Nat} {g Kg A gid e : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_2_gNB g Kg A gid e)))) :
    ∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.St_1_gNB g Kg A gid e))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [gnb_snd_ho_req, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [gnb_snd_ho_req] using this
  match hs, hln with
  | [u0, u1], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [gnb_snd_ho_req]))
    simp only [gnb_snd_ho_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_2_gNB.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨u0, hu0⟩
    | 1, _ => simp at hf

/-- A stored `St_1_gNB` is a conclusion of `init_UE`: its key is `KDF(K_AMF, 'MAX_NAS_COUNT')` for the step's fresh `K_AMF`. -/
theorem st1gnb_prod (hes : ReachableE rules es) {u : Nat} {g Kg A gid e : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_gNB g Kg A gid e)))) :
    ∃ (p : List (Entry Fact Action)) (σ : init_UE.Vars) (hs : List Nat),
      StepAt rules es p init_UE σ hs ∧ Kg = KDF (freshValue (p.length + 1) 32) MAX ∧
      gid = freshValue (p.length + 0) 32 ∧ g = σ.gNB_ID ∧ A = σ.AMF_ID ∧ e = σ.eNB_ID := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [init_UE, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ => simp at hf
  | 2, _ => simp at hf
  | 3, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_gNB.injEq] at hf
    obtain ⟨rfl, h2, rfl, h4, rfl⟩ := hf
    refine ⟨pre, σ, hs, hstep, ?_, ?_, rfl, rfl, rfl⟩
    · rw [← h2]
      (try dsimp only [init_UE.K_AMF, init_UE.gNB_UE_ID, init_UE.K_gNB, init_UE.NAS_COUNT])
      rw [freshVec_get _ _ 1 (by decide)]
    · rw [← h4]
      (try dsimp only [init_UE.K_AMF, init_UE.gNB_UE_ID, init_UE.K_gNB, init_UE.NAS_COUNT])
      exact freshVec_get _ _ 0 (by decide)
  | 4, _ => simp at hf

/-- A stored `St_1_UE` is a conclusion of `init_UE`, with its fresh `K_AMF`. -/
theorem st1ue_prod (hes : ReachableE rules es) {u : Nat} {S K Kg A g e : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_UE S K Kg A g e)))) :
    ∃ (p : List (Entry Fact Action)) (σ : init_UE.Vars) (hs : List Nat),
      StepAt rules es p init_UE σ hs ∧ K = freshValue (p.length + 1) 32 ∧ S = σ.SUPI ∧ A = σ.AMF_ID ∧
      g = σ.gNB_ID ∧ e = σ.eNB_ID ∧ u = p.length + init_UE.nFresh + 1 + 2 ∧ Kg = KDF K MAX := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [init_UE, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ => simp at hf
  | 2, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_UE.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    refine ⟨pre, σ, hs, hstep, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (try dsimp only [init_UE.K_AMF, init_UE.gNB_UE_ID, init_UE.K_gNB, init_UE.NAS_COUNT])
    exact freshVec_get _ _ 1 (by decide)
  | 3, _ => simp at hf
  | 4, _ => simp at hf

/-- A stored `St_1_AMF` is a conclusion of `init_UE`, with its fresh `gNB_UE_ID` and `K_AMF`. -/
theorem st1amf_full (hes : ReachableE rules es) {u : Nat} {A K nas S gid : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_AMF A K nas S gid)))) :
    ∃ (p : List (Entry Fact Action)) (σ : init_UE.Vars) (hs : List Nat),
      StepAt rules es p init_UE σ hs ∧ K = freshValue (p.length + 1) 32 ∧ gid = freshValue (p.length + 0) 32 ∧
      A = σ.AMF_ID ∧ S = σ.SUPI ∧ u = p.length + init_UE.nFresh + 1 + 4 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [init_UE, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ => simp at hf
  | 2, _ => simp at hf
  | 3, _ => simp at hf
  | 4, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_AMF.injEq] at hf
    obtain ⟨rfl, h2, -, rfl, h5⟩ := hf
    refine ⟨pre, σ, hs, hstep, ?_, ?_, rfl, rfl, rfl⟩
    · rw [← h2]
      (try dsimp only [init_UE.K_AMF, init_UE.gNB_UE_ID, init_UE.K_gNB, init_UE.NAS_COUNT])
      exact freshVec_get _ _ 1 (by decide)
    · rw [← h5]
      (try dsimp only [init_UE.K_AMF, init_UE.gNB_UE_ID, init_UE.K_gNB, init_UE.NAS_COUNT])
      exact freshVec_get _ _ 0 (by decide)

/-- A stored `St_2_AMF` is the first conclusion of an AMF step `amf_rcv_ho_req_snd_fr_req`. -/
theorem st2amf_prod (hes : ReachableE rules es) {u : Nat} {A Ka K nas NH ncc M e g S gid : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_2_AMF A Ka K nas NH ncc M e g S gid)))) :
    ∃ (p : List (Entry Fact Action)) (σ : amf_rcv_ho_req_snd_fr_req.Vars) (hs : List Nat),
      StepAt rules es p amf_rcv_ho_req_snd_fr_req σ hs ∧ A = σ.AMF_ID ∧ K = σ.K_AMF ∧ nas = σ.NAS_COUNT ∧
      NH = nh0 (KDF σ.K_AMF σ.NAS_COUNT) ∧ M = σ.MME_ID ∧ e = σ.eNB_ID ∧ g = σ.gNB_ID ∧ S = σ.SUPI ∧
      gid = σ.gNB_UE_ID := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [amf_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_2_AMF.injEq] at hf
    obtain ⟨rfl, -, rfl, rfl, h5, -, rfl, rfl, rfl, rfl, rfl⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, rfl, rfl, by rw [← h5], rfl, rfl, rfl, rfl, rfl⟩
  | 1, _ => simp at hf
  | 2, _ => simp at hf
  | 3, _ => simp at hf
  | 4, _ => simp at hf

/-- A stored `!Handover_Session` is the second conclusion of an AMF step, for its `NH`. -/
theorem hs_prod (hes : ReachableE rules es) {u : Nat} {NH A M g e S : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Handover_Session NH ⟪A, M, g, e, S⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : amf_rcv_ho_req_snd_fr_req.Vars) (hs : List Nat),
      StepAt rules es p amf_rcv_ho_req_snd_fr_req σ hs ∧ NH = nh0 (KDF σ.K_AMF σ.NAS_COUNT) ∧ A = σ.AMF_ID ∧
      M = σ.MME_ID ∧ g = σ.gNB_ID ∧ e = σ.eNB_ID ∧ S = σ.SUPI := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [amf_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Handover_Session.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    have := tuple_inj sig_known rfl (by simp) h2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    exact ⟨pre, σ, hs, hstep, by rw [← h1], rfl, rfl, rfl, rfl, rfl⟩
  | 2, _ => simp at hf
  | 3, _ => simp at hf
  | 4, _ => simp at hf

/-- A stored `fr_req` is the fifth conclusion of an AMF step, with its `gNB_UE_ID`, `eNB_ID` and `NH`. -/
theorem frreq_full (hes : ReachableE rules es) {i : Nat} {cid A B Ka gid e NH ncc : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cid A B ⟪pub "fr_req", Ka, gid, e, NH, ncc⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : amf_rcv_ho_req_snd_fr_req.Vars) (hs : List Nat),
      StepAt rules es p amf_rcv_ho_req_snd_fr_req σ hs ∧ A = σ.AMF_ID ∧ B = σ.MME_ID ∧ gid = σ.gNB_UE_ID ∧
      e = σ.eNB_ID ∧ NH = nh0 (KDF σ.K_AMF σ.NAS_COUNT) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [amf_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [amf_rcv_ho_req_snd_fr_req] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      match c, hc with
      | 4, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, -, rfl, rfl, h5, -⟩ := this
        exact ⟨pre, σ, _, hstep, rfl, rfl, rfl, rfl, by rw [← h5]⟩
      | 0, _ | 1, _ | 2, _ | 3, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- **Two AMF steps for one `K_AMF` are one step**: each consumed the `St_1_AMF` of its `K_AMF`, which
    `init_UE` stores once (a fresh value), and a linear trace consumes it once. -/
theorem amf_step_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : amf_rcv_ho_req_snd_fr_req.Vars} {hs hs' : List Nat}
    (h1 : StepAt rules es p amf_rcv_ho_req_snd_fr_req σ hs) (h2 : StepAt rules es p' amf_rcv_ho_req_snd_fr_req σ' hs')
    (hK : σ.K_AMF = σ'.K_AMF) : p.length = p'.length := by
  have hln : hs.length = 4 := by have := h1.checks.1; simpa [amf_rcv_ho_req_snd_fr_req] using this
  have hln' : hs'.length = 4 := by have := h2.checks.1; simpa [amf_rcv_ho_req_snd_fr_req] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1, u2, u3], _, [v0, v1, v2, v3], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [amf_rcv_ho_req_snd_fr_req]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [amf_rcv_ho_req_snd_fr_req]))
    simp only [amf_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu0 hv0
    obtain ⟨q, τ, hsq, hq, hK1, -, -, -, hu⟩ := st1amf_full hes hu0
    obtain ⟨q', τ', hsq', hq', hK1', -, -, -, hu'⟩ := st1amf_full hes hv0
    rw [hK] at hK1
    obtain ⟨hql, -, -⟩ := hq.fresh_unique rule_names_nodup hq' (by decide) (by decide) (hK1.symm.trans hK1')
    have huv : u0 = v0 := by rw [hu, hu', hql]
    subst huv
    have hl1 : (amf_rcv_ho_req_snd_fr_req.instAt σ [u0, u1, u2, u3] p.length).linear[0]? = some u0 := by
      simp [Rule.instAt, mkInstance, amf_rcv_ho_req_snd_fr_req, Prem.isLinear]
    have hl2 : (amf_rcv_ho_req_snd_fr_req.instAt σ' [u0, v1, v2, v3] p'.length).linear[0]? = some u0 := by
      simp [Rule.instAt, mkInstance, amf_rcv_ho_req_snd_fr_req, Prem.isLinear]
    obtain ⟨h, -⟩ := hl _ _ 0 0 _ _ _ h1.event h2.event hl1 hl2
    simpa [amf_rcv_ho_req_snd_fr_req] using h

/-- **The `s1_ho_req` with an MME's fresh `MME_UE_S1AP_ID` carries the `NH` of its `St_1_MME`.** -/
theorem mme_nh (hes : ReachableE rules es) {u i : Nat} {M Ka NH n A gid e mid cs M' e' NH' n' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_MME M Ka NH n A gid e mid))))
    (hi : es[i]? = some (.st (.user (Fact.SndS cs M' e' ⟪pub "s1_ho_req", mid, NH', n'⟫)))) : NH' = NH := by
  obtain ⟨p, σ, hs, hst, hmid, hnh, -⟩ := st1mme_prod hes hu
  obtain ⟨p', σ', hs', hst', hnh', hmid'⟩ := s1req_prod hes hi
  obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hmid.symm.trans hmid')
  have := hst.conc_eq hst' hp 0 (by simp [mme_rcv_fr_req_snd_s1_ho_req]) (by simp [mme_rcv_fr_req_snd_s1_ho_req])
  simp only [mme_rcv_fr_req_snd_s1_ho_req, List.getElem_cons_zero, Fact.St_1_MME.injEq] at this
  rw [← hnh', ← hnh]; exact this.2.2.1.symm

/-- Two `init_UE` steps with the same fresh `K_AMF` are one step, with the same values. -/
theorem init_same (hes : ReachableE rules es) {p p' : List (Entry Fact Action)} {σ σ' : init_UE.Vars}
    {hs hs' : List Nat} (h1 : StepAt rules es p init_UE σ hs) (h2 : StepAt rules es p' init_UE σ' hs')
    (hK : freshValue (p.length + 1) 32 = freshValue (p'.length + 1) 32) :
    p.length = p'.length ∧ σ.SUPI = σ'.SUPI ∧ σ.AMF_ID = σ'.AMF_ID ∧ σ.gNB_ID = σ'.gNB_ID ∧ σ.eNB_ID = σ'.eNB_ID := by
  obtain ⟨hp, -, -⟩ := h1.fresh_unique rule_names_nodup h2 (by decide) (by decide) hK
  have := h1.conc_eq h2 hp 2 (by simp [init_UE]) (by simp [init_UE])
  simp only [init_UE, List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_UE.injEq] at this
  exact ⟨hp, this.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩

/-- A UE's `Commit` of a `K_eNB*` was logged by `ue_rcv_ho_cmd_snd_ho_complete`. -/
theorem commit_prod (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action} {a b r : Bytes}
    (hi : es[i]? = some (.ev ri))
    (hm : LAction.user (Action.Commit a b ⟪pub "UE", pub "eNB", ⟪pub "K_eNB_star", r⟫⟫) ∈ ri.actions) :
    ∃ (p : List (Entry Fact Action)) (σ : ue_rcv_ho_cmd_snd_ho_complete.Vars) (hs : List Nat),
      StepAt rules es p ue_rcv_ho_cmd_snd_ho_complete σ hs ∧ i = p.length + 0 ∧
      ri = ue_rcv_ho_cmd_snd_ho_complete.instAt σ hs p.length ∧ a = σ.SUPI ∧ b = σ.eNB_ID ∧
      r = KDF (nh0 (KDF σ.K_AMF σ.NAS_COUNT)) σ.eNB_ID := by
  obtain ⟨pre, rl, σ, hs, hstep, hpos, rfl, ha⟩ := user_action_origin hes hi hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at ha; done)
  · simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_cons, Action.Commit.injEq, reduceCtorEq, List.not_mem_nil,
      or_false, false_or] at ha
    obtain ⟨rfl, rfl, h3⟩ := ha
    have := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, h4⟩ := this
    obtain ⟨-, rfl⟩ := pair_inj' h4
    exact ⟨pre, σ, hs, hstep, hpos, rfl, rfl, rfl, rfl⟩
  · simp only [enb_rcv_ho_complete_snd_ho_notify, List.mem_cons, Action.Commit.injEq, reduceCtorEq,
      List.not_mem_nil, or_false, false_or] at ha
    exact (tag_ne (by decide) ha.2.2).elim

end Origin

section Origin2

variable {es : List (Entry Fact Action)}

/-- An AMF step whose `gNB_UE_ID` is the fresh one of an `init_UE` step consumed that step's `St_1_AMF`:
    its `K_AMF`, SUPI and AMF are that step's. -/
theorem amf_of_gid (hes : ReachableE rules es) {p3 q : List (Entry Fact Action)}
    {σ3 : amf_rcv_ho_req_snd_fr_req.Vars} {τ : init_UE.Vars} {hs3 hsq : List Nat}
    (h3 : StepAt rules es p3 amf_rcv_ho_req_snd_fr_req σ3 hs3) (hq : StepAt rules es q init_UE τ hsq)
    (hgid : σ3.gNB_UE_ID = freshValue (q.length + 0) 32) :
    σ3.K_AMF = freshValue (q.length + 1) 32 ∧ σ3.SUPI = τ.SUPI ∧ σ3.AMF_ID = τ.AMF_ID := by
  have hln : hs3.length = 4 := by have := h3.checks.1; simpa [amf_rcv_ho_req_snd_fr_req] using this
  match hs3, hln, h3 with
  | [u0, u1, u2, u3], _, h3 =>
    obtain ⟨-, hu0⟩ := h3.prem _ (List.getElem_mem (n := 0) (by simp [amf_rcv_ho_req_snd_fr_req]))
    simp only [amf_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu0
    obtain ⟨q', τ', hsq', hq', hK, hg, hA, hS, -⟩ := st1amf_full hes hu0
    obtain ⟨hql, -, -⟩ := hq'.fresh_unique rule_names_nodup hq (by decide) (by decide) (hg.symm.trans hgid)
    obtain ⟨-, hS', hA', -, -⟩ := init_same hes hq' hq (by rw [hql])
    exact ⟨by rw [hK, hql], by rw [hS, hS'], by rw [hA, hA']⟩

/-- Two AMF steps at one position have the same values. -/
theorem amf_same {p p' : List (Entry Fact Action)} {σ σ' : amf_rcv_ho_req_snd_fr_req.Vars} {hs hs' : List Nat}
    (h1 : StepAt rules es p amf_rcv_ho_req_snd_fr_req σ hs) (h2 : StepAt rules es p' amf_rcv_ho_req_snd_fr_req σ' hs')
    (hp : p.length = p'.length) :
    σ.AMF_ID = σ'.AMF_ID ∧ σ.K_AMF = σ'.K_AMF ∧ σ.NAS_COUNT = σ'.NAS_COUNT ∧ σ.MME_ID = σ'.MME_ID ∧
      σ.eNB_ID = σ'.eNB_ID ∧ σ.gNB_ID = σ'.gNB_ID ∧ σ.SUPI = σ'.SUPI := by
  have := h1.conc_eq h2 hp 0 (by simp [amf_rcv_ho_req_snd_fr_req]) (by simp [amf_rcv_ho_req_snd_fr_req])
  simp only [amf_rcv_ho_req_snd_fr_req, List.getElem_cons_zero, Fact.St_2_AMF.injEq] at this
  obtain ⟨h1, -, h3, h4, -, -, h7, h8, h9, h10, -⟩ := this
  exact ⟨h1, h3, h4, h7, h8, h9, h10⟩

theorem es_of_at {i : Nat} {f : Fact} (h : ((build es).at? i : Option (StE Fact)) = some ⟨LFact.user f⟩) :
    es[i]? = some (.st (.user f)) := by
  rw [at?_build_st trace_disjoint] at h
  cases he : es[i]? with
  | none => simp [he] at h
  | some en => cases en <;> simp_all [Entry.st?]

end Origin2

/-- A publishable `K_gNB = KDF(K_AMF, 'MAX_NAS_COUNT')`: `K_AMF` was revealed to its AMF, or `K_gNB` to its
    UE (as in `secret_k_gnb`). -/
theorem gnb_key {trP : ProofTrace} (hinv : trP.Invariant) {j k : Nat} {K A S : Bytes}
    (hk : amfKey K A S (trP.prefix j)) (hp : (KDF K MAX).Publishable (trP.prefix k)) :
    (∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev A ⟪pub "K_AMF", K⟫))) ∨
      ∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev S ⟪pub "K_gNB", KDF K MAX⟫)) := by
  obtain ⟨hk1, g, hku⟩ := hk
  have hkw := Bytes.wellFormed_of_invariant _ _ hk1.2.1
  have hlab := amf_trP hk1
  have hkc : ((KDF K MAX).label trP).IsCorrupt trP.erase := by
    have := corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (prefix_erase_le trP k) hp.2)
    rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hp.1)] at this
  have hkc' : ((node "KDF" [K, MAX]).label trP).IsCorrupt trP.erase := by rw [← ek]; exact hkc
  rcases kdf_corrupt (c := "KDF") kdf_role (by decide) hkc' with hkdf | hall
  · rcases hkdf with ⟨k', X, t, hk'⟩ | ⟨Ka, hcd, -⟩ | ⟨j', X, Y, -, hkd', -⟩
    · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
      rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) not_fresh_kdf
      · obtain ⟨A', K', S', g', -, hx, -⟩ := hrev.2.1 _ rfl
        exact absurd (kdf_inj hx).2 (pub_ne (by decide))
      · obtain ⟨S', g', K', A', hmem', hx, -, hki', hku'⟩ := hrev.2.2.1 _ rfl
        obtain ⟨rfl, -⟩ := kdf_inj hx
        rcases usage_or_corrupt hkw hku with hu | hc
        · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
          · obtain ⟨-, rfl, -⟩ := amfUsage_inj (hu'.symm.trans hu)
            exact .inr ⟨k', rk, hrk, hmem'⟩
          · rw [hlab] at hc; exact .inl hc
        · rw [hlab] at hc; exact .inl hc
      · obtain ⟨NH, e, hx, he, -⟩ := hrev.2.2.2.1 _ rfl
        obtain ⟨-, rfl⟩ := kdf_inj hx
        exact absurd he (by rw [pub_not_fresh]; decide)
      · obtain ⟨K', -, hx, -⟩ := hrev.2.2.2.2.1 _ rfl
        exact absurd (kdf_inj hx).1 (fresh_ne_kdf hk1.1)
    · simp only [List.cons.injEq] at hcd
      exact absurd hcd.2.1.symm kdf_ne_pub
    · obtain ⟨r2, hr2, -, hkdi⟩ := act_inv hinv hkd'
      obtain ⟨K', A', S', g', hx, -⟩ := hkdi.2.2.1 _ rfl
      exact absurd (kdf_inj hx).2 (pub_ne (by decide))
  · have hc := hall K (by simp)
    rw [hlab] at hc
    exact .inl hc

/-- **`injectiveagreement_ue_enb_k_enb`**, with the stored premises (D81) and the key-aware encryption
    predicate (§17 item 8): the UE's `ho_cmd` under `K_gNB` was forwarded by the gNB of its session (or
    `K_gNB` is known: revealed to the UE, or `K_AMF` to its AMF); the gNB received it from the AMF step
    of its session's `St_1_AMF`, which received the `ffr_res` from the MME step of the `s1_ho_req_ack`,
    which the eNB step that logs `Running` sent; its `NH` and `eNB` are the UE's (the AMF step of a
    `K_AMF` is unique, and the MME's fresh `MME_UE_S1AP_ID` names its step), and an injected message
    names an honest party. A UE commit consumes the `St_1_UE` of its fresh `K_AMF`, once. -/
theorem injectiveagreement_ue_enb_k_enb_proof : injectiveagreement_ue_enb_k_enb := by
  rintro tr h hlin - a b r i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨p, σ, hs, hst, hpos, rfl, rfl, rfl, rfl⟩ := commit_prod hes hri hmem
  have Hon : ∀ X, LAction.user (Action.Honest X) ∈ (ue_rcv_ho_cmd_snd_ho_complete.instAt σ hs p.length).actions →
      ActionAt trP.erase i (LAction.user (Action.Honest X)) := fun X hX => by
    rw [hes_eq, actionAt_build trace_disjoint]; exact ⟨_, hri, hX⟩
  have hHA := Hon σ.AMF_ID (by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_snd_ho_complete])
  have hHM := Hon σ.MME_ID (by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_snd_ho_complete])
  have hHe := Hon σ.eNB_ID (by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_snd_ho_complete])
  have hHg := Hon σ.gNB_ID (by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_snd_ho_complete])
  have hHS := Hon σ.SUPI (by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_snd_ho_complete])
  have viaRcv : ∀ {k : Nat} {cid A B m : Bytes}, es[k]? = some (.st (.user (Fact.RcvS cid A B m))) →
      ActionAt trP.erase i (LAction.user (Action.Honest B)) →
      (∃ i' : Nat, es[i']? = some (.st (.user (Fact.SndS cid A B m)))) ∨
        ∃ (X data : Bytes) (k : Nat), ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
    intro k cid A B m hk hB
    rcases rcvs_origin hes hk with h | ⟨⟨k0, hk0⟩, -⟩
    · exact .inl h
    · rw [← hes_eq] at hk0; exact .inr ⟨B, _, k0, hk0, hB⟩
  -- the UE step's premises
  have hln : hs.length = 3 := by have := hst.checks.1; simpa [ue_rcv_ho_cmd_snd_ho_complete] using this
  obtain ⟨u0, u1, u2, rfl⟩ : ∃ u0 u1 u2, hs = [u0, u1, u2] := by
    match hs, hln with | [u0, u1, u2], _ => exact ⟨u0, u1, u2, rfl⟩
  obtain ⟨-, hu0⟩ := hst.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ho_cmd_snd_ho_complete]))
  obtain ⟨-, hu1⟩ := hst.prem _ (List.getElem_mem (n := 1) (by simp [ue_rcv_ho_cmd_snd_ho_complete]))
  obtain ⟨-, hu2⟩ := hst.prem _ (List.getElem_mem (n := 2) (by simp [ue_rcv_ho_cmd_snd_ho_complete]))
  simp only [ue_rcv_ho_cmd_snd_ho_complete, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
    List.getElem_cons_succ, Prem.fact] at hu0 hu1 hu2
  have hu1' : es[u1]? = some (.st (.user (Fact.Handover_Session (nh0 (KDF σ.K_AMF σ.NAS_COUNT))
      ⟪σ.AMF_ID, σ.MME_ID, σ.gNB_ID, σ.eNB_ID, σ.SUPI⟫))) := hu1
  have hu2' : es[u2]? = some (.st (.In (node "senc" [⟪pub "ho_cmd", σ.eNB_ID, σ.NCC, σ.NAS_COUNT⟫, σ.K_gNB]))) := by
    rw [← esenc]; exact hu2
  -- the received `ho_cmd`
  obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu2'
  have hK : ActionAt trP.erase p0.length
      (LAction.K (node "senc" [⟪pub "ho_cmd", σ.eNB_ID, σ.NCC, σ.NAS_COUNT⟫, σ.K_gNB]) : LAction Action) := by
    rw [hes_eq, actionAt_build trace_disjoint]
    refine ⟨isendInst (node "senc" [⟪pub "ho_cmd", σ.eNB_ID, σ.NCC, σ.NAS_COUNT⟫, σ.K_gNB]), ?_,
      by simp [isendInst]⟩
    rw [getElem?_of_prefix hp0 (by simp)]
    simp
  obtain ⟨rk, hrk, hmk⟩ := hK
  have hkp : (node "senc" [⟪pub "ho_cmd", σ.eNB_ID, σ.NCC, σ.NAS_COUNT⟫, σ.K_gNB]).Publishable
      (trP.prefix p0.length) := Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
  have hst0 : (trP.erase.at? u0 : Option (StE Fact)) =
      some ⟨LFact.user (Fact.St_1_UE σ.SUPI σ.K_AMF σ.K_gNB σ.AMF_ID σ.gNB_ID σ.eNB_ID)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, hu0]; rfl
  obtain ⟨hak, hkg, -⟩ := (stored_inv hinv hst0 : amfKey σ.K_AMF σ.AMF_ID σ.SUPI _ ∧ _ ∧ _)
  have hsplit : σ.K_gNB.Publishable (trP.prefix p0.length) ∨
      gnbFwd (trP.prefix p0.length).erase σ.K_gNB σ.eNB_ID σ.NCC σ.NAS_COUNT := by
    rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hkgp⟩
    · exact .inr (hpk.1 σ.K_AMF hkg _ _ _ rfl)
    · exact .inl hkgp
  refine hsplit.elim (fun hkgp => ?_) (fun hfw => ?_)
  · rw [hkg] at hkgp
    rcases gnb_key hinv hak hkgp with ⟨k', hk'⟩ | ⟨k', hk'⟩
    · exact .inr ⟨_, _, k', hk', hHA⟩
    · exact .inr ⟨_, _, k', hk', hHS⟩
  -- the gNB step that forwarded it
  have hfw' := gnbFwd_later (prefix_erase_le trP p0.length) hfw
  rw [hes_eq] at hfw'
  obtain ⟨i1, g, A', gid, hi1, i1', cid, hi1'⟩ := hfw'
  have hi1e := es_of_at hi1
  have hi1e' := es_of_at hi1'
  obtain ⟨u0', hu0'⟩ := st2gnb_prod hes hi1e
  obtain ⟨q1, τ1, hs1, hq1, hKg1, hgid1, hg1, hA1, -⟩ := st1gnb_prod hes hu0'
  obtain ⟨q2, τ2, hs2, hq2, hK2, -, hA2, hg2, -, hpos2, hKg2⟩ := st1ue_prod hes hu0
  have hf12 : freshValue (q1.length + 1) 32 = freshValue (q2.length + 1) 32 := by
    rw [← hK2]; exact (kdf_inj (hKg1.symm.trans hKg2)).1
  obtain ⟨-, -, hA12, hg12, -⟩ := init_same hes hq1 hq2 hf12
  have hgg : g = σ.gNB_ID := by rw [hg1, hg12, ← hg2]
  have hAA : A' = σ.AMF_ID := by rw [hA1, hA12, ← hA2]
  subst hgg hAA
  -- the AMF step that sent the `ho_cmd`
  refine (viaRcv hi1e' hHg).elim (fun ⟨i2, hi2⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨u, u3, Ka, K', NH', M, e', S', cid', hu, hu3⟩ := hocmd_prod hes hi2
  obtain ⟨p3, σ3, hs3, hst3, -, -, hnas3, -, hM3, -, -, -, hgid3⟩ := st2amf_prod hes hu
  obtain ⟨hK3, -, -⟩ := amf_of_gid hes hst3 hq1 (hgid3.symm.trans hgid1)
  have hKK : σ3.K_AMF = σ.K_AMF := hK3.trans (hf12.trans hK2.symm)
  obtain ⟨p4, σ4, hs4, hst4, hNH4, -, hM4, -, he4, hS4⟩ := hs_prod hes hu1'
  have hK4 : σ.K_AMF = σ4.K_AMF := (kdf_inj (kdf_inj hNH4).1).1
  have hp34 := amf_step_unique hes hl hst3 hst4 (hKK.trans hK4)
  obtain ⟨-, -, -, hM34, he34, -, hS34⟩ := amf_same hst3 hst4 hp34
  have hMM : M = σ.MME_ID := by rw [hM3, hM34, ← hM4]
  subst hMM
  -- the MME step that sent the `ffr_res`
  refine (viaRcv hu3 hHA).elim (fun ⟨i3, hi3⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨v, v2, v3, Ka'', NH'', e'', mid, cs, eid, hv, hv2, hv3⟩ := ffrres_prod hes hi3
  obtain ⟨p5, σ5, hs5, hst5, -, -, v4, c26, hv4⟩ := st1mme_prod hes hv
  refine (viaRcv hv4 hHM).elim (fun ⟨i4, hi4⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨p6, σ6, hs6, hst6, -, -, hgid6, he6, hNH6⟩ := frreq_full hes hi4
  obtain ⟨hK6, -, -⟩ := amf_of_gid hes hst6 hq1 (hgid6.symm.trans hgid1)
  have hp36 := amf_step_unique hes hl hst3 hst6 (hK3.trans hK6.symm)
  obtain ⟨-, hK36, hnas36, -, he36, -, -⟩ := amf_same hst3 hst6 hp36
  have hee : e'' = σ.eNB_ID := by rw [he6, ← he36, he34, ← he4]
  have hNHeq : NH'' = nh0 (KDF σ.K_AMF σ.NAS_COUNT) := by rw [hNH6, ← hK36, ← hnas36, hKK, ← hnas3]
  subst hee
  -- the eNB step that sent the `s1_ho_req_ack`
  refine (viaRcv hv3 hHM).elim (fun ⟨i5, hi5⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨ev5, w2, w3, NH5, A5, g5, S5, hrun, hw2, hw3⟩ := ack_prod hes hi5
  refine (viaRcv hw3 hHe).elim (fun ⟨i6, hi6⟩ => ?_) (fun hrev => .inr hrev)
  have hNH5 : NH5 = NH'' := mme_nh hes hv hi6
  obtain ⟨p7, σ7, hs7, hst7, hNH7, -, -, -, -, hS7⟩ := hs_prod hes hw2
  have hK7 : σ.K_AMF = σ7.K_AMF := (kdf_inj (kdf_inj ((hNHeq.symm.trans hNH5.symm).trans hNH7)).1).1
  have hp37 := amf_step_unique hes hl hst3 hst7 (hKK.trans hK7)
  obtain ⟨-, -, -, -, -, -, hS37⟩ := amf_same hst3 hst7 hp37
  have hSS : S5 = σ.SUPI := by rw [hS7, ← hS37, hS34, ← hS4]
  rw [hNH5, hNHeq, hSS, ← hes_eq] at hrun
  refine .inl ⟨ev5, hrun, ?_⟩
  -- injectivity: a UE commit consumes the `St_1_UE` of its fresh `K_AMF`
  rintro ⟨a2, b2, i2', hi2', hne⟩
  rw [hes_eq, actionAt_build trace_disjoint] at hi2'
  obtain ⟨ri2, hri2, hmem2⟩ := hi2'
  obtain ⟨p', σ', hs', hst', -, rfl, -, -, hr'⟩ := commit_prod hes hri2 hmem2
  have hK' : σ.K_AMF = σ'.K_AMF := (kdf_inj (kdf_inj (kdf_inj hr').1).1).1
  have hln' : hs'.length = 3 := by have := hst'.checks.1; simpa [ue_rcv_ho_cmd_snd_ho_complete] using this
  obtain ⟨w0, w1, w2', rfl⟩ : ∃ w0 w1 w2', hs' = [w0, w1, w2'] := by
    match hs', hln' with | [w0, w1, w2'], _ => exact ⟨w0, w1, w2', rfl⟩
  obtain ⟨-, hw0⟩ := hst'.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ho_cmd_snd_ho_complete]))
  simp only [ue_rcv_ho_cmd_snd_ho_complete, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
    Prem.fact] at hw0
  obtain ⟨q', τ', hsq', hq', hKq', -, -, -, -, hposq', -⟩ := st1ue_prod hes hw0
  obtain ⟨hqq, -, -⟩ := hq2.fresh_unique rule_names_nodup hq' (by decide) (by decide)
    (hK2.symm.trans (hK'.trans hKq'))
  have huu : u0 = w0 := by rw [hpos2, hposq', hqq]
  subst huu
  have hl1 : (ue_rcv_ho_cmd_snd_ho_complete.instAt σ [u0, u1, u2] p.length).linear[0]? = some u0 := by
    simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_snd_ho_complete, Prem.isLinear]
  have hl2 : (ue_rcv_ho_cmd_snd_ho_complete.instAt σ' [u0, w1, w2'] p'.length).linear[0]? = some u0 := by
    simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_snd_ho_complete, Prem.isLinear]
  obtain ⟨h12, -⟩ := hl _ _ 0 0 _ _ _ hri hri2 hl1 hl2
  exact hne h12.symm


/-! ## `injectiveagreement_enb_ue_k_enb` -/

section Origin3

variable {es : List (Entry Fact Action)}

/-- A stored `RcvS` was stored by `receive_secure`, which consumed a stored `Sec` with the same values. -/
theorem rcvs_sec (hes : ReachableE rules es) {r : Nat} {cid A B m : Bytes}
    (hu : es[r]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    ∃ (ev : Nat) (ri : RuleInstance Action) (s : Nat), es[ev]? = some (.ev ri) ∧ ri.linear[0]? = some s ∧
      es[s]? = some (.st (.user (Fact.Sec cid A B m))) ∧ r = ev + 1 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [receive_secure, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [receive_secure] using this
  match hs, hln with
  | [u0], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.RcvS.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨pre.length + receive_secure.nFresh, _, u0, hstep.event,
        by simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear], hu0, rfl⟩

/-- A stored `St_1_eNB` is the first conclusion of an eNB step `enb_rcv_s1_ho_req_snd_ack`, with its consumed `s1_ho_req`. -/
theorem st1enb_prod (hes : ReachableE rules es) {u : Nat} {e Ks NH M mid eid : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_eNB e Ks NH M mid eid)))) :
    ∃ (p : List (Entry Fact Action)) (σ : enb_rcv_s1_ho_req_snd_ack.Vars) (hs : List Nat),
      StepAt rules es p enb_rcv_s1_ho_req_snd_ack σ hs ∧ Ks = KDF σ.NH σ.eNB_ID ∧ e = σ.eNB_ID ∧ NH = σ.NH ∧
      u = p.length + enb_rcv_s1_ho_req_snd_ack.nFresh + 1 + 0 ∧ ∃ r : Nat,
        es[r]? = some (.st (.user (Fact.RcvS σ.cid_S1 σ.MME_ID σ.eNB_ID
          ⟪pub "s1_ho_req", σ.MME_UE_S1AP_ID, σ.NH, σ.NCC⟫))) ∧
        (enb_rcv_s1_ho_req_snd_ack.instAt σ hs p.length).linear[0]? = some r := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  simp only [enb_rcv_s1_ho_req_snd_ack, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [enb_rcv_s1_ho_req_snd_ack] using this
  match hs, hln with
  | [u0, u1, u2, u3, u4], _ =>
    obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [enb_rcv_s1_ho_req_snd_ack]))
    simp only [enb_rcv_s1_ho_req_snd_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu3
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_eNB.injEq] at hf
      obtain ⟨rfl, h2, rfl, -, -, -⟩ := hf
      exact ⟨pre, σ, _, hstep, by rw [← h2], rfl, rfl, rfl, u3, hu3,
        by simp [Rule.instAt, mkInstance, enb_rcv_s1_ho_req_snd_ack, Prem.isLinear]⟩
    | 1, _ => simp at hf
    | 2, _ => simp at hf

/-- A stored `s1_ho_req` is the second conclusion of an MME step, with its consumed `fr_req`. -/
theorem s1req_full (hes : ReachableE rules es) {i : Nat} {cs M e mid NH n : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cs M e ⟪pub "s1_ho_req", mid, NH, n⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : mme_rcv_fr_req_snd_s1_ho_req.Vars) (hs : List Nat),
      StepAt rules es p mme_rcv_fr_req_snd_s1_ho_req σ hs ∧ σ.NH = NH ∧
      i = p.length + mme_rcv_fr_req_snd_s1_ho_req.nFresh + 1 + 1 ∧ ∃ f : Nat,
        es[f]? = some (.st (.user (Fact.RcvS σ.cid_N26 σ.AMF_ID σ.MME_ID
          ⟪pub "fr_req", σ.K_ASME, σ.gNB_UE_ID, σ.eNB_ID, σ.NH, σ.NCC⟫))) ∧
        (mme_rcv_fr_req_snd_s1_ho_req.instAt σ hs p.length).linear[0]? = some f := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [mme_rcv_fr_req_snd_s1_ho_req, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [mme_rcv_fr_req_snd_s1_ho_req] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [mme_rcv_fr_req_snd_s1_ho_req]))
      simp only [mme_rcv_fr_req_snd_s1_ho_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
        Prem.fact] at hu3
      match c, hc with
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, -, rfl, -⟩ := this
        exact ⟨pre, σ, _, hstep, rfl, rfl, u3, hu3,
          by simp [Rule.instAt, mkInstance, mme_rcv_fr_req_snd_s1_ho_req, Prem.isLinear]⟩
      | 0, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `fr_req` is the fifth conclusion of an AMF step. -/
theorem frreq_full2 (hes : ReachableE rules es) {i : Nat} {cid A B Ka gid e NH ncc : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cid A B ⟪pub "fr_req", Ka, gid, e, NH, ncc⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : amf_rcv_ho_req_snd_fr_req.Vars) (hs : List Nat),
      StepAt rules es p amf_rcv_ho_req_snd_fr_req σ hs ∧ NH = nh0 (KDF σ.K_AMF σ.NAS_COUNT) ∧
      i = p.length + amf_rcv_ho_req_snd_fr_req.nFresh + 1 + 4 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [amf_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [amf_rcv_ho_req_snd_fr_req] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      match c, hc with
      | 4, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, -, -, -, h5, -⟩ := this
        exact ⟨pre, σ, _, hstep, by rw [← h5], rfl⟩
      | 0, _ | 1, _ | 2, _ | 3, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, enb_rcv_ho_complete_snd_ho_notify, gnb_snd_ho_req.msgOut, amf_rcv_ho_req_snd_fr_req.msgOut, mme_rcv_fr_req_snd_s1_ho_req.msgOut, enb_rcv_s1_ho_req_snd_ack.msgOut, mme_rcv_ack_snd_fr_res.msgOut, amf_rcv_fr_res_snd_ho_cmd.msgOut, enb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `Sec` was stored by `send_secure`, which consumed a stored `SndS`; or injected: then the
    compromise logged `Rev(B, 'secureChannel')`, and the attacker knew `<cid, A, B, m>`. -/
theorem sec_src (hes : ReachableE rules es) {s : Nat} {cid A B m : Bytes}
    (hs0 : es[s]? = some (.st (.user (Fact.Sec cid A B m)))) :
    (∃ (ev : Nat) (ri : RuleInstance Action) (x : Nat), es[ev]? = some (.ev ri) ∧ ri.linear[0]? = some x ∧
      es[x]? = some (.st (.user (Fact.SndS cid A B m))) ∧ s = ev + 1) ∨
    ((∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev B (pub "secureChannel")))) ∧
      ∃ k1, ActionAt (build es) k1 (LAction.K ⟪cid, A, B, m⟫ : LAction Action)) := by
  obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, rfl⟩ := fact_origin hes hs0
  have hm2 : _ ∈ _ := List.getElem_mem hc2
  rw [hf2] at hm2
  rcases mem_rules hstep2.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at hm2; done)
  · have hln2 : hs2.length = 1 := by have := hstep2.checks.1; simpa [send_secure] using this
    match hs2, hln2 with
    | [u2], _ =>
      obtain ⟨-, hu2⟩ := hstep2.prem _ (List.getElem_mem (n := 0) (by simp [send_secure]))
      simp only [send_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu2
      simp only [send_secure, List.length_cons, List.length_nil] at hc2 hf2
      match c2, hc2 with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Fact.Sec.injEq] at hf2
        obtain ⟨h1, h2, h3, h4⟩ := hf2
        exact .inl ⟨pre2.length + send_secure.nFresh, _, u2, hstep2.event,
          by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear], by rw [hu2, h1, h2, h3, h4], rfl⟩
  · have hln2 : hs2.length = 1 := by have := hstep2.checks.1; simpa [secureChannel_compromised_in] using this
    match hs2, hln2 with
    | [u2], _ =>
      obtain ⟨-, hu2⟩ := hstep2.prem _ (List.getElem_mem (n := 0) (by simp [secureChannel_compromised_in]))
      simp only [secureChannel_compromised_in, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hu2
      simp only [secureChannel_compromised_in, List.length_cons, List.length_nil] at hc2 hf2
      match c2, hc2 with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Fact.Sec.injEq] at hf2
        obtain ⟨h1, h2, h3, h4⟩ := hf2
        obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu2
        refine .inr ⟨⟨pre2.length + secureChannel_compromised_in.nFresh, ?_⟩, ⟨p0.length, ?_⟩⟩
        · rw [actionAt_build trace_disjoint]
          exact ⟨_, hstep2.event, by simp [Rule.instAt, mkInstance, secureChannel_compromised_in, h3]⟩
        · rw [actionAt_build trace_disjoint]
          refine ⟨isendInst ⟪σ2.cid, σ2.A, σ2.B, σ2.x⟫, ?_, ?_⟩
          · rw [getElem?_of_prefix hp0 (by simp)]
            simp
          · simp [isendInst, h1, h2, h3, h4]

/-- **Two `RcvS` of one `SndS` are one**: a linear trace consumes the `SndS` once, and its `Sec` once. -/
theorem rcvs_same (hl : LinearE es) {r r' s s' x ev ev' sev sev' : Nat} {ri ri' sri sri' : RuleInstance Action}
    (he : es[ev]? = some (.ev ri)) (hls : ri.linear[0]? = some s) (hr : r = ev + 1)
    (he' : es[ev']? = some (.ev ri')) (hls' : ri'.linear[0]? = some s') (hr' : r' = ev' + 1)
    (hse : es[sev]? = some (.ev sri)) (hlx : sri.linear[0]? = some x) (hs : s = sev + 1)
    (hse' : es[sev']? = some (.ev sri')) (hlx' : sri'.linear[0]? = some x) (hs' : s' = sev' + 1) : r = r' := by
  obtain ⟨rfl, -⟩ := hl _ _ 0 0 _ _ _ hse hse' hlx hlx'
  have hss : s = s' := by rw [hs, hs']
  subst hss
  obtain ⟨rfl, -⟩ := hl _ _ 0 0 _ _ _ he he' hls hls'
  rw [hr, hr']

/-- An eNB's `Commit` of a `K_eNB*` was logged by `enb_rcv_ho_complete_snd_ho_notify`. -/
theorem commit_enb (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action} {a b r : Bytes}
    (hi : es[i]? = some (.ev ri))
    (hm : LAction.user (Action.Commit a b ⟪pub "eNB", pub "UE", ⟪pub "K_eNB_star", r⟫⟫) ∈ ri.actions) :
    ∃ (p : List (Entry Fact Action)) (σ : enb_rcv_ho_complete_snd_ho_notify.Vars) (hs : List Nat),
      StepAt rules es p enb_rcv_ho_complete_snd_ho_notify σ hs ∧ i = p.length + 0 ∧
      ri = enb_rcv_ho_complete_snd_ho_notify.instAt σ hs p.length ∧ a = σ.eNB_ID ∧ b = σ.SUPI ∧ r = σ.K_eNB_star := by
  obtain ⟨pre, rl, σ, hs, hstep, hpos, rfl, ha⟩ := user_action_origin hes hi hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at ha; done)
  · simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_cons, Action.Commit.injEq, reduceCtorEq, List.not_mem_nil,
      or_false, false_or] at ha
    exact (tag_ne (by decide) ha.2.2).elim
  · simp only [enb_rcv_ho_complete_snd_ho_notify, List.mem_cons, Action.Commit.injEq, reduceCtorEq,
      List.not_mem_nil, or_false, false_or] at ha
    obtain ⟨rfl, rfl, h3⟩ := ha
    have := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, h4⟩ := this
    obtain ⟨-, rfl⟩ := pair_inj' h4
    exact ⟨pre, σ, hs, hstep, hpos, rfl, rfl, rfl, rfl⟩

/-- A UE's `Running` towards an eNB was logged by `ue_rcv_ho_cmd_snd_ho_complete`, which read the stored
    handover session of its `NH`. -/
theorem running_ue (hes : ReachableE rules es) {j : Nat} {S e r : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Running S e ⟪pub "eNB", pub "UE", ⟪pub "K_eNB_star", r⟫⟫))) :
    ∃ (p : List (Entry Fact Action)) (σ : ue_rcv_ho_cmd_snd_ho_complete.Vars) (hs : List Nat),
      StepAt rules es p ue_rcv_ho_cmd_snd_ho_complete σ hs ∧ S = σ.SUPI ∧ e = σ.eNB_ID ∧
      r = KDF (nh0 (KDF σ.K_AMF σ.NAS_COUNT)) σ.eNB_ID ∧ ∃ u1 : Nat,
        es[u1]? = some (.st (.user (Fact.Handover_Session (nh0 (KDF σ.K_AMF σ.NAS_COUNT))
          ⟪σ.AMF_ID, σ.MME_ID, σ.gNB_ID, σ.eNB_ID, σ.SUPI⟫))) := by
  rw [actionAt_build trace_disjoint] at hj
  obtain ⟨ri, hri, hm⟩ := hj
  obtain ⟨pre, rl, σ, hs, hstep, -, -, ha⟩ := user_action_origin hes hri hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_amf, reveal_k_asme, reveal_k_gnb, reveal_k_enb_star, reveal_nh, gnb_snd_ho_req, amf_rcv_ho_req_snd_fr_req, mme_rcv_fr_req_snd_s1_ho_req, enb_rcv_s1_ho_req_snd_ack, mme_rcv_ack_snd_fr_res, amf_rcv_fr_res_snd_ho_cmd, gnb_fwd_ho_cm, ue_rcv_ho_cmd_snd_ho_complete, enb_rcv_ho_complete_snd_ho_notify, mme_rcv_ho_notify, handover_done] at ha; done)
  · simp only [enb_rcv_s1_ho_req_snd_ack, List.mem_cons, Action.Running.injEq, reduceCtorEq, List.not_mem_nil,
      or_false, false_or] at ha
    exact (tag_ne (by decide) ha.2.2).elim
  · simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_cons, Action.Running.injEq, reduceCtorEq,
      List.not_mem_nil, or_false, false_or] at ha
    obtain ⟨rfl, rfl, h3⟩ := ha
    have := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, h4⟩ := this
    obtain ⟨-, rfl⟩ := pair_inj' h4
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [ue_rcv_ho_cmd_snd_ho_complete] using this
    match hs, hln, hstep with
    | [u0, u1, u2], _, hstep =>
      obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [ue_rcv_ho_cmd_snd_ho_complete]))
      simp only [ue_rcv_ho_cmd_snd_ho_complete, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hu1
      exact ⟨pre, σ, _, hstep, rfl, rfl, rfl, u1, hu1⟩

/-- **The stored handover sessions of one `NH` are one session.** -/
theorem hs_same (hes : ReachableE rules es) (hl : LinearE es) {u u' : Nat} {NH A M g e S A' M' g' e' S' : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Handover_Session NH ⟪A, M, g, e, S⟫))))
    (hu' : es[u']? = some (.st (.user (Fact.Handover_Session NH ⟪A', M', g', e', S'⟫)))) :
    A = A' ∧ M = M' ∧ g = g' ∧ e = e' ∧ S = S' := by
  obtain ⟨p, σ, hs, hst, hNH, hA, hM, hg, he, hS⟩ := hs_prod hes hu
  obtain ⟨p', σ', hs', hst', hNH', hA', hM', hg', he', hS'⟩ := hs_prod hes hu'
  have hK : σ.K_AMF = σ'.K_AMF := (kdf_inj (kdf_inj (hNH.symm.trans hNH')).1).1
  have hp := amf_step_unique hes hl hst hst' hK
  obtain ⟨h1, -, -, h4, h5, h6, h7⟩ := amf_same hst hst' hp
  exact ⟨by rw [hA, hA', h1], by rw [hM, hM', h4], by rw [hg, hg', h6], by rw [he, he', h5], by rw [hS, hS', h7]⟩

/-- An AMF step's first premise and fifth conclusion: the consumed `St_1_AMF` and the sent `fr_req`. -/
theorem amf_ctx (hes : ReachableE rules es) {p : List (Entry Fact Action)} {σ : amf_rcv_ho_req_snd_fr_req.Vars}
    {hs : List Nat} (h : StepAt rules es p amf_rcv_ho_req_snd_fr_req σ hs) :
    (∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.St_1_AMF σ.AMF_ID σ.K_AMF σ.NAS_COUNT σ.SUPI σ.gNB_UE_ID)))) ∧
    ∃ cid ncc : Bytes, es[p.length + amf_rcv_ho_req_snd_fr_req.nFresh + 1 + 4]? = some (.st (.user (Fact.SndS cid
      σ.AMF_ID σ.MME_ID ⟪pub "fr_req", KDF σ.K_AMF σ.NAS_COUNT, σ.gNB_UE_ID, σ.eNB_ID,
        nh0 (KDF σ.K_AMF σ.NAS_COUNT), ncc⟫))) := by
  have hln : hs.length = 4 := by have := h.checks.1; simpa [amf_rcv_ho_req_snd_fr_req] using this
  match hs, hln, h with
  | [u0, u1, u2, u3], _, h =>
    obtain ⟨-, hu0⟩ := h.prem _ (List.getElem_mem (n := 0) (by simp [amf_rcv_ho_req_snd_fr_req]))
    simp only [amf_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu0
    have := h.conc 4 (by simp [amf_rcv_ho_req_snd_fr_req])
    simp only [amf_rcv_ho_req_snd_fr_req, List.getElem_cons_succ, List.getElem_cons_zero] at this
    exact ⟨⟨u0, hu0⟩, _, _, this⟩

end Origin3

/-- **A corrupt `NH` of a UE's session** (as in `secret_k_enb_star`): revealed to the session's AMF, or
    the receiver of the AMF step's `fr_req` forwarded it over compromised channels, or `K_ASME` is
    corrupt (both name the AMF). -/
theorem nh_core {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : ReachableE rules es) (hl : LinearE es) (hes_eq : trP.erase = build es)
    {K A S g M cid id e ncc : Bytes} {j iM : Nat}
    (hk : amfOk K A (trP.prefix j)) (hku : K.HasUsage (amfUsage A S g) (trP.prefix j))
    (hiM : es[iM]? = some (.st (.user (Fact.SndS cid A M
      ⟪pub "fr_req", KDF K (pub "0"), id, e, nh0 (KDF K (pub "0")), ncc⟫))))
    (hc : ((nh0 (KDF K (pub "0"))).label trP).IsCorrupt trP.erase) :
    (∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev A d))) ∨
      ∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev M d)) := by
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := amf_trP hk
  have fromAsme : (amfLabel A K).IsCorrupt trP.erase ∨
      (∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev A ⟪pub "K_ASME", KDF K (pub "0")⟫))) ∨
      scRev trP.erase A → (∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev A d))) := by
    rintro (⟨k', hk'⟩ | ⟨k', hk'⟩ | ⟨k', hk'⟩) <;> exact ⟨_, k', hk'⟩
  have side : ∀ {A' S' g' : Bytes} {j' : Nat}, K.Invariant (trP.prefix j') →
      K.HasUsage (amfUsage A' S' g') (trP.prefix j') → A' = A ∨ (amfLabel A K).IsCorrupt trP.erase := by
    intro A' S' g' j' hki' hku'
    rcases usage_or_corrupt hkw hku with hu | hc
    · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
      · exact .inl (amfUsage_inj (hu'.symm.trans hu)).1
      · rw [hlab] at hc; exact .inr hc
    · rw [hlab] at hc; exact .inr hc
  rcases corrupt_kdf hc with hkdf | hall2
  · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨Ka', hcd, hfw⟩ | ⟨j', X, Y, hn, hkd', -⟩
    · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
      rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) not_fresh_kdf
      · obtain ⟨A', K', S', g', -, hx, -⟩ := hrev.2.1 _ rfl
        first | exact absurd (kdf_inj hx).2 kdf_ne_pub | exact absurd (kdf_inj hx).2.symm kdf_ne_pub
      · obtain ⟨S', g', K', A', -, hx, -⟩ := hrev.2.2.1 _ rfl
        first | exact absurd (kdf_inj hx).2 kdf_ne_pub | exact absurd (kdf_inj hx).2.symm kdf_ne_pub
      · obtain ⟨NH', e', hx, he', -⟩ := hrev.2.2.2.1 _ rfl
        rw [← (kdf_inj hx).2] at he'; exact absurd he' not_fresh_kdf
      · obtain ⟨K', hf', hx, A', S', g', hmem, hki', hku'⟩ := hrev.2.2.2.2.1 _ rfl
        obtain ⟨h1, -⟩ := kdf_inj hx
        obtain ⟨rfl, -⟩ := kdf_inj h1
        rcases side hki' hku' with hAA | hc
        · rw [hAA] at hmem
          exact .inl ⟨_, k', rk, hrk, hmem⟩
        · exact .inl (fromAsme (.inl hc))
    · simp only [List.cons.injEq] at hcd
      obtain ⟨rfl, -⟩ := hcd
      rw [hes_eq] at hfw
      obtain ⟨iB, cid', A', B, id', e', ncc', hiB, hB⟩ := es_of_fwdRcv hfw
      rw [← hes_eq] at hB
      rcases rcvs_origin hes hiB with ⟨iB', hiB'⟩ | ⟨-, k1, hk1⟩
      · obtain rfl := frreq_unique hes hl hiB' hiM
        obtain ⟨k0, hk0⟩ := hB
        exact .inr ⟨_, k0, hk0⟩
      · rw [← hes_eq] at hk1
        obtain ⟨hki, hkc⟩ := known_corrupt hinv hk1
        have hm := tuple_corrupt sig_known rfl hkc
          ⟪pub "fr_req", KDF K (pub "0"), id', e', nh0 (KDF K (pub "0")), ncc'⟫ (by simp)
        have hmi := tuple_args_Invariant sig_known rfl hki
          ⟪pub "fr_req", KDF K (pub "0"), id', e', nh0 (KDF K (pub "0")), ncc'⟫ (by simp)
        have hka := tuple_corrupt sig_known rfl hm (KDF K (pub "0")) (by simp)
        have hkai := tuple_args_Invariant sig_known rfl hmi (KDF K (pub "0")) (by simp)
        rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkai)] at hka
        exact .inl (fromAsme (kasme_corrupt hinv hk hku hka))
    · obtain ⟨r2, hr2, hm2, hkdi⟩ := act_inv hinv hkd'
      obtain ⟨K', A', S', g', hx, -⟩ := hkdi.2.2.1 _ rfl
      first | exact absurd (kdf_inj hx).2 kdf_ne_pub | exact absurd (kdf_inj hx).2.symm kdf_ne_pub
  · exact .inl (fromAsme (kasme_corrupt hinv hk hku hall2.1))

/-- A corrupt `K_eNB* = KDF(NH, eNB)`: revealed to its eNB, or `NH` is corrupt. -/
theorem kenb_core {trP : ProofTrace} (hinv : trP.Invariant) {NH e : Bytes} (hef : isFresh e = true)
    (hc : ((KDF NH e).label trP).IsCorrupt trP.erase) :
    (∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev e d))) ∨ (NH.label trP).IsCorrupt trP.erase := by
  rcases corrupt_kdf hc with hkdf | hall
  · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨Ka', hcd, -⟩ | ⟨j', X, Y, hn, hkd', -⟩
    · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
      rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) not_fresh_kdf
      · obtain ⟨A', K', S', g', -, hx, -⟩ := hrev.2.1 _ rfl
        rw [(kdf_inj hx).2] at hef; exact absurd hef (by rw [pub_not_fresh]; decide)
      · obtain ⟨S', g', K', A', -, hx, -⟩ := hrev.2.2.1 _ rfl
        rw [(kdf_inj hx).2] at hef; exact absurd hef max_not_fresh
      · obtain ⟨NH', e', hx, -, hmem⟩ := hrev.2.2.2.1 _ rfl
        obtain ⟨-, rfl⟩ := kdf_inj hx
        exact .inl ⟨_, k', rk, hrk, hmem⟩
      · obtain ⟨K', -, hx, -⟩ := hrev.2.2.2.2.1 _ rfl
        rw [(kdf_inj hx).2] at hef; exact absurd hef not_fresh_kdf
    · simp only [List.cons.injEq] at hcd
      rw [hcd.2.1] at hef; exact absurd hef not_fresh_kdf
    · obtain ⟨r2, hr2, hm2, hkdi⟩ := act_inv hinv hkd'
      obtain ⟨K', A', S', g', hx, -⟩ := hkdi.2.2.1 _ rfl
      rw [(kdf_inj hx).2] at hef; exact absurd hef (by rw [pub_not_fresh]; decide)
  · exact .inr hall.1

/-- **`injectiveagreement_enb_ue_k_enb`**, with the stored premises (D81) and the key-aware encryption
    predicate (§17 item 8): the UE's `handover_complete` under `K_eNB*` was sent by the UE step that
    logged `Running` (its session is the eNB's, `hs_same`), or `K_eNB*` is known: revealed to the eNB, or
    `NH` is corrupt (`nh_core`). Injectivity: two eNB commits of one `K_eNB*` consume two `St_1_eNB`
    stored by two eNB steps; their `s1_ho_req`s came from two MME steps (one `SndS` is received once,
    `rcvs_same`), whose `fr_req`s came from the one AMF step of the session; so one of them was injected,
    which logs `Rev` of the eNB, or reveals `NH`. -/
theorem injectiveagreement_enb_ue_k_enb_proof : injectiveagreement_enb_ue_k_enb := by
  rintro tr h hlin - a b r i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨p, σ, hs, hst, hpos, rfl, rfl, rfl, rfl⟩ := commit_enb hes hri hmem
  have Hon : ∀ X, LAction.user (Action.Honest X) ∈
      (enb_rcv_ho_complete_snd_ho_notify.instAt σ hs p.length).actions →
      ActionAt trP.erase i (LAction.user (Action.Honest X)) := fun X hX => by
    rw [hes_eq, actionAt_build trace_disjoint]; exact ⟨_, hri, hX⟩
  have hHA := Hon σ.AMF_ID (by simp [Rule.instAt, mkInstance, enb_rcv_ho_complete_snd_ho_notify])
  have hHM := Hon σ.MME_ID (by simp [Rule.instAt, mkInstance, enb_rcv_ho_complete_snd_ho_notify])
  have hHe := Hon σ.eNB_ID (by simp [Rule.instAt, mkInstance, enb_rcv_ho_complete_snd_ho_notify])
  -- the eNB step's premises
  have hln : hs.length = 4 := by have := hst.checks.1; simpa [enb_rcv_ho_complete_snd_ho_notify] using this
  obtain ⟨u0, u1, u2, u3, rfl⟩ : ∃ u0 u1 u2 u3, hs = [u0, u1, u2, u3] := by
    match hs, hln with | [u0, u1, u2, u3], _ => exact ⟨u0, u1, u2, u3, rfl⟩
  obtain ⟨-, hu0⟩ := hst.prem _ (List.getElem_mem (n := 0) (by simp [enb_rcv_ho_complete_snd_ho_notify]))
  obtain ⟨-, hu1⟩ := hst.prem _ (List.getElem_mem (n := 1) (by simp [enb_rcv_ho_complete_snd_ho_notify]))
  obtain ⟨-, hu3⟩ := hst.prem _ (List.getElem_mem (n := 3) (by simp [enb_rcv_ho_complete_snd_ho_notify]))
  simp only [enb_rcv_ho_complete_snd_ho_notify, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
    List.getElem_cons_succ, Prem.fact] at hu0 hu1 hu3
  have hu3' : es[u3]? = some (.st (.In (node "senc" [⟪pub "handover_complete"⟫, σ.K_eNB_star]))) := by
    rw [← esenc]; exact hu3
  -- the eNB's key and the AMF step of its session
  obtain ⟨pE, σE, hsE, hstE, hKE, heE, hNHE, hposE, rE, hrE, hlrE⟩ := st1enb_prod hes hu0
  have hK : σ.K_eNB_star = KDF σ.NH σ.eNB_ID := by rw [hKE, heE, hNHE]
  have hst0e : (trP.erase.at? u0 : Option (StE Fact)) = some ⟨LFact.user (Fact.St_1_eNB σ.eNB_ID σ.K_eNB_star
      σ.NH σ.MME_ID σ.MME_UE_S1AP_ID σ.eNB_UE_S1AP_ID)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, hu0]; rfl
  obtain ⟨-, hef⟩ := (stored_inv hinv hst0e : (∃ NH, _) ∧ _)
  obtain ⟨pA, σA, hsA, hstA, hNHA, hAA, hMA, -, -, -⟩ := hs_prod hes hu1
  obtain ⟨⟨uA0, huA0⟩, cidA, nccA, hfrA⟩ := amf_ctx hes hstA
  have hstA0 : (trP.erase.at? uA0 : Option (StE Fact)) = some ⟨LFact.user (Fact.St_1_AMF σA.AMF_ID σA.K_AMF
      σA.NAS_COUNT σA.SUPI σA.gNB_UE_ID)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, huA0]; rfl
  obtain ⟨⟨hokA, gA, hkuA⟩, hnasA, -⟩ := (stored_inv hinv hstA0 : amfKey σA.K_AMF σA.AMF_ID σA.SUPI _ ∧ _ ∧ _)
  rw [hnasA] at hfrA hNHA
  have nhRev : ((nh0 (KDF σA.K_AMF (pub "0"))).label trP).IsCorrupt trP.erase →
      ∃ (X data : Bytes) (k : Nat), ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
    intro hc
    rcases nh_core hinv hes hl hes_eq hokA hkuA hfrA hc with ⟨d, k, hk⟩ | ⟨d, k, hk⟩
    · exact ⟨_, d, k, hk, by rw [← hAA]; exact hHA⟩
    · exact ⟨_, d, k, hk, by rw [← hMA]; exact hHM⟩
  by_cases hinj : ∃ (a2 b2 : Bytes) (i2 : Nat), ActionAt trP.erase i2 (LAction.user (Action.Commit a2 b2
      ⟪pub "eNB", pub "UE", ⟪pub "K_eNB_star", σ.K_eNB_star⟫⟫)) ∧ ¬i2 = i
  · -- a second commit of the same key: some message of its chain was injected
    refine .inr ?_
    obtain ⟨a2, b2, i2, hi2, hne⟩ := hinj
    rw [hes_eq, actionAt_build trace_disjoint] at hi2
    obtain ⟨ri2, hri2, hmem2⟩ := hi2
    obtain ⟨p', σ', hs', hst', -, rfl, -, -, hK'⟩ := commit_enb hes hri2 hmem2
    have hln' : hs'.length = 4 := by
      have := hst'.checks.1; simpa [enb_rcv_ho_complete_snd_ho_notify] using this
    obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, hs' = [w0, w1, w2, w3] := by
      match hs', hln' with | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
    obtain ⟨-, hw0⟩ := hst'.prem _ (List.getElem_mem (n := 0) (by simp [enb_rcv_ho_complete_snd_ho_notify]))
    simp only [enb_rcv_ho_complete_snd_ho_notify, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hw0
    by_cases hh : u0 = w0
    · subst hh
      have hl1 : (enb_rcv_ho_complete_snd_ho_notify.instAt σ [u0, u1, u2, u3] p.length).linear[0]? = some u0 := by
        simp [Rule.instAt, mkInstance, enb_rcv_ho_complete_snd_ho_notify, Prem.isLinear]
      have hl2 : (enb_rcv_ho_complete_snd_ho_notify.instAt σ' [u0, w1, w2, w3] p'.length).linear[0]? = some u0 := by
        simp [Rule.instAt, mkInstance, enb_rcv_ho_complete_snd_ho_notify, Prem.isLinear]
      obtain ⟨h12, -⟩ := hl _ _ 0 0 _ _ _ hri hri2 hl1 hl2
      exact absurd h12.symm hne
    obtain ⟨pE', σE', hsE', hstE', hKE', heE', hNHE', hposE', rE', hrE', hlrE'⟩ := st1enb_prod hes hw0
    have hKK : KDF σE.NH σE.eNB_ID = KDF σE'.NH σE'.eNB_ID := by rw [← hKE, ← hKE', hK']
    obtain ⟨hNHEE, heEE⟩ := kdf_inj hKK
    have hpE : pE.length ≠ pE'.length := fun h => hh (by rw [hposE, hposE', h])
    have hrr : rE ≠ rE' := by
      intro hr; subst hr
      obtain ⟨h, -⟩ := hl _ _ 0 0 _ _ _ hstE.event hstE'.event hlrE hlrE'
      simp only [enb_rcv_ho_complete_snd_ho_notify, enb_rcv_s1_ho_req_snd_ack] at h
      exact hpE (by omega)
    -- the two `s1_ho_req`s: from two MME steps, or one was injected (`Rev(eNB, …)`)
    obtain ⟨ev1, ri1, s1, he1, hls1, hs1, hr1⟩ := rcvs_sec hes hrE
    obtain ⟨ev2, ri2', s2, he2, hls2, hs2, hr2⟩ := rcvs_sec hes hrE'
    refine (sec_src hes hs1).elim (fun ⟨sev1, sri1, x1, hse1, hlx1, hx1, hs1e⟩ => ?_)
      (fun ⟨⟨k0, hk0⟩, _⟩ => ⟨_, _, k0, by rw [hes_eq]; exact hk0, by rw [← heE]; exact hHe⟩)
    refine (sec_src hes hs2).elim (fun ⟨sev2, sri2, x2, hse2, hlx2, hx2, hs2e⟩ => ?_)
      (fun ⟨⟨k0, hk0⟩, _⟩ => ⟨_, _, k0, by rw [hes_eq]; exact hk0, by rw [← heEE, ← heE]; exact hHe⟩)
    have hxx : x1 ≠ x2 := by
      intro hx; subst hx
      exact hrr (rcvs_same hl he1 hls1 hr1 he2 hls2 hr2 hse1 hlx1 hs1e hse2 hlx2 hs2e)
    obtain ⟨pM, σM, hsM, hstM, hNHM, hxM, f1, hf1, hlf1⟩ := s1req_full hes hx1
    obtain ⟨pM', σM', hsM', hstM', hNHM', hxM', f2, hf2, hlf2⟩ := s1req_full hes hx2
    have hpM : pM.length ≠ pM'.length := fun h => hxx (by rw [hxM, hxM', h])
    have hff : f1 ≠ f2 := by
      intro hf; subst hf
      obtain ⟨h, -⟩ := hl _ _ 0 0 _ _ _ hstM.event hstM'.event hlf1 hlf2
      simp only [mme_rcv_fr_req_snd_s1_ho_req] at h
      exact hpM (by omega)
    -- the two `fr_req`s: from the one AMF step of the session, or one was injected (knowing `NH`)
    have nhOf : ∀ {cid A' B' Ka gid e' ncc : Bytes}, (∃ k1, ActionAt (build es) k1
        (LAction.K ⟪cid, A', B', ⟪pub "fr_req", Ka, gid, e', σ.NH, ncc⟫⟫ : LAction Action)) →
        ∃ (X data : Bytes) (k : Nat), ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
      rintro cid A' B' Ka gid e' ncc ⟨k1, hk1⟩
      rw [← hes_eq] at hk1
      obtain ⟨hki, hkc⟩ := known_corrupt hinv hk1
      have hm := tuple_corrupt sig_known rfl hkc ⟪pub "fr_req", Ka, gid, e', σ.NH, ncc⟫ (by simp)
      have hmi := tuple_args_Invariant sig_known rfl hki ⟪pub "fr_req", Ka, gid, e', σ.NH, ncc⟫ (by simp)
      have hn := tuple_corrupt sig_known rfl hm σ.NH (by simp)
      have hni := tuple_args_Invariant sig_known rfl hmi σ.NH (by simp)
      rw [label_trP (Bytes.wellFormed_of_invariant _ _ hni), hNHA] at hn
      exact nhRev hn
    have hNM1 : σM.NH = σ.NH := by rw [hNHM, ← hNHE]
    have hNM2 : σM'.NH = σ.NH := by rw [hNHM', ← hNHEE, ← hNHE]
    obtain ⟨evf1, rif1, t1, hef1, hlt1, ht1, hrf1⟩ := rcvs_sec hes hf1
    obtain ⟨evf2, rif2, t2, hef2, hlt2, ht2, hrf2⟩ := rcvs_sec hes hf2
    rw [hNM1] at ht1
    rw [hNM2] at ht2
    refine (sec_src hes ht1).elim (fun ⟨sevf1, srif1, y1, hsef1, hly1, hy1, ht1e⟩ => ?_)
      (fun ⟨_, hk1⟩ => nhOf hk1)
    refine (sec_src hes ht2).elim (fun ⟨sevf2, srif2, y2, hsef2, hly2, hy2, ht2e⟩ => ?_)
      (fun ⟨_, hk1⟩ => nhOf hk1)
    obtain ⟨pA1, σA1, hsA1, hstA1, hNHA1, hyA1⟩ := frreq_full2 hes hy1
    obtain ⟨pA2, σA2, hsA2, hstA2, hNHA2, hyA2⟩ := frreq_full2 hes hy2
    have hKA : σA1.K_AMF = σA2.K_AMF := (kdf_inj (kdf_inj (hNHA1.symm.trans hNHA2)).1).1
    have hpA := amf_step_unique hes hl hstA1 hstA2 hKA
    have hyy : y1 = y2 := by rw [hyA1, hyA2, hpA]
    subst hyy
    exact absurd (rcvs_same hl hef1 hlt1 hrf1 hef2 hlt2 hrf2 hsef1 hly1 ht1e hsef2 hly2 ht2e) hff
  · -- agreement: the `handover_complete` under `K_eNB*`
    obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu3'
    have hK0 : ActionAt trP.erase p0.length
        (LAction.K (node "senc" [⟪pub "handover_complete"⟫, σ.K_eNB_star]) : LAction Action) := by
      rw [hes_eq, actionAt_build trace_disjoint]
      refine ⟨isendInst (node "senc" [⟪pub "handover_complete"⟫, σ.K_eNB_star]), ?_, by simp [isendInst]⟩
      rw [getElem?_of_prefix hp0 (by simp)]
      simp
    obtain ⟨rk, hrk, hmk⟩ := hK0
    have hkp : (node "senc" [⟪pub "handover_complete"⟫, σ.K_eNB_star]).Publishable (trP.prefix p0.length) :=
      Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
    rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hkpub⟩
    · obtain ⟨S', e', j, hj⟩ := hpk.2 rfl
      have hj' := actionAt_later (prefix_erase_le trP p0.length) hj
      rw [hes_eq] at hj'
      obtain ⟨pU, σU, hsU, hstU, hSU, heU, hrU, u1U, hu1U⟩ := running_ue hes hj'
      rw [hK] at hrU
      obtain ⟨hNHU, heU'⟩ := kdf_inj hrU
      rw [← hNHU] at hu1U
      obtain ⟨-, -, -, -, hSS⟩ := hs_same hes hl hu1 hu1U
      rw [← hes_eq, hSU, heU, ← hSS, ← heU'] at hj'
      exact .inl ⟨j, hj', hinj⟩
    · have hc : ((KDF σ.NH σ.eNB_ID).label trP).IsCorrupt trP.erase := by
        rw [← hK]
        have := corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (prefix_erase_le trP p0.length) hkpub.2)
        rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hkpub.1)] at this
      rcases kenb_core hinv hef hc with ⟨d, k, hk⟩ | hnh
      · exact .inr ⟨_, d, k, hk, hHe⟩
      · rw [hNHA] at hnh; exact .inr (nhRev hnh)

end «5gs_to_eps_over_n26_handover»
