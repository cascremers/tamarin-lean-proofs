/-
  Design document §16 (D70, D81): the lemmas `injectiveagreement_ue_gnb_k_gnb` and
  `injectiveagreement_gnb_ue_k_gnb` of
  `examples/wisec21-5G-handover/inter-5G/EPS_to_5GS_over_N26/5G_handover.spthy`, proven with Bob
  DyLean's methodology, without hypotheses (the labels and invariants are those of
  `HandoverEpsTo5gsProofs`, whose encryption predicate of `K_eNB` names the eNB step that forwarded a
  `ho_cmd`: `enbFwd`, D81 and §17 item 8). The mirror of `Handover5gsToEpsAgreeProofs`.

  The origin lemmas say which step stored each fact of the chain from the UE's `ho_cmd` back to the
  gNB step that logs `Running`: the eNB's `St_2_eNB` (`st2enb_prod`, `st1enb_prod`: the UE's session,
  by its fresh `K_ASME`), the `ho_cmd` (`hocmd_prod`, `st2mme_prod`: the MME step of the session's
  `St_1_MME`, by its fresh `eNB_UE_S1AP_ID`), the `fr_res` (`frres_prod`, `st1amf_prod`), the MME's
  `fr_req` (`frreq_full`), the `ho_req_ack` (`ack_prod`) and the `ho_req` (`hoReq_prod`: the AMF's fresh
  `AMF_UE_NGAP_ID`). The MME step of a session is unique (`mme_step_unique`, linearity), and a stored
  `!Handover_Session` of a `K_gNB` is unique (`hs_unique`). An injected channel message names an honest
  party of the commit, and a known `K_eNB` was revealed (`enb_key`).

  The gNB's direction (the mirror of `Handover5gsToEpsAgreeProofs`' eNB direction): the UE's
  `handover_complete` under `K_gNB*` names the UE step that logged `Running`, a known `K_gNB*` names an
  honest party (`gstar_core`, as in `secret_k_gnb_star`), and a second commit needs a duplicated
  `ho_req`, which a linear trace allows only by injection (`rcvs_same`): into the gNB's channel, or as an
  `fr_req`, which reveals the session's `K_ASME` (the AMF derives `K_gNB` from it).
-/
import Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.Theory
import Distribution.examples.wisec21_5G_handover.inter_5G.EPS_to_5GS_over_N26._5G_handover.HandoverEpsTo5gsProofs

open DY Tamarin
open Tamarin.Notation

namespace eps_to_5gs_over_n26_handover

section Origin2

variable {es : List (Entry Fact Action)}

/-- A stored `ho_cmd` was sent by the MME step `mme_rcv_fr_res_snd_ho_cmd`, with its stored `St_2_MME` and its received `fr_res`. -/
theorem hocmd_prod (hes : ReachableE rules es) {i : Nat} {c M e s : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS c M e ⟪pub "ho_cmd", s⟫)))) :
    ∃ (u u3 : Nat) (K nas NH ncc A g S c26 : Bytes),
      es[u]? = some (.st (.user (Fact.St_2_MME M K nas NH ncc A g e S s))) ∧
      es[u3]? = some (.st (.user (Fact.RcvS c26 A M ⟪pub "fr_res", s⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [mme_rcv_fr_res_snd_ho_cmd, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [mme_rcv_fr_res_snd_ho_cmd] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_fr_res_snd_ho_cmd]))
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [mme_rcv_fr_res_snd_ho_cmd]))
      simp only [mme_rcv_fr_res_snd_ho_cmd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
        Prem.fact] at hu0 hu3
      match c, hc with
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, rfl⟩ := this
        exact ⟨u0, u3, _, _, _, _, _, _, _, _, hu0, hu3⟩
      | 0, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `fr_res` was sent by the AMF step `amf_rcv_ack_snd_fr_res`, with its stored `St_1_AMF` and its received `ho_req_ack`. -/
theorem frres_prod (hes : ReachableE rules es) {i : Nat} {c A M s : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS c A M ⟪pub "fr_res", s⟫)))) :
    ∃ (u u3 : Nat) (K Kamf NHn NCCn g aUE cN2 gUE : Bytes),
      es[u]? = some (.st (.user (Fact.St_1_AMF A K Kamf NHn NCCn s g aUE))) ∧
      es[u3]? = some (.st (.user (Fact.RcvS cN2 g A ⟪pub "ho_req_ack", aUE, gUE, pub "0"⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [amf_rcv_ack_snd_fr_res, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [amf_rcv_ack_snd_fr_res] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [amf_rcv_ack_snd_fr_res]))
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [amf_rcv_ack_snd_fr_res]))
      simp only [amf_rcv_ack_snd_fr_res, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
        Prem.fact] at hu0 hu3
      match c, hc with
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, rfl⟩ := this
        exact ⟨u0, u3, _, _, _, _, _, _, _, _, hu0, hu3⟩
      | 0, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `ho_req_ack` was sent by the gNB step `gnb_rcv_ho_req_snd_ack`, which logged `Running` and read a stored `!Handover_Session` and the `ho_req` from the same N2 channel. -/
theorem ack_prod (hes : ReachableE rules es) {i : Nat} {c g A aUE gUE n : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS c g A ⟪pub "ho_req_ack", aUE, gUE, n⟫)))) :
    ∃ (ev u2 u3 : Nat) (NH M e S : Bytes),
      ActionAt (build es) ev (LAction.user (Action.Running g S ⟪pub "UE", pub "gNB", ⟪pub "K_gNB_star", KDF NH g⟫⟫)) ∧
      es[u2]? = some (.st (.user (Fact.Handover_Session NH ⟪A, M, g, e, S⟫))) ∧
      es[u3]? = some (.st (.user (Fact.RcvS c A g ⟪pub "ho_req", aUE, NH, n⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [gnb_rcv_ho_req_snd_ack, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [gnb_rcv_ho_req_snd_ack] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [gnb_rcv_ho_req_snd_ack]))
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [gnb_rcv_ho_req_snd_ack]))
      simp only [gnb_rcv_ho_req_snd_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
        Prem.fact] at hu2 hu3
      match c, hc with
      | 2, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, rfl, rfl, rfl⟩ := this
        refine ⟨pre.length + gnb_rcv_ho_req_snd_ack.nFresh, u2, u3, _, _, _, _, ?_, hu2, hu3⟩
        rw [actionAt_build trace_disjoint]
        exact ⟨_, hstep.event, by simp [Rule.instAt, mkInstance, gnb_rcv_ho_req_snd_ack,
          gnb_rcv_ho_req_snd_ack.K_gNB_star]⟩
      | 0, _ | 1, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `ho_req` was sent by an AMF step `amf_rcv_fr_req_snd_ho_req`, with its fresh `AMF_UE_NGAP_ID` and its `K_gNB`. -/
theorem hoReq_prod (hes : ReachableE rules es) {i : Nat} {c A g aUE NH n : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS c A g ⟪pub "ho_req", aUE, NH, n⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : amf_rcv_fr_req_snd_ho_req.Vars) (hs : List Nat),
      StepAt rules es p amf_rcv_fr_req_snd_ho_req σ hs ∧ aUE = freshValue (p.length + 0) 32 ∧
      NH = KDF (KDF σ.K_ASME σ.NH) MAX := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [amf_rcv_fr_req_snd_ho_req, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [amf_rcv_fr_req_snd_ho_req] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      match c, hc with
      | 3, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, h5, h6, -⟩ := this
        refine ⟨pre, σ, _, hstep, ?_, by rw [← h6]⟩
        rw [← h5]
        (try dsimp only [amf_rcv_fr_req_snd_ho_req.AMF_UE_NGAP_ID])
        exact freshVec_get _ _ 0 (by decide)
      | 0, _ | 1, _ | 2, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `St_1_AMF` is the first conclusion of an AMF step `amf_rcv_fr_req_snd_ho_req`, with its fresh `AMF_UE_NGAP_ID` and its received `fr_req`. -/
theorem st1amf_prod (hes : ReachableE rules es) {u : Nat} {A K Kamf NHn NCCn s g aUE : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_AMF A K Kamf NHn NCCn s g aUE)))) :
    ∃ (p : List (Entry Fact Action)) (σ : amf_rcv_fr_req_snd_ho_req.Vars) (hs : List Nat),
      StepAt rules es p amf_rcv_fr_req_snd_ho_req σ hs ∧ aUE = freshValue (p.length + 0) 32 ∧ K = σ.K_ASME ∧
      ∃ (u4 : Nat) (c26 : Bytes),
        es[u4]? = some (.st (.user (Fact.RcvS c26 σ.MME_ID A ⟪pub "fr_req", K, s, g, σ.NAS_COUNT, σ.NH, σ.NCC⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [amf_rcv_fr_req_snd_ho_req, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [amf_rcv_fr_req_snd_ho_req] using this
  match hs, hln with
  | [u0, u1, u2, u3, u4], _ =>
    obtain ⟨-, hu4⟩ := hstep.prem _ (List.getElem_mem (n := 4) (by simp [amf_rcv_fr_req_snd_ho_req]))
    simp only [amf_rcv_fr_req_snd_ho_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu4
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_AMF.injEq] at hf
      obtain ⟨rfl, rfl, -, -, -, rfl, rfl, h8⟩ := hf
      refine ⟨pre, σ, _, hstep, ?_, rfl, u4, _, hu4⟩
      rw [← h8]
      (try dsimp only [amf_rcv_fr_req_snd_ho_req.AMF_UE_NGAP_ID])
      exact freshVec_get _ _ 0 (by decide)
    | 1, _ => simp at hf
    | 2, _ => simp at hf
    | 3, _ => simp at hf

/-- A stored `St_2_MME` is the first conclusion of an MME step `mme_rcv_ho_req_snd_fr_req`. -/
theorem st2mme_prod (hes : ReachableE rules es) {u : Nat} {M K nas NH ncc A g e S s : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_2_MME M K nas NH ncc A g e S s)))) :
    ∃ (p : List (Entry Fact Action)) (σ : mme_rcv_ho_req_snd_fr_req.Vars) (hs : List Nat),
      StepAt rules es p mme_rcv_ho_req_snd_fr_req σ hs ∧ M = σ.MME_ID ∧ K = σ.K_ASME ∧ NH = σ.NH ∧ A = σ.AMF_ID ∧
      g = σ.gNB_ID ∧ e = σ.eNB_ID ∧ S = σ.SUPI ∧ s = σ.eNB_UE_S1AP_ID := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [mme_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_2_MME.injEq] at hf
    obtain ⟨rfl, rfl, -, rfl, -, rfl, rfl, rfl, rfl, rfl⟩ := hf
    exact ⟨pre, σ, hs, hstep, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 1, _ => simp at hf
  | 2, _ => simp at hf

/-- A stored `fr_req` was sent by an MME step `mme_rcv_ho_req_snd_fr_req`. -/
theorem frreq_full (hes : ReachableE rules es) {i : Nat} {c M A K s g nas NH ncc : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS c M A ⟪pub "fr_req", K, s, g, nas, NH, ncc⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : mme_rcv_ho_req_snd_fr_req.Vars) (hs : List Nat),
      StepAt rules es p mme_rcv_ho_req_snd_fr_req σ hs ∧ K = σ.K_ASME ∧ s = σ.eNB_UE_S1AP_ID ∧ g = σ.gNB_ID ∧
      NH = σ.NH := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [mme_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      match c, hc with
      | 2, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, rfl, rfl, rfl, -, rfl, -⟩ := this
        exact ⟨pre, σ, _, hstep, rfl, rfl, rfl, rfl⟩
      | 0, _ | 1, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `St_2_eNB` was stored by `enb_snd_ho_required`, which consumed a `St_1_eNB` with the same values. -/
theorem st2enb_prod (hes : ReachableE rules es) {u : Nat} {e Ke M s g : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_2_eNB e Ke M s g)))) :
    ∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.St_1_eNB e Ke M s g))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [enb_snd_ho_required, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [enb_snd_ho_required] using this
  match hs, hln with
  | [u0, u1], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [enb_snd_ho_required]))
    simp only [enb_snd_ho_required, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_2_eNB.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨u0, hu0⟩
    | 1, _ => simp at hf

/-- A stored `St_1_eNB` is a conclusion of `init_UE`: its key is `KDF(K_ASME, 'MAX_NAS_COUNT')`. -/
theorem st1enb_prod (hes : ReachableE rules es) {u : Nat} {e Ke M s g : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_eNB e Ke M s g)))) :
    ∃ (p : List (Entry Fact Action)) (σ : init_UE.Vars) (hs : List Nat),
      StepAt rules es p init_UE σ hs ∧ Ke = KDF (freshValue (p.length + 1) 32) MAX ∧
      s = freshValue (p.length + 0) 32 ∧ e = σ.eNB_ID ∧ M = σ.MME_ID ∧ g = σ.gNB_ID := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [init_UE, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ => simp at hf
  | 2, _ => simp at hf
  | 3, _ => simp at hf
  | 4, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_eNB.injEq] at hf
    obtain ⟨rfl, h2, rfl, h4, rfl⟩ := hf
    refine ⟨pre, σ, hs, hstep, ?_, ?_, rfl, rfl, rfl⟩
    · rw [← h2]
      (try dsimp only [init_UE.K_ASME, init_UE.eNB_UE_S1AP_ID, init_UE.K_eNB, init_UE.NH, init_UE.NAS_COUNT, init_UE.NCC])
      rw [freshVec_get _ _ 1 (by decide)]
    · rw [← h4]
      (try dsimp only [init_UE.K_ASME, init_UE.eNB_UE_S1AP_ID, init_UE.K_eNB, init_UE.NH, init_UE.NAS_COUNT, init_UE.NCC])
      exact freshVec_get _ _ 0 (by decide)
  | 5, _ => simp at hf

/-- A stored `St_1_UE` is a conclusion of `init_UE`, with its fresh `K_ASME`. -/
theorem st1ue_prod (hes : ReachableE rules es) {u : Nat} {S K Ke NH M g e : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_UE S K Ke NH M g e)))) :
    ∃ (p : List (Entry Fact Action)) (σ : init_UE.Vars) (hs : List Nat),
      StepAt rules es p init_UE σ hs ∧ K = freshValue (p.length + 1) 32 ∧ S = σ.SUPI ∧ M = σ.MME_ID ∧
      g = σ.gNB_ID ∧ e = σ.eNB_ID ∧ u = p.length + init_UE.nFresh + 1 + 3 ∧ Ke = KDF K MAX ∧ NH = nh0 K := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [init_UE, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ => simp at hf
  | 2, _ => simp at hf
  | 3, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_UE.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    refine ⟨pre, σ, hs, hstep, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (try dsimp only [init_UE.K_ASME, init_UE.eNB_UE_S1AP_ID, init_UE.K_eNB, init_UE.NH, init_UE.NAS_COUNT, init_UE.NCC])
    exact freshVec_get _ _ 1 (by decide)
  | 4, _ => simp at hf
  | 5, _ => simp at hf

/-- A stored `St_1_MME` is a conclusion of `init_UE`, with its fresh `eNB_UE_S1AP_ID` and `K_ASME`. -/
theorem st1mme_full (hes : ReachableE rules es) {u : Nat} {M K nas S NH ncc s : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_MME M K nas S NH ncc s)))) :
    ∃ (p : List (Entry Fact Action)) (σ : init_UE.Vars) (hs : List Nat),
      StepAt rules es p init_UE σ hs ∧ K = freshValue (p.length + 1) 32 ∧ s = freshValue (p.length + 0) 32 ∧
      u = p.length + init_UE.nFresh + 1 + 5 ∧ NH = nh0 K := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [init_UE, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ => simp at hf
  | 2, _ => simp at hf
  | 3, _ => simp at hf
  | 4, _ => simp at hf
  | 5, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_MME.injEq] at hf
    obtain ⟨-, h2, -, -, h5, -, h7⟩ := hf
    refine ⟨pre, σ, hs, hstep, ?_, ?_, rfl, by rw [← h5, ← h2]⟩
    · rw [← h2]
      (try dsimp only [init_UE.K_ASME, init_UE.eNB_UE_S1AP_ID, init_UE.K_eNB, init_UE.NH, init_UE.NAS_COUNT, init_UE.NCC])
      exact freshVec_get _ _ 1 (by decide)
    · rw [← h7]
      (try dsimp only [init_UE.K_ASME, init_UE.eNB_UE_S1AP_ID, init_UE.K_eNB, init_UE.NH, init_UE.NAS_COUNT, init_UE.NCC])
      exact freshVec_get _ _ 0 (by decide)

/-- A stored `RcvS(cid, A, B, m)` was sent with `SndS(cid, A, B, m)`, or injected: then the compromise
    logged `Rev(B, 'secureChannel')`. -/
theorem rcvs_origin (hes : ReachableE rules es) {i : Nat} {cid A B m : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    (∃ i' : Nat, es[i']? = some (.st (.user (Fact.SndS cid A B m)))) ∨
      ((∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev B (pub "secureChannel")))) ∧
        ∃ k1, ActionAt (build es) k1 (LAction.K ⟪cid, A, B, m⟫ : LAction Action)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [receive_secure] using this
  match hs, hln with
  | [u], _ =>
    obtain ⟨-, hu⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
    simp only [receive_secure, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.RcvS.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      obtain ⟨pre2, r2, σ2, hs2, c2, hc2, hstep2, hf2, -⟩ := fact_origin hes hu
      have hm2 : _ ∈ _ := List.getElem_mem hc2
      rw [hf2] at hm2
      rcases mem_rules hstep2.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm2; done)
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
            exact .inl ⟨u2, by rw [hu2, h1, h2, h3, h4]⟩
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

/-- **Two MME steps of one session are one step**: each consumed the `St_1_MME` with its fresh
    `eNB_UE_S1AP_ID`, which `init_UE` stores once, and a linear trace consumes it once. -/
theorem mme_step_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : mme_rcv_ho_req_snd_fr_req.Vars} {hs hs' : List Nat}
    (h1 : StepAt rules es p mme_rcv_ho_req_snd_fr_req σ hs) (h2 : StepAt rules es p' mme_rcv_ho_req_snd_fr_req σ' hs')
    (hsid : σ.eNB_UE_S1AP_ID = σ'.eNB_UE_S1AP_ID) : p.length = p'.length := by
  have hln : hs.length = 4 := by have := h1.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
  have hln' : hs'.length = 4 := by have := h2.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1, u2, u3], _, [v0, v1, v2, v3], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_ho_req_snd_fr_req]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_ho_req_snd_fr_req]))
    simp only [mme_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu0 hv0
    obtain ⟨q, τ, hsq, hq, -, hs1, hu, -⟩ := st1mme_full hes hu0
    obtain ⟨q', τ', hsq', hq', -, hs1', hu', -⟩ := st1mme_full hes hv0
    rw [hsid] at hs1
    obtain ⟨hql, -, -⟩ := hq.fresh_unique rule_names_nodup hq' (by decide) (by decide) (hs1.symm.trans hs1')
    have huv : u0 = v0 := by rw [hu, hu', hql]
    subst huv
    have hl1 : (mme_rcv_ho_req_snd_fr_req.instAt σ [u0, u1, u2, u3] p.length).linear[0]? = some u0 := by
      simp [Rule.instAt, mkInstance, mme_rcv_ho_req_snd_fr_req, Prem.isLinear]
    have hl2 : (mme_rcv_ho_req_snd_fr_req.instAt σ' [u0, v1, v2, v3] p'.length).linear[0]? = some u0 := by
      simp [Rule.instAt, mkInstance, mme_rcv_ho_req_snd_fr_req, Prem.isLinear]
    obtain ⟨h, -⟩ := hl _ _ 0 0 _ _ _ h1.event h2.event hl1 hl2
    simpa [mme_rcv_ho_req_snd_fr_req] using h

/-- Two MME steps at one position have the same values. -/
theorem mme_same {p p' : List (Entry Fact Action)} {σ σ' : mme_rcv_ho_req_snd_fr_req.Vars} {hs hs' : List Nat}
    (h1 : StepAt rules es p mme_rcv_ho_req_snd_fr_req σ hs) (h2 : StepAt rules es p' mme_rcv_ho_req_snd_fr_req σ' hs')
    (hp : p.length = p'.length) :
    σ.MME_ID = σ'.MME_ID ∧ σ.K_ASME = σ'.K_ASME ∧ σ.NH = σ'.NH ∧ σ.AMF_ID = σ'.AMF_ID ∧ σ.gNB_ID = σ'.gNB_ID ∧
      σ.eNB_ID = σ'.eNB_ID ∧ σ.SUPI = σ'.SUPI := by
  have := h1.conc_eq h2 hp 0 (by simp [mme_rcv_ho_req_snd_fr_req]) (by simp [mme_rcv_ho_req_snd_fr_req])
  simp only [mme_rcv_ho_req_snd_fr_req, List.getElem_cons_zero, Fact.St_2_MME.injEq] at this
  obtain ⟨h1, h2, -, h4, -, h6, h7, h8, h9, -⟩ := this
  exact ⟨h1, h2, h4, h6, h7, h8, h9⟩

/-- Two AMF steps with the same fresh `AMF_UE_NGAP_ID` are one step, with the same `K_ASME` and `NH`. -/
theorem amf_same_fresh {p p' : List (Entry Fact Action)} {σ σ' : amf_rcv_fr_req_snd_ho_req.Vars}
    {hs hs' : List Nat} (h1 : StepAt rules es p amf_rcv_fr_req_snd_ho_req σ hs)
    (h2 : StepAt rules es p' amf_rcv_fr_req_snd_ho_req σ' hs')
    (he : freshValue (p.length + 0) 32 = freshValue (p'.length + 0) 32) :
    σ.K_ASME = σ'.K_ASME ∧ σ.NH = σ'.NH := by
  obtain ⟨hp, -, -⟩ := h1.fresh_unique rule_names_nodup h2 (by decide) (by decide) he
  have := h1.conc_eq h2 hp 0 (by simp [amf_rcv_fr_req_snd_ho_req]) (by simp [amf_rcv_fr_req_snd_ho_req])
  simp only [amf_rcv_fr_req_snd_ho_req, List.getElem_cons_zero, Fact.St_1_AMF.injEq] at this
  obtain ⟨-, h2, h3, -⟩ := this
  exact ⟨h2, (kdf_inj h3).2⟩

/-- Two `init_UE` steps with the same fresh `K_ASME` are one step, with the same values. -/
theorem init_same {p p' : List (Entry Fact Action)} {σ σ' : init_UE.Vars}
    {hs hs' : List Nat} (h1 : StepAt rules es p init_UE σ hs) (h2 : StepAt rules es p' init_UE σ' hs')
    (hK : freshValue (p.length + 1) 32 = freshValue (p'.length + 1) 32) :
    p.length = p'.length ∧ σ.SUPI = σ'.SUPI ∧ σ.MME_ID = σ'.MME_ID ∧ σ.gNB_ID = σ'.gNB_ID ∧ σ.eNB_ID = σ'.eNB_ID := by
  obtain ⟨hp, -, -⟩ := h1.fresh_unique rule_names_nodup h2 (by decide) (by decide) hK
  have := h1.conc_eq h2 hp 3 (by simp [init_UE]) (by simp [init_UE])
  simp only [init_UE, List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_UE.injEq] at this
  exact ⟨hp, this.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩

/-- A UE's `Commit` of a `K_gNB*` was logged by `ue_rcv_ho_cmd_snd_ho_complete`. -/
theorem commit_prod (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action} {a b r : Bytes}
    (hi : es[i]? = some (.ev ri))
    (hm : LAction.user (Action.Commit a b ⟪pub "UE", pub "gNB", ⟪pub "K_gNB_star", r⟫⟫) ∈ ri.actions) :
    ∃ (p : List (Entry Fact Action)) (σ : ue_rcv_ho_cmd_snd_ho_complete.Vars) (hs : List Nat),
      StepAt rules es p ue_rcv_ho_cmd_snd_ho_complete σ hs ∧ i = p.length + 0 ∧
      ri = ue_rcv_ho_cmd_snd_ho_complete.instAt σ hs p.length ∧ a = σ.SUPI ∧ b = σ.gNB_ID ∧
      r = KDF (KDF (KDF σ.K_ASME σ.NH) MAX) σ.gNB_ID := by
  obtain ⟨pre, rl, σ, hs, hstep, hpos, rfl, ha⟩ := user_action_origin hes hi hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at ha; done)
  · simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_cons, Action.Commit.injEq, reduceCtorEq, List.not_mem_nil,
      or_false, false_or] at ha
    obtain ⟨rfl, rfl, h3⟩ := ha
    have := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, h4⟩ := this
    obtain ⟨-, rfl⟩ := pair_inj' h4
    exact ⟨pre, σ, hs, hstep, hpos, rfl, rfl, rfl, rfl⟩
  · simp only [gnb_rcv_ho_complete_snd_ho_notify, List.mem_cons, Action.Commit.injEq, reduceCtorEq,
      List.not_mem_nil, or_false, false_or] at ha
    exact (tag_ne (by decide) ha.2.2).elim

theorem es_of_at {i : Nat} {f : Fact} (h : ((build es).at? i : Option (StE Fact)) = some ⟨LFact.user f⟩) :
    es[i]? = some (.st (.user f)) := by
  rw [at?_build_st trace_disjoint] at h
  cases he : es[i]? with
  | none => simp [he] at h
  | some en => cases en <;> simp_all [Entry.st?]

/-- An MME step whose `eNB_UE_S1AP_ID` is the fresh one of an `init_UE` step consumed that step's `St_1_MME`:
    its `K_ASME` is that step's, and its `NH` the initial one. -/
theorem mme_of_sid (hes : ReachableE rules es) {p3 q : List (Entry Fact Action)}
    {σ3 : mme_rcv_ho_req_snd_fr_req.Vars} {τ : init_UE.Vars} {hs3 hsq : List Nat}
    (h3 : StepAt rules es p3 mme_rcv_ho_req_snd_fr_req σ3 hs3) (hq : StepAt rules es q init_UE τ hsq)
    (hsid : σ3.eNB_UE_S1AP_ID = freshValue (q.length + 0) 32) :
    σ3.K_ASME = freshValue (q.length + 1) 32 ∧ σ3.NH = nh0 σ3.K_ASME := by
  have hln : hs3.length = 4 := by have := h3.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
  match hs3, hln, h3 with
  | [u0, u1, u2, u3], _, h3 =>
    obtain ⟨-, hu0⟩ := h3.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_ho_req_snd_fr_req]))
    simp only [mme_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu0
    obtain ⟨q', τ', hsq', hq', hK, hs, -, hNH⟩ := st1mme_full hes hu0
    obtain ⟨hql, -, -⟩ := hq'.fresh_unique rule_names_nodup hq (by decide) (by decide) (hs.symm.trans hsid)
    exact ⟨by rw [hK, hql], hNH⟩

end Origin2

/-- A publishable `K_eNB = KDF(K_ASME, 'MAX_NAS_COUNT')`: `K_ASME` is corrupt (its MME's channels or a
    reveal to its MME), or `K_eNB` was revealed to its eNB (as in `secret_k_enb`). -/
theorem enb_key {trP : ProofTrace} (hinv : trP.Invariant) {j k : Nat} {K M S e : Bytes}
    (hk : asmeOk K M (trP.prefix j)) (hku : K.HasUsage (asmeUsage S e) (trP.prefix j))
    (hp : (KDF K MAX).Publishable (trP.prefix k)) :
    (asmeLabel M K).IsCorrupt trP.erase ∨
      ∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev e ⟪pub "K_eNB", KDF K MAX⟫)) := by
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := asme_trP hk
  have hkc : ((KDF K MAX).label trP).IsCorrupt trP.erase := by
    have := corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (prefix_erase_le trP k) hp.2)
    rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hp.1)] at this
  rcases corrupt_kdf hkc with hkdf | hall
  · rcases hkdf with ⟨k', X, t, hk'⟩ | ⟨⟨c, d, hcd⟩, -⟩
    · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
      rcases hrev.2.2.2.2.2 t _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) not_fresh_kdf
      · obtain ⟨S', K', -, hx, -⟩ := hrev.2.1 _ rfl
        exact absurd (kdf_inj hx).2.symm kdf_ne_pub
      · obtain ⟨S', e', K', -, hmem', hx, -, hki', hku'⟩ := hrev.2.2.1 _ rfl
        obtain ⟨rfl, -⟩ := kdf_inj hx
        rcases usage_or_corrupt hkw hku with hu | hc
        · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
          · obtain ⟨-, rfl⟩ := asmeUsage_inj (hu'.symm.trans hu)
            exact .inr ⟨k', rk, hrk, hmem'⟩
          · rw [hlab] at hc; exact .inl hc
        · rw [hlab] at hc; exact .inl hc
      · obtain ⟨K', -, hx⟩ := hrev.2.2.2.1 _ rfl
        rcases hx with hx | hx
        · exact absurd (kdf_inj hx).2.symm kdf_ne_pub
        · exact absurd (kdf_inj hx.1).1 (fresh_ne_kdf hk.1)
      · obtain ⟨NH, g, hx, hg, -⟩ := hrev.2.2.2.2.1 _ rfl
        obtain ⟨-, rfl⟩ := kdf_inj hx
        exact absurd hg (by rw [pub_not_fresh]; decide)
    · simp only [List.cons.injEq] at hcd
      exact absurd hcd.1 (fresh_ne_kdf hk.1)
  · have hc := hall.1
    rw [hlab] at hc
    exact .inl hc

/-- **`injectiveagreement_ue_gnb_k_gnb`**, with the stored premises (D81) and the key-aware encryption
    predicate (§17 item 8): the UE's `ho_cmd` under `K_eNB` was forwarded by the eNB of its session (or
    `K_eNB` is known); the eNB received it from the MME step of its session's `St_1_MME`, which received
    the `fr_res` from the AMF step of the `ho_req_ack`, which the gNB step that logs `Running` sent; its
    `NH` is the UE's `K_gNB` (the AMF's fresh `AMF_UE_NGAP_ID` names its step, whose `fr_req` the session's
    MME step sent), and its SUPI is the UE's (`hs_unique`). An injected message names an honest party. A UE
    commit consumes the `St_1_UE` of its fresh `K_ASME`, once. -/
theorem injectiveagreement_ue_gnb_k_gnb_proof : injectiveagreement_ue_gnb_k_gnb := by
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
  have hu1' : es[u1]? = some (.st (.user (Fact.Handover_Session (KDF (KDF σ.K_ASME σ.NH) MAX)
      ⟪σ.AMF_ID, σ.MME_ID, σ.gNB_ID, σ.eNB_ID, σ.SUPI⟫))) := hu1
  have hu2' : es[u2]? = some (.st (.In (node "senc" [⟪pub "ho_cmd", σ.gNB_ID⟫, σ.K_eNB]))) := by
    rw [← esenc]; exact hu2
  -- the received `ho_cmd`
  obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu2'
  have hK : ActionAt trP.erase p0.length
      (LAction.K (node "senc" [⟪pub "ho_cmd", σ.gNB_ID⟫, σ.K_eNB]) : LAction Action) := by
    rw [hes_eq, actionAt_build trace_disjoint]
    refine ⟨isendInst (node "senc" [⟪pub "ho_cmd", σ.gNB_ID⟫, σ.K_eNB]), ?_, by simp [isendInst]⟩
    rw [getElem?_of_prefix hp0 (by simp)]
    simp
  obtain ⟨rk, hrk, hmk⟩ := hK
  have hkp : (node "senc" [⟪pub "ho_cmd", σ.gNB_ID⟫, σ.K_eNB]).Publishable (trP.prefix p0.length) :=
    Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
  have hst0 : (trP.erase.at? u0 : Option (StE Fact)) =
      some ⟨LFact.user (Fact.St_1_UE σ.SUPI σ.K_ASME σ.K_eNB σ.NH σ.MME_ID σ.gNB_ID σ.eNB_ID)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, hu0]; rfl
  obtain ⟨hak, hku, -, -⟩ := (stored_inv hinv hst0 : asmeOk σ.K_ASME σ.MME_ID _ ∧ _ ∧ _ ∧ _)
  obtain ⟨q2, τ2, hs2, hq2, hK2, -, hM2, -, he2, hpos2, hKe2, hNH2⟩ := st1ue_prod hes hu0
  have hsplit : σ.K_eNB.Publishable (trP.prefix p0.length) ∨
      enbFwd (trP.prefix p0.length).erase σ.K_eNB σ.gNB_ID := by
    rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hkgp⟩
    · exact .inr (hpk.1 σ.K_ASME hKe2 σ.gNB_ID rfl)
    · exact .inl hkgp
  refine hsplit.elim (fun hkp' => ?_) (fun hfw => ?_)
  · rw [hKe2] at hkp'
    rcases enb_key hinv hak hku hkp' with (⟨j', hj'⟩ | ⟨j', hj'⟩) | ⟨k', hk'⟩
    · exact .inr ⟨_, _, j', hj', hHM⟩
    · exact .inr ⟨_, _, j', hj', hHM⟩
    · exact .inr ⟨_, _, k', hk', hHe⟩
  -- the eNB step that forwarded it
  have hfw' := enbFwd_later (prefix_erase_le trP p0.length) hfw
  rw [hes_eq] at hfw'
  obtain ⟨i1, e', M', s, hi1, i1', cid, hi1'⟩ := hfw'
  have hi1e := es_of_at hi1
  have hi1e' := es_of_at hi1'
  obtain ⟨u0', hu0'⟩ := st2enb_prod hes hi1e
  obtain ⟨q1, τ1, hs1, hq1, hKe1, hs1f, he1, hM1, -⟩ := st1enb_prod hes hu0'
  have hf12 : freshValue (q1.length + 1) 32 = freshValue (q2.length + 1) 32 := by
    rw [← hK2]; exact (kdf_inj (hKe1.symm.trans hKe2)).1
  obtain ⟨-, -, hM12, -, he12⟩ := init_same hq1 hq2 hf12
  have hee : e' = σ.eNB_ID := by rw [he1, he12, ← he2]
  have hMM : M' = σ.MME_ID := by rw [hM1, hM12, ← hM2]
  subst hee hMM
  -- the MME step that sent the `ho_cmd`
  refine (viaRcv hi1e' hHe).elim (fun ⟨i2, hi2⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨u, u3, K', nas, NH', ncc, A, g', S', c26, hu, hu3⟩ := hocmd_prod hes hi2
  obtain ⟨p3, σ3, hs3, hst3, -, -, -, hA3, -, -, -, hs3'⟩ := st2mme_prod hes hu
  obtain ⟨hK3, hNH3⟩ := mme_of_sid hes hst3 hq1 (hs3'.symm.trans hs1f)
  have hKK : σ3.K_ASME = σ.K_ASME := hK3.trans (hf12.trans hK2.symm)
  have hNN : σ3.NH = σ.NH := by rw [hNH3, hKK, hNH2]
  have hhs3 := hst3.conc 1 (by simp [mme_rcv_ho_req_snd_fr_req])
  simp only [mme_rcv_ho_req_snd_fr_req, List.getElem_cons_succ, List.getElem_cons_zero] at hhs3
  have hhs3' : es[p3.length + mme_rcv_ho_req_snd_fr_req.nFresh + 1 + 1]? = some (.st (.user
      (Fact.Handover_Session (KDF (KDF σ.K_ASME σ.NH) MAX) ⟪σ3.AMF_ID, σ3.MME_ID, σ3.gNB_ID, σ3.eNB_ID, σ3.SUPI⟫))) := by
    rw [← hKK, ← hNN]; exact hhs3
  have htup := tuple_inj sig_known rfl (by simp) (hs_unique hes hl hu1' hhs3')
  simp only [List.cons.injEq, and_true] at htup
  obtain ⟨hA3', -, hg3', -, -⟩ := htup
  have hAA : A = σ.AMF_ID := by rw [hA3, ← hA3']
  subst hAA
  -- the AMF step that sent the `fr_res`
  refine (viaRcv hu3 hHM).elim (fun ⟨i3, hi3⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨v, v3, K'', Kamf, NHn, NCCn, g'', aUE, cN2, gUE, hv, hv3⟩ := frres_prod hes hi3
  obtain ⟨p5, σ5, hs5, hst5, haUE5, hK5, v4, c26', hv4⟩ := st1amf_prod hes hv
  refine (viaRcv hv4 hHA).elim (fun ⟨i4, hi4⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨p6, σ6, hs6, hst6, hK6, hs6', hg6, hNH6⟩ := frreq_full hes hi4
  have hp36 := mme_step_unique hes hl hst3 hst6 (hs3'.symm.trans hs6')
  obtain ⟨-, hK36, hNH36, -, hg36, -, -⟩ := mme_same hst3 hst6 hp36
  have hgg : g'' = σ.gNB_ID := by rw [hg6, ← hg36, ← hg3']
  have hK5' : σ5.K_ASME = σ.K_ASME := by rw [← hK5, hK6, ← hK36, hKK]
  have hNH5' : σ5.NH = σ.NH := by rw [hNH6, ← hNH36, hNN]
  subst hgg
  -- the gNB step that sent the `ho_req_ack`
  refine (viaRcv hv3 hHA).elim (fun ⟨i5, hi5⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨ev5, w2, w3, NH5, M5, e5, S5, hrun, hw2, hw3⟩ := ack_prod hes hi5
  refine (viaRcv hw3 hHg).elim (fun ⟨i6, hi6⟩ => ?_) (fun hrev => .inr hrev)
  obtain ⟨p7, σ7, hs7, hst7, haUE7, hNH7⟩ := hoReq_prod hes hi6
  obtain ⟨hK57, hNH57⟩ := amf_same_fresh hst5 hst7 (haUE5.symm.trans haUE7)
  have hNH5eq : NH5 = KDF (KDF σ.K_ASME σ.NH) MAX := by rw [hNH7, ← hK57, ← hNH57, hK5', hNH5']
  rw [hNH5eq] at hw2
  have htup2 := tuple_inj sig_known rfl (by simp) (hs_unique hes hl hu1' hw2)
  simp only [List.cons.injEq, and_true] at htup2
  obtain ⟨-, -, -, -, hSS⟩ := htup2
  rw [hNH5eq, ← hSS, ← hes_eq] at hrun
  refine .inl ⟨ev5, hrun, ?_⟩
  -- injectivity: a UE commit consumes the `St_1_UE` of its fresh `K_ASME`
  rintro ⟨a2, b2, i2', hi2', hne⟩
  rw [hes_eq, actionAt_build trace_disjoint] at hi2'
  obtain ⟨ri2, hri2, hmem2⟩ := hi2'
  obtain ⟨p', σ', hs', hst', -, rfl, -, -, hr'⟩ := commit_prod hes hri2 hmem2
  have hK' : σ.K_ASME = σ'.K_ASME := (kdf_inj (kdf_inj (kdf_inj hr').1).1).1
  have hln' : hs'.length = 3 := by have := hst'.checks.1; simpa [ue_rcv_ho_cmd_snd_ho_complete] using this
  obtain ⟨w0, w1, w2', rfl⟩ : ∃ w0 w1 w2', hs' = [w0, w1, w2'] := by
    match hs', hln' with | [w0, w1, w2'], _ => exact ⟨w0, w1, w2', rfl⟩
  obtain ⟨-, hw0⟩ := hst'.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ho_cmd_snd_ho_complete]))
  simp only [ue_rcv_ho_cmd_snd_ho_complete, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
    Prem.fact] at hw0
  obtain ⟨q', τ', hsq', hq', hKq', -, -, -, -, hposq', -, -⟩ := st1ue_prod hes hw0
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

/-! ## `injectiveagreement_gnb_ue_k_gnb` -/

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
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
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

/-- A stored `St_1_gNB` is the first conclusion of a gNB step `gnb_rcv_ho_req_snd_ack`, with its consumed `ho_req`. -/
theorem st1gnb_prod (hes : ReachableE rules es) {u : Nat} {g Ks NH ncc aUE gUE : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_gNB g Ks NH ncc aUE gUE)))) :
    ∃ (p : List (Entry Fact Action)) (σ : gnb_rcv_ho_req_snd_ack.Vars) (hs : List Nat),
      StepAt rules es p gnb_rcv_ho_req_snd_ack σ hs ∧ Ks = KDF σ.NH σ.gNB_ID ∧ g = σ.gNB_ID ∧ NH = σ.NH ∧
      u = p.length + gnb_rcv_ho_req_snd_ack.nFresh + 1 + 0 ∧ ∃ r : Nat,
        es[r]? = some (.st (.user (Fact.RcvS σ.cid_N2 σ.AMF_ID σ.gNB_ID
          ⟪pub "ho_req", σ.AMF_UE_NGAP_ID, σ.NH, σ.NCC⟫))) ∧
        (gnb_rcv_ho_req_snd_ack.instAt σ hs p.length).linear[0]? = some r := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [gnb_rcv_ho_req_snd_ack, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [gnb_rcv_ho_req_snd_ack] using this
  match hs, hln with
  | [u0, u1, u2, u3, u4], _ =>
    obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [gnb_rcv_ho_req_snd_ack]))
    simp only [gnb_rcv_ho_req_snd_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu3
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_gNB.injEq] at hf
      obtain ⟨rfl, h2, rfl, -, -, -⟩ := hf
      exact ⟨pre, σ, _, hstep, by rw [← h2], rfl, rfl, rfl, u3, hu3,
        by simp [Rule.instAt, mkInstance, gnb_rcv_ho_req_snd_ack, Prem.isLinear]⟩
    | 1, _ => simp at hf
    | 2, _ => simp at hf

/-- A stored `ho_req` is the fourth conclusion of an AMF step, with its consumed `fr_req`. -/
theorem hoReq_full (hes : ReachableE rules es) {i : Nat} {c A g aUE NH n : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS c A g ⟪pub "ho_req", aUE, NH, n⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : amf_rcv_fr_req_snd_ho_req.Vars) (hs : List Nat),
      StepAt rules es p amf_rcv_fr_req_snd_ho_req σ hs ∧ NH = KDF (KDF σ.K_ASME σ.NH) MAX ∧
      i = p.length + amf_rcv_fr_req_snd_ho_req.nFresh + 1 + 3 ∧ ∃ f : Nat,
        es[f]? = some (.st (.user (Fact.RcvS σ.cid_N26 σ.MME_ID σ.AMF_ID
          ⟪pub "fr_req", σ.K_ASME, σ.eNB_UE_S1AP_ID, σ.gNB_ID, σ.NAS_COUNT, σ.NH, σ.NCC⟫))) ∧
        (amf_rcv_fr_req_snd_ho_req.instAt σ hs p.length).linear[0]? = some f := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [amf_rcv_fr_req_snd_ho_req, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [amf_rcv_fr_req_snd_ho_req] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      obtain ⟨-, hu4⟩ := hstep.prem _ (List.getElem_mem (n := 4) (by simp [amf_rcv_fr_req_snd_ho_req]))
      simp only [amf_rcv_fr_req_snd_ho_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
        Prem.fact] at hu4
      match c, hc with
      | 3, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, -, h6, -⟩ := this
        exact ⟨pre, σ, _, hstep, by rw [← h6], rfl, u4, hu4,
          by simp [Rule.instAt, mkInstance, amf_rcv_fr_req_snd_ho_req, Prem.isLinear]⟩
      | 0, _ | 1, _ | 2, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `fr_req` is the third conclusion of an MME step. -/
theorem frreq_full2 (hes : ReachableE rules es) {i : Nat} {c M A K s g nas NH ncc : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS c M A ⟪pub "fr_req", K, s, g, nas, NH, ncc⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : mme_rcv_ho_req_snd_fr_req.Vars) (hs : List Nat),
      StepAt rules es p mme_rcv_ho_req_snd_fr_req σ hs ∧ K = σ.K_ASME ∧
      i = p.length + mme_rcv_ho_req_snd_fr_req.nFresh + 1 + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [mme_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      match c, hc with
      | 2, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at this
        subst h1 h2 h3
        obtain ⟨-, rfl, -, -, -, -, -⟩ := this
        exact ⟨pre, σ, _, hstep, rfl, rfl⟩
      | 0, _ | 1, _ => simp at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, or_false,
      enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, gnb_rcv_ho_complete_snd_ho_notify, enb_snd_ho_required.msgOut, mme_rcv_ho_req_snd_fr_req.msgOut, amf_rcv_fr_req_snd_ho_req.msgOut, gnb_rcv_ho_req_snd_ack.msgOut, amf_rcv_ack_snd_fr_res.msgOut, mme_rcv_fr_res_snd_ho_cmd.msgOut, gnb_rcv_ho_complete_snd_ho_notify.msgOut] at hm
    obtain ⟨-, -, -, h4⟩ := hm
    first
      | exact (tag_ne (by decide) h4).elim
      | exact (tag_ne (by decide) h4.symm).elim
      | exact (pair_ne_pub h4).elim
      | exact (pair_ne_pub h4.symm).elim

/-- A stored `!Handover_Session` is the second conclusion of an MME step, with its consumed `St_1_MME`. -/
theorem hs_full (hes : ReachableE rules es) {u : Nat} {NHs A M g e S : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Handover_Session NHs ⟪A, M, g, e, S⟫)))) :
    ∃ (p : List (Entry Fact Action)) (σ : mme_rcv_ho_req_snd_fr_req.Vars) (hs : List Nat),
      StepAt rules es p mme_rcv_ho_req_snd_fr_req σ hs ∧ NHs = KDF (KDF σ.K_ASME σ.NH) MAX ∧ A = σ.AMF_ID ∧
      M = σ.MME_ID ∧ S = σ.SUPI ∧ ∃ u0 : Nat, es[u0]? = some (.st (.user (Fact.St_1_MME σ.MME_ID σ.K_ASME
        σ.NAS_COUNT σ.SUPI σ.NH σ.NCC σ.eNB_UE_S1AP_ID))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm; done)
  simp only [mme_rcv_ho_req_snd_fr_req, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 4 := by have := hstep.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
  match hs, hln with
  | [u0, u1, u2, u3], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_ho_req_snd_fr_req]))
    simp only [mme_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, List.getElem_cons_succ,
      Prem.fact] at hu0
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.Handover_Session.injEq] at hf
      obtain ⟨h1, h2⟩ := hf
      have := tuple_inj sig_known rfl (by simp) h2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, rfl, -, -, rfl⟩ := this
      exact ⟨pre, σ, _, hstep, by rw [← h1], rfl, rfl, rfl, u0, hu0⟩
    | 2, _ => simp at hf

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
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at hm2; done)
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


/-- A gNB's `Commit` of a `K_gNB*` was logged by `gnb_rcv_ho_complete_snd_ho_notify`. -/
theorem commit_gnb (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action} {a b r : Bytes}
    (hi : es[i]? = some (.ev ri))
    (hm : LAction.user (Action.Commit a b ⟪pub "gNB", pub "UE", ⟪pub "K_gNB_star", r⟫⟫) ∈ ri.actions) :
    ∃ (p : List (Entry Fact Action)) (σ : gnb_rcv_ho_complete_snd_ho_notify.Vars) (hs : List Nat),
      StepAt rules es p gnb_rcv_ho_complete_snd_ho_notify σ hs ∧ i = p.length + 0 ∧
      ri = gnb_rcv_ho_complete_snd_ho_notify.instAt σ hs p.length ∧ a = σ.gNB_ID ∧ b = σ.SUPI ∧ r = σ.K_gNB_star := by
  obtain ⟨pre, rl, σ, hs, hstep, hpos, rfl, ha⟩ := user_action_origin hes hi hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at ha; done)
  · simp only [ue_rcv_ho_cmd_snd_ho_complete, List.mem_cons, Action.Commit.injEq, reduceCtorEq, List.not_mem_nil,
      or_false, false_or] at ha
    exact (tag_ne (by decide) ha.2.2).elim
  · simp only [gnb_rcv_ho_complete_snd_ho_notify, List.mem_cons, Action.Commit.injEq, reduceCtorEq,
      List.not_mem_nil, or_false, false_or] at ha
    obtain ⟨rfl, rfl, h3⟩ := ha
    have := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨-, -, h4⟩ := this
    obtain ⟨-, rfl⟩ := pair_inj' h4
    exact ⟨pre, σ, hs, hstep, hpos, rfl, rfl, rfl, rfl⟩

/-- A UE's `Running` towards a gNB was logged by `ue_rcv_ho_cmd_snd_ho_complete`, which read the stored
    handover session of its `K_gNB`. -/
theorem running_ue (hes : ReachableE rules es) {j : Nat} {S g r : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Running S g ⟪pub "gNB", pub "UE", ⟪pub "K_gNB_star", r⟫⟫))) :
    ∃ (p : List (Entry Fact Action)) (σ : ue_rcv_ho_cmd_snd_ho_complete.Vars) (hs : List Nat),
      StepAt rules es p ue_rcv_ho_cmd_snd_ho_complete σ hs ∧ S = σ.SUPI ∧ g = σ.gNB_ID ∧
      r = KDF (KDF (KDF σ.K_ASME σ.NH) MAX) σ.gNB_ID ∧ ∃ u1 : Nat,
        es[u1]? = some (.st (.user (Fact.Handover_Session (KDF (KDF σ.K_ASME σ.NH) MAX)
          ⟪σ.AMF_ID, σ.MME_ID, σ.gNB_ID, σ.eNB_ID, σ.SUPI⟫))) := by
  rw [actionAt_build trace_disjoint] at hj
  obtain ⟨ri, hri, hm⟩ := hj
  obtain ⟨pre, rl, σ, hs, hstep, -, -, ha⟩ := user_action_origin hes hri hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_AMF, init_MME, init_eNB, init_gNB, create_UE, init_UE, connect_networks_N26, connect_networks_N2, connect_networks_S1, reveal_k_asme, reveal_k_amf, reveal_k_enb, reveal_k_gnb_star, reveal_nh, enb_snd_ho_required, mme_rcv_ho_req_snd_fr_req, amf_rcv_fr_req_snd_ho_req, gnb_rcv_ho_req_snd_ack, amf_rcv_ack_snd_fr_res, mme_rcv_fr_res_snd_ho_cmd, enb_fwd_ho_cmd, ue_rcv_ho_cmd_snd_ho_complete, gnb_rcv_ho_complete_snd_ho_notify, amf_rcv_ho_notify, handover_complete] at ha; done)
  · simp only [gnb_rcv_ho_req_snd_ack, List.mem_cons, Action.Running.injEq, reduceCtorEq, List.not_mem_nil,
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

/-- **Two MME steps of one `K_ASME` are one step** (its `St_1_MME`, stored once, is consumed once). -/
theorem mme_step_uniqueK (hes : ReachableE rules es) (hl : LinearE es) {p p' : List (Entry Fact Action)}
    {σ σ' : mme_rcv_ho_req_snd_fr_req.Vars} {hs hs' : List Nat}
    (h1 : StepAt rules es p mme_rcv_ho_req_snd_fr_req σ hs) (h2 : StepAt rules es p' mme_rcv_ho_req_snd_fr_req σ' hs')
    (hK : σ.K_ASME = σ'.K_ASME) : p.length = p'.length := by
  have hln : hs.length = 4 := by have := h1.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
  have hln' : hs'.length = 4 := by have := h2.checks.1; simpa [mme_rcv_ho_req_snd_fr_req] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1, u2, u3], _, [v0, v1, v2, v3], _, h1, h2 =>
    obtain ⟨-, hu0⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_ho_req_snd_fr_req]))
    obtain ⟨-, hv0⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [mme_rcv_ho_req_snd_fr_req]))
    simp only [mme_rcv_ho_req_snd_fr_req, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu0 hv0
    obtain ⟨q, τ, hsq, hq, hK1, -, hu, -⟩ := st1mme_full hes hu0
    obtain ⟨q', τ', hsq', hq', hK1', -, hu', -⟩ := st1mme_full hes hv0
    rw [hK] at hK1
    obtain ⟨hql, -, -⟩ := hq.fresh_unique rule_names_nodup hq' (by decide) (by decide) (hK1.symm.trans hK1')
    have huv : u0 = v0 := by rw [hu, hu', hql]
    subst huv
    have hl1 : (mme_rcv_ho_req_snd_fr_req.instAt σ [u0, u1, u2, u3] p.length).linear[0]? = some u0 := by
      simp [Rule.instAt, mkInstance, mme_rcv_ho_req_snd_fr_req, Prem.isLinear]
    have hl2 : (mme_rcv_ho_req_snd_fr_req.instAt σ' [u0, v1, v2, v3] p'.length).linear[0]? = some u0 := by
      simp [Rule.instAt, mkInstance, mme_rcv_ho_req_snd_fr_req, Prem.isLinear]
    obtain ⟨h, -⟩ := hl _ _ 0 0 _ _ _ h1.event h2.event hl1 hl2
    simpa [mme_rcv_ho_req_snd_fr_req] using h

end Origin3

/-- **A corrupt `K_gNB* = KDF(K_gNB, gNB)` of a session** (as in `secret_k_gnb_star`): revealed to the gNB,
    `K_gNB` revealed to (or sent over the compromised channels of) the AMF of its session, `K_AMF` revealed
    to the UE, or `K_ASME` corrupt (its MME). -/
theorem gstar_core {trP : ProofTrace} (hinv : trP.Invariant) {es : List (Entry Fact Action)}
    (hes : ReachableE rules es) (hl : LinearE es) (hes_eq : trP.erase = build es)
    {K M S e g A : Bytes} {j : Nat} (hgf : isFresh g = true)
    (hk : asmeOk K M (trP.prefix j)) (hku : K.HasUsage (asmeUsage S e) (trP.prefix j))
    (hho : hoSession trP.erase (KDF (KDF K (nh0 K)) MAX) A)
    (hc : ((KDF (KDF (KDF K (nh0 K)) MAX) g).label trP).IsCorrupt trP.erase) :
    (∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev M d))) ∨
      (∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev g d))) ∨
      (∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev A d))) ∨
      ∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev S d)) := by
  have huniq : ∀ {K A A' : Bytes}, hoSession trP.erase K A → hoSession trP.erase K A' → A = A' := by
    intro K A A' h1 h2
    rw [hes_eq] at h1 h2
    obtain ⟨i1, M, g, e, S, h1⟩ := es_of_hoSession h1
    obtain ⟨i2, M', g', e', S', h2⟩ := es_of_hoSession h2
    exact (tuple5_inj (hs_unique hes hl h1 h2)).1
  have hkw := Bytes.wellFormed_of_invariant _ _ hk.2.1
  have hlab := asme_trP hk
  have asmeR : (asmeLabel M K).IsCorrupt trP.erase → ∃ d k, ActionAt trP.erase k (LAction.user (Action.Rev M d)) := by
    rintro (⟨j', hj'⟩ | ⟨j', hj'⟩) <;> exact ⟨_, j', hj'⟩
  have kamf : ((KDF K (nh0 K)).label trP).IsCorrupt trP.erase → (asmeLabel M K).IsCorrupt trP.erase ∨
      ∃ k', ActionAt trP.erase k' (LAction.user (Action.Rev S ⟪pub "K_AMF", KDF K (nh0 K)⟫)) := by
    intro hc
    rcases corrupt_kdf hc with hkdf | hall
    · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨⟨c, d, hcd⟩, -⟩
      · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
        rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
        · exact absurd (hrev.1 _ rfl) not_fresh_kdf
        · obtain ⟨S', K', hmem', hx, -, hki', e', hku'⟩ := hrev.2.1 _ rfl
          obtain ⟨rfl, -⟩ := kdf_inj hx
          rcases usage_or_corrupt hkw hku with hu | hc
          · rcases usage_or_corrupt (Bytes.wellFormed_of_invariant _ _ hki') hku' with hu' | hc
            · obtain ⟨rfl, -⟩ := asmeUsage_inj (hu'.symm.trans hu)
              exact .inr ⟨k', rk, hrk, hmem'⟩
            · rw [hlab] at hc; exact .inl hc
          · rw [hlab] at hc; exact .inl hc
        · obtain ⟨S', e', K', -, -, hx, -⟩ := hrev.2.2.1 _ rfl
          exact absurd (kdf_inj hx).2 kdf_ne_pub
        · obtain ⟨K', -, hx⟩ := hrev.2.2.2.1 _ rfl
          rcases hx with hx | ⟨hx, -⟩
          · obtain ⟨rfl, hx2⟩ := kdf_inj hx
            obtain ⟨-, hx3⟩ := kdf_inj hx2
            exact absurd (kdf_inj hx3).2 kdf_ne_pub
          · exact absurd (kdf_inj hx).1 (fresh_ne_kdf hk.1)
        · obtain ⟨NH, g', hx, hg', -⟩ := hrev.2.2.2.2.1 _ rfl
          obtain ⟨-, rfl⟩ := kdf_inj hx
          exact absurd hg' not_fresh_kdf
      · simp only [List.cons.injEq] at hcd
        exact absurd hcd.2.1 kdf_ne_pub
    · have hc := hall.1
      rw [hlab] at hc
      exact .inl hc
  rcases corrupt_kdf hc with hkdf | hall
  · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨⟨c, d, hcd⟩, -⟩
    · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
      rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
      · exact absurd (hrev.1 _ rfl) not_fresh_kdf
      · obtain ⟨S', K', -, hx, -⟩ := hrev.2.1 _ rfl
        rw [(kdf_inj hx).2] at hgf; exact absurd hgf not_fresh_kdf
      · obtain ⟨S', e', K', -, -, hx, -⟩ := hrev.2.2.1 _ rfl
        rw [(kdf_inj hx).2] at hgf; exact absurd hgf max_not_fresh
      · obtain ⟨K', -, hx⟩ := hrev.2.2.2.1 _ rfl
        rcases hx with hx | ⟨hx, -⟩
        · rw [(kdf_inj hx).2] at hgf; exact absurd hgf not_fresh_kdf
        · rw [(kdf_inj hx).2] at hgf; exact absurd hgf max_not_fresh
      · obtain ⟨NH, g', hx, -, hmem⟩ := hrev.2.2.2.2.1 _ rfl
        obtain ⟨-, rfl⟩ := kdf_inj hx
        exact .inr (.inl ⟨_, k', rk, hrk, hmem⟩)
    · simp only [List.cons.injEq] at hcd
      rw [hcd.2.1] at hgf; exact absurd hgf max_not_fresh
  · rcases corrupt_kdf hall.1 with hkdf | hall2
    · rcases hkdf with ⟨k', X, t', hk'⟩ | ⟨-, A', hA', hsc⟩
      · obtain ⟨rk, hrk, -, hrev⟩ := act_inv hinv hk'
        rcases hrev.2.2.2.2.2 t' _ rfl with rfl | rfl | rfl | rfl | rfl
        · exact absurd (hrev.1 _ rfl) not_fresh_kdf
        · obtain ⟨S', K', -, hx, -⟩ := hrev.2.1 _ rfl
          exact absurd (kdf_inj hx).2.symm kdf_ne_pub
        · obtain ⟨S', e', K', -, -, hx, hf', -⟩ := hrev.2.2.1 _ rfl
          rw [← (kdf_inj hx).1] at hf'
          exact absurd hf' not_fresh_kdf
        · obtain ⟨K', hf', hx⟩ := hrev.2.2.2.1 _ rfl
          rcases hx with hx | ⟨hx, A', hmem, hA'⟩
          · exact absurd (kdf_inj hx).2.symm kdf_ne_pub
          · obtain rfl := huniq (hoSession_later (prefix_erase_le trP k') hA') hho
            exact .inr (.inr (.inl ⟨_, k', rk, hrk, hmem⟩))
        · obtain ⟨NH, g', hx, hg', -⟩ := hrev.2.2.2.2.1 _ rfl
          rw [← (kdf_inj hx).2] at hg'
          exact absurd hg' max_not_fresh
      · obtain rfl := huniq hA' hho
        obtain ⟨j', hj'⟩ := hsc
        exact .inr (.inr (.inl ⟨_, j', hj'⟩))
    · rcases kamf hall2.1 with h | ⟨k', hk'⟩
      · exact .inl (asmeR h)
      · exact .inr (.inr (.inr ⟨_, k', hk'⟩))

/-- **`injectiveagreement_gnb_ue_k_gnb`**, the mirror of `injectiveagreement_enb_ue_k_enb` (5GS to EPS): the
    UE's `handover_complete` under `K_gNB*` names the UE step that logged `Running` (its session is the
    gNB's, `hs_unique`), or `K_gNB*` is known (`gstar_core`). Two gNB commits of one `K_gNB*` need two
    `ho_req`s of one `K_gNB`, from two AMF steps (one `SndS` is received once, `rcvs_same`), whose `fr_req`s
    came from the session's one MME step (`mme_step_uniqueK`): one message was injected, into the gNB's
    channel, or as an `fr_req`, which reveals `K_ASME`. -/
theorem injectiveagreement_gnb_ue_k_gnb_proof : injectiveagreement_gnb_ue_k_gnb := by
  rintro tr h hlin - a b r i hi
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  have hl : LinearE es := (linear_build trace_disjoint es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  have hi0 := hi
  rw [hes_eq, actionAt_build trace_disjoint] at hi0
  obtain ⟨ri, hri, hmem⟩ := hi0
  obtain ⟨p, σ, hs, hst, hpos, rfl, rfl, rfl, rfl⟩ := commit_gnb hes hri hmem
  have Hon : ∀ X, LAction.user (Action.Honest X) ∈
      (gnb_rcv_ho_complete_snd_ho_notify.instAt σ hs p.length).actions →
      ActionAt trP.erase i (LAction.user (Action.Honest X)) := fun X hX => by
    rw [hes_eq, actionAt_build trace_disjoint]; exact ⟨_, hri, hX⟩
  have hHA := Hon σ.AMF_ID (by simp [Rule.instAt, mkInstance, gnb_rcv_ho_complete_snd_ho_notify])
  have hHM := Hon σ.MME_ID (by simp [Rule.instAt, mkInstance, gnb_rcv_ho_complete_snd_ho_notify])
  have hHg := Hon σ.gNB_ID (by simp [Rule.instAt, mkInstance, gnb_rcv_ho_complete_snd_ho_notify])
  have hHS := Hon σ.SUPI (by simp [Rule.instAt, mkInstance, gnb_rcv_ho_complete_snd_ho_notify])
  have hgf : isFresh σ.gNB_ID = true := hst.wf.1
  -- the gNB step's premises
  have hln : hs.length = 4 := by have := hst.checks.1; simpa [gnb_rcv_ho_complete_snd_ho_notify] using this
  obtain ⟨u0, u1, u2, u3, rfl⟩ : ∃ u0 u1 u2 u3, hs = [u0, u1, u2, u3] := by
    match hs, hln with | [u0, u1, u2, u3], _ => exact ⟨u0, u1, u2, u3, rfl⟩
  obtain ⟨-, hu0⟩ := hst.prem _ (List.getElem_mem (n := 0) (by simp [gnb_rcv_ho_complete_snd_ho_notify]))
  obtain ⟨-, hu2⟩ := hst.prem _ (List.getElem_mem (n := 2) (by simp [gnb_rcv_ho_complete_snd_ho_notify]))
  obtain ⟨-, hu3⟩ := hst.prem _ (List.getElem_mem (n := 3) (by simp [gnb_rcv_ho_complete_snd_ho_notify]))
  simp only [gnb_rcv_ho_complete_snd_ho_notify, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
    List.getElem_cons_succ, Prem.fact] at hu0 hu2 hu3
  have hu3' : es[u3]? = some (.st (.In (node "senc" [⟪pub "handover_complete"⟫, σ.K_gNB_star]))) := by
    rw [← esenc]; exact hu3
  -- the gNB's key and the MME step of its session
  obtain ⟨pE, σE, hsE, hstE, hKE, hgE, hNHE, hposE, rE, hrE, hlrE⟩ := st1gnb_prod hes hu0
  have hK : σ.K_gNB_star = KDF σ.NH σ.gNB_ID := by rw [hKE, hgE, hNHE]
  obtain ⟨pS, σS, hsS, hstS, hNHS, hAS, hMS, hSS0, uS0, huS0⟩ := hs_full hes hu2
  have hstS0 : (trP.erase.at? uS0 : Option (StE Fact)) = some ⟨LFact.user (Fact.St_1_MME σS.MME_ID σS.K_ASME
      σS.NAS_COUNT σS.SUPI σS.NH σS.NCC σS.eNB_UE_S1AP_ID)⟩ := by
    rw [hes_eq, at?_build_st trace_disjoint, huS0]; rfl
  obtain ⟨hokS, ⟨eS, hkuS⟩, hnhS, -⟩ := (stored_inv hinv hstS0 : asmeOk σS.K_ASME σS.MME_ID _ ∧ _ ∧ _ ∧ _)
  have hho : hoSession trP.erase (KDF (KDF σS.K_ASME (nh0 σS.K_ASME)) MAX) σ.AMF_ID := by
    refine ⟨u2, σ.MME_ID, σ.gNB_ID, σ.eNB_ID, σ.SUPI, ?_⟩
    rw [← hnhS, ← hNHS, hes_eq, at?_build_st trace_disjoint, hu2]; rfl
  have gRev : ((KDF (KDF (KDF σS.K_ASME (nh0 σS.K_ASME)) MAX) σ.gNB_ID).label trP).IsCorrupt trP.erase →
      ∃ (X data : Bytes) (k : Nat), ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
    intro hc
    rcases gstar_core hinv hes hl hes_eq hgf hokS hkuS hho hc with
      ⟨d, k, hk⟩ | ⟨d, k, hk⟩ | ⟨d, k, hk⟩ | ⟨d, k, hk⟩
    · exact ⟨_, d, k, hk, by rw [← hMS]; exact hHM⟩
    · exact ⟨_, d, k, hk, hHg⟩
    · exact ⟨_, d, k, hk, hHA⟩
    · exact ⟨_, d, k, hk, by rw [← hSS0]; exact hHS⟩
  have kRev : ((σS.K_ASME).label trP).IsCorrupt trP.erase →
      ∃ (X data : Bytes) (k : Nat), ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
        ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
    intro hc
    rw [asme_trP hokS] at hc
    rcases hc with ⟨j', hj'⟩ | ⟨j', hj'⟩
    · exact ⟨_, _, j', hj', by rw [← hMS]; exact hHM⟩
    · exact ⟨_, _, j', hj', by rw [← hMS]; exact hHM⟩
  by_cases hinj : ∃ (a2 b2 : Bytes) (i2 : Nat), ActionAt trP.erase i2 (LAction.user (Action.Commit a2 b2
      ⟪pub "gNB", pub "UE", ⟪pub "K_gNB_star", σ.K_gNB_star⟫⟫)) ∧ ¬i2 = i
  · refine .inr ?_
    obtain ⟨a2, b2, i2, hi2, hne⟩ := hinj
    rw [hes_eq, actionAt_build trace_disjoint] at hi2
    obtain ⟨ri2, hri2, hmem2⟩ := hi2
    obtain ⟨p', σ', hs', hst', -, rfl, -, -, hK'⟩ := commit_gnb hes hri2 hmem2
    have hln' : hs'.length = 4 := by
      have := hst'.checks.1; simpa [gnb_rcv_ho_complete_snd_ho_notify] using this
    obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ w0 w1 w2 w3, hs' = [w0, w1, w2, w3] := by
      match hs', hln' with | [w0, w1, w2, w3], _ => exact ⟨w0, w1, w2, w3, rfl⟩
    obtain ⟨-, hw0⟩ := hst'.prem _ (List.getElem_mem (n := 0) (by simp [gnb_rcv_ho_complete_snd_ho_notify]))
    simp only [gnb_rcv_ho_complete_snd_ho_notify, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hw0
    by_cases hh : u0 = w0
    · subst hh
      have hl1 : (gnb_rcv_ho_complete_snd_ho_notify.instAt σ [u0, u1, u2, u3] p.length).linear[0]? = some u0 := by
        simp [Rule.instAt, mkInstance, gnb_rcv_ho_complete_snd_ho_notify, Prem.isLinear]
      have hl2 : (gnb_rcv_ho_complete_snd_ho_notify.instAt σ' [u0, w1, w2, w3] p'.length).linear[0]? = some u0 := by
        simp [Rule.instAt, mkInstance, gnb_rcv_ho_complete_snd_ho_notify, Prem.isLinear]
      obtain ⟨h12, -⟩ := hl _ _ 0 0 _ _ _ hri hri2 hl1 hl2
      exact absurd h12.symm hne
    obtain ⟨pE', σE', hsE', hstE', hKE', hgE', hNHE', hposE', rE', hrE', hlrE'⟩ := st1gnb_prod hes hw0
    have hKK : KDF σE.NH σE.gNB_ID = KDF σE'.NH σE'.gNB_ID := by rw [← hKE, ← hKE', hK']
    obtain ⟨hNHEE, hgEE⟩ := kdf_inj hKK
    have hpE : pE.length ≠ pE'.length := fun h => hh (by rw [hposE, hposE', h])
    have hrr : rE ≠ rE' := by
      intro hr; subst hr
      obtain ⟨h, -⟩ := hl _ _ 0 0 _ _ _ hstE.event hstE'.event hlrE hlrE'
      simp only [gnb_rcv_ho_req_snd_ack] at h
      exact hpE (by omega)
    obtain ⟨ev1, ri1, s1, he1, hls1, hs1, hr1⟩ := rcvs_sec hes hrE
    obtain ⟨ev2, ri2', s2, he2, hls2, hs2, hr2⟩ := rcvs_sec hes hrE'
    refine (sec_src hes hs1).elim (fun ⟨sev1, sri1, x1, hse1, hlx1, hx1, hs1e⟩ => ?_)
      (fun ⟨⟨k0, hk0⟩, _⟩ => ⟨_, _, k0, by rw [hes_eq]; exact hk0, by rw [← hgE]; exact hHg⟩)
    refine (sec_src hes hs2).elim (fun ⟨sev2, sri2, x2, hse2, hlx2, hx2, hs2e⟩ => ?_)
      (fun ⟨⟨k0, hk0⟩, _⟩ => ⟨_, _, k0, by rw [hes_eq]; exact hk0, by rw [← hgEE, ← hgE]; exact hHg⟩)
    have hxx : x1 ≠ x2 := by
      intro hx; subst hx
      exact hrr (rcvs_same hl he1 hls1 hr1 he2 hls2 hr2 hse1 hlx1 hs1e hse2 hlx2 hs2e)
    obtain ⟨pM, σM, hsM, hstM, hNHM, hxM, f1, hf1, hlf1⟩ := hoReq_full hes hx1
    obtain ⟨pM', σM', hsM', hstM', hNHM', hxM', f2, hf2, hlf2⟩ := hoReq_full hes hx2
    have hpM : pM.length ≠ pM'.length := fun h => hxx (by rw [hxM, hxM', h])
    have hff : f1 ≠ f2 := by
      intro hf; subst hf
      obtain ⟨h, -⟩ := hl _ _ 0 0 _ _ _ hstM.event hstM'.event hlf1 hlf2
      simp only [amf_rcv_fr_req_snd_ho_req] at h
      exact hpM (by omega)
    -- the AMF steps' `K_ASME` is the session's
    have hKM1 : σM.K_ASME = σS.K_ASME := by
      have := (hNHM.symm.trans (hNHE.symm.trans hNHS))
      exact (kdf_inj (kdf_inj this).1).1
    have hKM2 : σM'.K_ASME = σS.K_ASME := by
      have := (hNHM'.symm.trans (hNHEE.symm.trans (hNHE.symm.trans hNHS)))
      exact (kdf_inj (kdf_inj this).1).1
    have kOf : ∀ {cid A' B' s' g' nas NH ncc : Bytes}, (∃ k1, ActionAt (build es) k1
        (LAction.K ⟪cid, A', B', ⟪pub "fr_req", σS.K_ASME, s', g', nas, NH, ncc⟫⟫ : LAction Action)) →
        ∃ (X data : Bytes) (k : Nat), ActionAt trP.erase k (LAction.user (Action.Rev X data)) ∧
          ActionAt trP.erase i (LAction.user (Action.Honest X)) := by
      rintro cid A' B' s' g' nas NH ncc ⟨k1, hk1⟩
      rw [← hes_eq] at hk1
      obtain ⟨hki, hkc⟩ := known_corrupt hinv hk1
      have hm := tuple_corrupt sig_known rfl hkc ⟪pub "fr_req", σS.K_ASME, s', g', nas, NH, ncc⟫ (by simp)
      have hmi := tuple_args_Invariant sig_known rfl hki ⟪pub "fr_req", σS.K_ASME, s', g', nas, NH, ncc⟫ (by simp)
      have hn := tuple_corrupt sig_known rfl hm σS.K_ASME (by simp)
      have hni := tuple_args_Invariant sig_known rfl hmi σS.K_ASME (by simp)
      rw [label_trP (Bytes.wellFormed_of_invariant _ _ hni)] at hn
      exact kRev hn
    obtain ⟨evf1, rif1, t1, hef1, hlt1, ht1, hrf1⟩ := rcvs_sec hes hf1
    obtain ⟨evf2, rif2, t2, hef2, hlt2, ht2, hrf2⟩ := rcvs_sec hes hf2
    rw [hKM1] at ht1
    rw [hKM2] at ht2
    refine (sec_src hes ht1).elim (fun ⟨sevf1, srif1, y1, hsef1, hly1, hy1, ht1e⟩ => ?_)
      (fun ⟨_, hk1⟩ => kOf hk1)
    refine (sec_src hes ht2).elim (fun ⟨sevf2, srif2, y2, hsef2, hly2, hy2, ht2e⟩ => ?_)
      (fun ⟨_, hk1⟩ => kOf hk1)
    obtain ⟨pY1, σY1, hsY1, hstY1, hKY1, hyY1⟩ := frreq_full2 hes hy1
    obtain ⟨pY2, σY2, hsY2, hstY2, hKY2, hyY2⟩ := frreq_full2 hes hy2
    have hpY := mme_step_uniqueK hes hl hstY1 hstY2 (hKY1.symm.trans hKY2)
    have hyy : y1 = y2 := by rw [hyY1, hyY2, hpY]
    subst hyy
    exact absurd (rcvs_same hl hef1 hlt1 hrf1 hef2 hlt2 hrf2 hsef1 hly1 ht1e hsef2 hly2 ht2e) hff
  · obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu3'
    have hK0 : ActionAt trP.erase p0.length
        (LAction.K (node "senc" [⟪pub "handover_complete"⟫, σ.K_gNB_star]) : LAction Action) := by
      rw [hes_eq, actionAt_build trace_disjoint]
      refine ⟨isendInst (node "senc" [⟪pub "handover_complete"⟫, σ.K_gNB_star]), ?_, by simp [isendInst]⟩
      rw [getElem?_of_prefix hp0 (by simp)]
      simp
    obtain ⟨rk, hrk, hmk⟩ := hK0
    have hkp : (node "senc" [⟪pub "handover_complete"⟫, σ.K_gNB_star]).Publishable (trP.prefix p0.length) :=
      Trace.eventInv_of_eventLoggedAt rk _ trP hinv hrk _ hmk
    rcases (senc_inv hkp).2 with ⟨-, hpk⟩ | ⟨-, hkpub⟩
    · obtain ⟨S', g', j, hj⟩ := hpk.2 rfl
      have hj' := actionAt_later (prefix_erase_le trP p0.length) hj
      rw [hes_eq] at hj'
      obtain ⟨pU, σU, hsU, hstU, hSU, hgU, hrU, u1U, hu1U⟩ := running_ue hes hj'
      rw [hK] at hrU
      obtain ⟨hNHU, hgU'⟩ := kdf_inj hrU
      rw [← hNHU] at hu1U
      obtain ⟨-, -, -, -, hSS⟩ := tuple5_inj (hs_unique hes hl hu2 hu1U)
      rw [← hes_eq, hSU, hgU, ← hSS, ← hgU'] at hj'
      exact .inl ⟨j, hj', hinj⟩
    · have hc : ((KDF (KDF (KDF σS.K_ASME (nh0 σS.K_ASME)) MAX) σ.gNB_ID).label trP).IsCorrupt trP.erase := by
        rw [← hnhS, ← hNHS, ← hK]
        have := corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (prefix_erase_le trP p0.length) hkpub.2)
        rwa [label_trP (Bytes.wellFormed_of_invariant _ _ hkpub.1)] at this
      exact .inr (gRev hc)

end eps_to_5gs_over_n26_handover
