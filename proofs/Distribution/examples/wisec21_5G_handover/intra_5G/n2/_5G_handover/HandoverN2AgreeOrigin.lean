/-
  Shared origin and linearity lemmas for the four injective-agreement proofs of
  `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy`:
  `injectiveagreement_ue_cn_k_amf`, `injectiveagreement_cn_ue_k_amf`,
  `injectiveagreement_ue_tran_k_gnb_star`, and `injectiveagreement_tran_ue_k_gnb_star`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2KeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

namespace KeyInv

section AgreeOrigin

variable {es : List (Entry Fact Action)}

theorem es_of_at {k : Nat} {f : LFact Fact}
    (h : ((build es).at? k : Option (StE Fact)) = some ⟨f⟩) : es[k]? = some (.st f) := by
  rw [at?_build_st trace_disjoint] at h
  cases hk : es[k]? with
  | none => simp [hk] at h
  | some e => cases e with
    | st f' => simp [hk, Entry.st?] at h; subst h; rfl
    | _ => simp [hk, Entry.st?] at h

theorem prem_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (k : Nat)
    (hk : k < (r.prems σ (freshVec pre.length r.nFresh)).length) :
    ∃ t, t < pre.length ∧ es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[k]).fact) := by
  have hln := hstep.checks.1
  have hk' : k < hs.length := by omega
  obtain ⟨hlt, hf⟩ := hstep.prem ((r.prems σ (freshVec pre.length r.nFresh))[k], hs[k])
    (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  exact ⟨hs[k], hlt, hf⟩

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action}
    (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- One linear-0 transition: some step consumes `u` at `linear[0]` and writes its `concs[0]` at `w = ev + 1`. -/
def LinStep0 (es : List (Entry Fact Action)) (u w : Nat) : Prop :=
  ∃ (ev : Nat) (ri : RuleInstance Action), es[ev]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ w = ev + 1

theorem linStep0_det (hl : LinearE es) {u w1 w2 : Nat}
    (h1 : LinStep0 es u w1) (h2 : LinStep0 es u w2) : w1 = w2 := by
  obtain ⟨ev1, ri1, hev1, hl1, rfl⟩ := h1
  obtain ⟨ev2, ri2, hev2, hl2, rfl⟩ := h2
  obtain ⟨heq, -⟩ := hl _ _ 0 0 u _ _ hev1 hev2 hl1 hl2
  omega

/-- Two-way closure: a `St_k_CN` linear chain. -/
theorem lin0_event_eq (hl : LinearE es) {ev1 ev2 u : Nat} {ri1 ri2 : RuleInstance Action}
    (he1 : es[ev1]? = some (.ev ri1)) (he2 : es[ev2]? = some (.ev ri2))
    (hl1 : ri1.linear[0]? = some u) (hl2 : ri2.linear[0]? = some u) : ev1 = ev2 :=
  (hl _ _ 0 0 u _ _ he1 he2 hl1 hl2).1

/-! ### PDU_Session argument constancy -/

theorem pdu_create_step (hes : ReachableE rules es) {a : Nat} {p q : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.CreatePDUSession p q))) :
    ∃ (pre : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat) (k : Nat)
      (_ : k < r.nFresh), StepAt rules es pre r σ hs ∧
      p = freshValue (pre.length + k) 32 ∧
      Action.CreatePDUSession p q ∈ r.actions σ (freshVec pre.length r.nFresh) ∧
      ∀ q', Action.CreatePDUSession p q' ∈ r.actions σ (freshVec pre.length r.nFresh) → q' = q := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · have hact' := hact
    simp only [init_UE, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, init_UE, σ, hs, 2, by decide, hstep, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [init_UE] using hq'
  · have hact' := hact
    simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, cn_fwd_ho_req_hkd_old_kamf, σ, hs, 0, by decide, hstep, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [cn_fwd_ho_req_hkd_old_kamf] using hq'
  · have hact' := hact
    simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, cn_fwd_ho_req_hkd_new_kamf, σ, hs, 0, by decide, hstep, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [cn_fwd_ho_req_hkd_new_kamf] using hq'

theorem pdu_created (hes : ReachableE rules es) {p c s x : Bytes} :
    ∀ t : Nat, es[t]? = some (.st (.user (Fact.PDU_Session p c s x))) →
      ∃ j, ActionAt (build es) j (LAction.user (Action.CreatePDUSession p ⟪c, s, x⟫)) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro ht
  obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [init_UE, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    exact ⟨_, act_of_step hstep (by simp [init_UE])⟩
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨t', hlt, hf'⟩ := prem_get hstep 3 (by simp [cn_fwd_ho_req_hkd_old_kamf])
      simp only [cn_fwd_ho_req_hkd_old_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ih t' (by omega) hf'
    · exact ⟨_, act_of_step hstep (by simp [cn_fwd_ho_req_hkd_old_kamf])⟩
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨t', hlt, hf'⟩ := prem_get hstep 4 (by simp [cn_fwd_ho_req_hkd_new_kamf])
      simp only [cn_fwd_ho_req_hkd_new_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ih t' (by omega) hf'
    · exact ⟨_, act_of_step hstep (by simp [cn_fwd_ho_req_hkd_new_kamf])⟩
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [tran_rcv_ho_req_snd_ack])
    simp only [tran_rcv_ho_req_snd_ack, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_snd_ho_cmd, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 1 (by simp [cn_snd_ho_cmd])
    simp only [cn_snd_ho_cmd, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify])
    simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [cn_rcv_registration_complete_snd_rrc_iai])
    simp only [cn_rcv_registration_complete_snd_rrc_iai, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_rcv_ue_context_release_complete, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [cn_rcv_ue_context_release_complete])
    simp only [cn_rcv_ue_context_release_complete, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [init_next_handover, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 5 (by simp [init_next_handover])
    simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'

theorem pdu_args_eq (hes : ReachableE rules es) {t1 t2 : Nat} {p c1 s1 x1 c2 s2 x2 : Bytes}
    (h1 : es[t1]? = some (.st (.user (Fact.PDU_Session p c1 s1 x1))))
    (h2 : es[t2]? = some (.st (.user (Fact.PDU_Session p c2 s2 x2)))) :
    c1 = c2 ∧ s1 = s2 ∧ x1 = x2 := by
  obtain ⟨j1, hj1⟩ := pdu_created hes t1 h1
  obtain ⟨j2, hj2⟩ := pdu_created hes t2 h2
  obtain ⟨pre, R, σ, hs, k, hk, hst, hp, -, hq⟩ := pdu_create_step hes hj1
  obtain ⟨pre', R', σ', hs', k', hk', hst', hp', hm', -⟩ := pdu_create_step hes hj2
  obtain ⟨hl, rfl, rfl⟩ := hst.fresh_unique rule_names_nodup hst' hk hk' (hp.symm.trans hp')
  have he1 := hst.event
  have he2 := hst'.event
  rw [← hl, he1] at he2
  simp only [Option.some.injEq, Entry.ev.injEq] at he2
  have hacts := congrArg RuleInstance.actions he2
  simp only [Rule.instAt, mkInstance] at hacts
  rw [← hl] at hm'
  have hmem : LAction.user (Action.CreatePDUSession p ⟪c2, s2, x2⟫) ∈
      (R.actions σ' (freshVec pre.length R.nFresh)).map LAction.user := List.mem_map_of_mem hm'
  rw [← hacts] at hmem
  obtain ⟨a, ha, he⟩ := List.mem_map.1 hmem
  simp only [LAction.user.injEq] at he
  subst he
  have hpair := (hq _ ha).symm
  have hinj := tuple_inj sig_known rfl (by simp) hpair
  simp only [List.cons.injEq, and_true] at hinj
  exact hinj

/-! ### Secure channel origin and linearity -/

theorem rcvs_sec (hes : ReachableE rules es) {r : Nat} {cid A B m : Bytes}
    (hu : es[r]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    ∃ (ev : Nat) (ri : RuleInstance Action) (s : Nat), es[ev]? = some (.ev ri) ∧ ri.linear[0]? = some s ∧
      es[s]? = some (.st (.user (Fact.Sec cid A B m))) ∧ r = ev + 1 := by
  obtain ⟨pre, r', σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [receive_secure, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [receive_secure] using this
  match hs, hln with
  | [u0], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.RcvS.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨pre.length + receive_secure.nFresh, _, u0, hstep.event,
        by simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear], hu0, rfl⟩

theorem sec_src (hes : ReachableE rules es) {s : Nat} {cid A B m : Bytes}
    (hs0 : es[s]? = some (.st (.user (Fact.Sec cid A B m)))) :
    (∃ (ev : Nat) (ri : RuleInstance Action) (x : Nat), es[ev]? = some (.ev ri) ∧ ri.linear[0]? = some x ∧
      es[x]? = some (.st (.user (Fact.SndS cid A B m))) ∧ s = ev + 1) ∨
    ((∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev A (pub "secureChannel")))) ∧
     (∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev B (pub "secureChannel")))) ∧
      ∃ k1, ActionAt (build es) k1 (LAction.K ⟪cid, A, B, m⟫ : LAction Action)) := by
  obtain ⟨pre, r', σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hs0
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [send_secure, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 1 := by have := hstep.checks.1; simpa [send_secure] using this
    match hs, hln with
    | [u0], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [send_secure]))
      simp only [send_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0
      match c, hc with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Fact.Sec.injEq] at hf
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
        exact .inl ⟨pre.length + send_secure.nFresh, _, u0, hstep.event,
          by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear], hu0, rfl⟩
  · simp only [secureChannel_compromised_in, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 1 := by have := hstep.checks.1; simpa [secureChannel_compromised_in] using this
    match hs, hln with
    | [u0], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [secureChannel_compromised_in]))
      simp only [secureChannel_compromised_in, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0
      match c, hc with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Fact.Sec.injEq] at hf
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
        obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu0
        refine .inr ⟨⟨_, act_of_step hstep (by simp [secureChannel_compromised_in])⟩,
          ⟨_, act_of_step hstep (by simp [secureChannel_compromised_in])⟩, p0.length, ?_⟩
        rw [actionAt_build trace_disjoint]
        refine ⟨isendInst ⟪σ.cid, σ.A, σ.B, σ.x⟫, ?_, by simp [isendInst]⟩
        rw [getElem?_of_prefix hp0 (by simp)]
        simp

theorem rcvs_origin (hes : ReachableE rules es) {r : Nat} {cid A B m : Bytes}
    (hu : es[r]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    (∃ x : Nat, es[x]? = some (.st (.user (Fact.SndS cid A B m)))) ∨
    ((∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev A (pub "secureChannel")))) ∧
     (∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev B (pub "secureChannel")))) ∧
      ∃ k1, ActionAt (build es) k1 (LAction.K ⟪cid, A, B, m⟫ : LAction Action)) := by
  obtain ⟨-, -, s, -, -, hs0, -⟩ := rcvs_sec hes hu
  rcases sec_src hes hs0 with ⟨-, -, x, -, -, hx, -⟩ | h
  · exact .inl ⟨x, hx⟩
  · exact .inr h

/-! ### Initial state origins (`St_1_UE`, `St_1_SRAN`, `St_2_SRAN`, `St_1_CN`) -/

theorem st1ue_origin (hes : ReachableE rules es) {u : Nat} {S guti K0 K Kamf Kg NH ncc R C H : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_UE S guti K0 K Kamf Kg NH ncc R C H)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat),
      StepAt rules es p r σ hs ∧ (r = init_UE ∨ r = init_next_handover) ∧
      K = freshValue (p.length + 0) 32 ∧ Kamf = KDF K S ∧ Kg = KDF Kamf MAX ∧
      NH = Kg ∧ ncc = pub "0" ∧ u = p.length + r.nFresh + 1 + 6 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [init_UE, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 6, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_UE.injEq] at hf
      obtain ⟨rfl, rfl, rfl, h4, h5, h6, h7, h8, rfl, rfl, rfl⟩ := hf
      refine ⟨pre, init_UE, σ, hs, hstep, .inl rfl, ?_, ?_, ?_, ?_, h8.symm, rfl⟩
      · rw [← h4]; exact freshVec_get _ _ 0 (by decide)
      · rw [← h5, ← h4]
      · rw [← h6, ← h5]
      · rw [← h7, ← h6]
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ => simp at hf
  · simp only [init_next_handover, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 6, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_UE.injEq] at hf
      obtain ⟨rfl, rfl, rfl, h4, h5, h6, h7, h8, rfl, rfl, rfl⟩ := hf
      refine ⟨pre, init_next_handover, σ, hs, hstep, .inr rfl, ?_, ?_, ?_, ?_, h8.symm, rfl⟩
      · rw [← h4]; exact freshVec_get _ _ 0 (by decide)
      · rw [← h5, ← h4]
      · rw [← h6, ← h5]
      · rw [← h7, ← h6]
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ => simp at hf

theorem st1sran_origin (hes : ReachableE rules es) {v : Nat} {SRAN Kg pdu TRAN : Bytes}
    (hv : es[v]? = some (.st (.user (Fact.St_1_SRAN SRAN Kg pdu TRAN)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat)
      (K S CN guti K0 HN : Bytes),
      StepAt rules es p r σ hs ∧ (r = init_UE ∨ r = init_next_handover) ∧
      K = freshValue (p.length + 0) 32 ∧ Kg = KDF (KDF K S) MAX ∧
      v = p.length + r.nFresh + 1 + 5 ∧
      es[p.length + r.nFresh + 1 + 4]? = some (.st (.user (Fact.PDU_Session pdu CN S SRAN))) ∧
      es[p.length + r.nFresh + 1 + 6]? =
        some (.st (.user (Fact.St_1_UE S guti K0 K (KDF K S) Kg Kg (pub "0") SRAN CN HN))) ∧
      es[p.length + r.nFresh + 1 + 7]? =
        some (.st (.user (Fact.St_1_CN CN K (KDF K S) SRAN TRAN pdu (KDF (KDF K S) Kg) (pub "0") HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hv
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [init_UE, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 5, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_SRAN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      have hc4 := hstep.conc 4 (by simp [init_UE])
      have hc6 := hstep.conc 6 (by simp [init_UE])
      have hc7 := hstep.conc 7 (by simp [init_UE])
      simp only [init_UE, List.getElem_cons_succ, List.getElem_cons_zero] at hc4 hc6 hc7
      exact ⟨pre, init_UE, σ, hs, (freshVec pre.length 3)[0], σ.SUPI, σ.CN_ID, (freshVec pre.length 3)[1],
        (freshVec pre.length 3)[0], σ.HN_ID, hstep, .inl rfl, freshVec_get _ _ 0 (by decide), rfl, rfl,
        hc4, hc6, hc7⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ => simp at hf
  · simp only [init_next_handover, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 5, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_SRAN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      have hc4 := hstep.conc 4 (by simp [init_next_handover])
      have hc6 := hstep.conc 6 (by simp [init_next_handover])
      have hc7 := hstep.conc 7 (by simp [init_next_handover])
      simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero] at hc4 hc6 hc7
      exact ⟨pre, init_next_handover, σ, hs, (freshVec pre.length 1)[0], σ.SUPI, σ.CN_ID, σ.«5G_GUTI»,
        σ.K_SEAF_initial, σ.HN_ID, hstep, .inr rfl, freshVec_get _ _ 0 (by decide), rfl, rfl,
        hc4, hc6, hc7⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ => simp at hf

theorem st2sran_origin (hes : ReachableE rules es) {u : Nat} {SRAN Kg TRAN pdu : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_2_SRAN SRAN Kg TRAN pdu)))) :
    ∃ (v : Nat), es[v]? = some (Entry.st (LFact.user (Fact.St_1_SRAN SRAN Kg pdu TRAN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [sran_snd_ho_req, List.mem_cons, Fact.St_2_SRAN.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  obtain ⟨v, -, hv⟩ := prem_get hstep 0 (by simp [sran_snd_ho_req])
  simp only [sran_snd_ho_req, List.getElem_cons_zero, Prem.fact] at hv
  exact ⟨v, hv⟩

theorem st1cn_origin (hes : ReachableE rules es) {v : Nat} {CN K Kamf SRAN TRAN pdu NH ncc HN : Bytes}
    (hv : es[v]? = some (.st (.user (Fact.St_1_CN CN K Kamf SRAN TRAN pdu NH ncc HN)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat)
      (S guti K0 : Bytes),
      StepAt rules es p r σ hs ∧
      ((r = init_UE ∧ pdu = freshValue (p.length + 2) 32) ∨
       (r = init_next_handover ∧ ∃ (u10 : Nat) (KamfO SRANO : Bytes) (ri : RuleInstance Action),
         es[p.length + init_next_handover.nFresh]? = some (.ev ri) ∧
         ri.linear[2]? = some u10 ∧
         es[u10]? = some (.st (.user (Fact.St_10_CN CN KamfO SRANO SRAN pdu HN))))) ∧
      K = freshValue (p.length + 0) 32 ∧ Kamf = KDF K S ∧ NH = KDF Kamf (KDF Kamf MAX) ∧
      ncc = pub "0" ∧ v = p.length + r.nFresh + 1 + 7 ∧
      es[p.length + r.nFresh + 1 + 4]? = some (.st (.user (Fact.PDU_Session pdu CN S SRAN))) ∧
      es[p.length + r.nFresh + 1 + 6]? =
        some (.st (.user (Fact.St_1_UE S guti K0 K Kamf (KDF Kamf MAX) (KDF Kamf MAX) (pub "0") SRAN CN HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hv
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [init_UE, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 7, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_CN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
      have hc4 := hstep.conc 4 (by simp [init_UE])
      have hc6 := hstep.conc 6 (by simp [init_UE])
      simp only [init_UE, List.getElem_cons_succ, List.getElem_cons_zero] at hc4 hc6
      exact ⟨pre, init_UE, σ, hs, σ.SUPI, (freshVec pre.length 3)[1], (freshVec pre.length 3)[0],
        hstep, .inl ⟨rfl, freshVec_get _ _ 2 (by decide)⟩, freshVec_get _ _ 0 (by decide), rfl, rfl, rfl, rfl,
        hc4, hc6⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp at hf
  · simp only [init_next_handover, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 7, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_CN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
      have hln : hs.length = 6 := by have := hstep.checks.1; simpa [init_next_handover] using this
      match hs, hln with
      | [u0, u1, u2, u3, u4, u5], _ =>
        obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [init_next_handover]))
        simp only [init_next_handover, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu2
        have hc4 := hstep.conc 4 (by simp [init_next_handover])
        have hc6 := hstep.conc 6 (by simp [init_next_handover])
        simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero] at hc4 hc6
        exact ⟨pre, init_next_handover, σ, [u0, u1, u2, u3, u4, u5], σ.SUPI, σ.«5G_GUTI», σ.K_SEAF_initial,
          hstep, .inr ⟨rfl, u2, σ.K_AMF_OLD, σ.SRAN_ID, _, hstep.event,
            by simp [Rule.instAt, mkInstance, init_next_handover, Prem.isLinear], hu2⟩,
          freshVec_get _ _ 0 (by decide), rfl, rfl, rfl, rfl, hc4, hc6⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp at hf

/-! ### CN linear state chain (`St_2_CN` through `St_10_CN`) -/

theorem st2cn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks SRAN TRAN NASC pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_2_CN CN K Kamf Ks SRAN TRAN NASC pduS pduT NH ncc HN)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat)
      (u1 updu : Nat) (ri : RuleInstance Action) (Kamf0 NH0 ncc0 S : Bytes),
      StepAt rules es p r σ hs ∧
      u = p.length + r.nFresh + 1 + 0 ∧
      es[p.length + r.nFresh]? = some (.ev ri) ∧
      ri.linear[0]? = some u1 ∧
      es[u1]? = some (.st (.user (Fact.St_1_CN CN K Kamf0 SRAN TRAN pduS NH0 ncc0 HN))) ∧
      es[updu]? = some (.st (.user (Fact.PDU_Session pduS CN S SRAN))) ∧
      pduT = freshValue (p.length + 0) 32 ∧
      ActionAt (build es) (p.length + r.nFresh)
        (LAction.user (Action.Running CN S ⟪pub "UE", pub "CN", ⟪pub "K_AMF", Kamf⟫⟫)) ∧
      ((r = cn_fwd_ho_req_hkd_old_kamf ∧ NASC = ⟪pub "NASC", pub "0"⟫ ∧
        Kamf = Kamf0 ∧ Ks = KDF (KDF Kamf0 NH0) TRAN) ∨
       (r = cn_fwd_ho_req_hkd_new_kamf ∧ NASC = ⟪pub "NASC", pub "1"⟫ ∧
        Kamf = KDF Kamf0 K01 ∧ Ks = KDF (KDF (KDF Kamf0 K01) MAX) TRAN)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_2_CN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
      have hln : hs.length = 6 := by have := hstep.checks.1; simpa [cn_fwd_ho_req_hkd_old_kamf] using this
      match hs, hln with
      | [u0, u1, u2, u3, u4, u5], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_fwd_ho_req_hkd_old_kamf]))
        obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [cn_fwd_ho_req_hkd_old_kamf]))
        simp only [cn_fwd_ho_req_hkd_old_kamf, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu0 hu3
        exact ⟨pre, cn_fwd_ho_req_hkd_old_kamf, σ, [u0, u1, u2, u3, u4, u5], u0, u3, _, σ.K_AMF, σ.NH, σ.NCC, σ.SUPI,
          hstep, rfl, hstep.event,
          by simp [Rule.instAt, mkInstance, cn_fwd_ho_req_hkd_old_kamf, Prem.isLinear],
          hu0, hu3, freshVec_get _ _ 0 (by decide),
          act_of_step hstep (by simp [cn_fwd_ho_req_hkd_old_kamf]), .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp at hf
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_2_CN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
      have hln : hs.length = 7 := by have := hstep.checks.1; simpa [cn_fwd_ho_req_hkd_new_kamf] using this
      match hs, hln with
      | [u0, u1, u2, u3, u4, u5, u6], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_fwd_ho_req_hkd_new_kamf]))
        obtain ⟨-, hu4⟩ := hstep.prem _ (List.getElem_mem (n := 4) (by simp [cn_fwd_ho_req_hkd_new_kamf]))
        simp only [cn_fwd_ho_req_hkd_new_kamf, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu0 hu4
        exact ⟨pre, cn_fwd_ho_req_hkd_new_kamf, σ, [u0, u1, u2, u3, u4, u5, u6], u0, u4, _, σ.K_AMF, σ.NH, σ.NCC, σ.SUPI,
          hstep, rfl, hstep.event,
          by simp [Rule.instAt, mkInstance, cn_fwd_ho_req_hkd_new_kamf, Prem.isLinear],
          hu0, hu4, freshVec_get _ _ 0 (by decide),
          act_of_step hstep (by simp [cn_fwd_ho_req_hkd_new_kamf]), .inr ⟨rfl, rfl, rfl, rfl⟩⟩
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp at hf

theorem st3cn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks SRAN TRAN T2STC NASC pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_3_CN CN K Kamf Ks SRAN TRAN T2STC NASC pduS pduT NH ncc HN)))) :
    ∃ (u2 ur : Nat) (cid : Bytes), LinStep0 es u2 u ∧
      es[u2]? = some (.st (.user (Fact.St_2_CN CN K Kamf Ks SRAN TRAN NASC pduS pduT NH ncc HN))) ∧
      es[ur]? = some (.st (.user (Fact.RcvS cid TRAN CN ⟪pub "ho_req_ack", ncc, NASC, T2STC, pduS⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_rcv_ho_req_ack, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_3_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [cn_rcv_ho_req_ack] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_rcv_ho_req_ack]))
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [cn_rcv_ho_req_ack]))
      simp only [cn_rcv_ho_req_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
        List.getElem_cons_zero, Prem.fact] at hu0 hu2
      exact ⟨u0, u2, σ.cid_N2, ⟨pre.length + cn_rcv_ho_req_ack.nFresh, _, hstep.event,
        by simp [Rule.instAt, mkInstance, cn_rcv_ho_req_ack, Prem.isLinear], rfl⟩, hu0, hu2⟩

theorem st4cn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_4_CN CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ (u3 : Nat) (T2STC NASC : Bytes), LinStep0 es u3 u ∧
      es[u3]? = some (.st (.user (Fact.St_3_CN CN K Kamf Ks SRAN TRAN T2STC NASC pduS pduT NH ncc HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_snd_ho_cmd, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_4_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [cn_snd_ho_cmd] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_snd_ho_cmd]))
      simp only [cn_snd_ho_cmd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0
      exact ⟨u0, ⟪pub "TRAN", σ.TRAN_ID⟫, ⟪pub "NASC", σ.K_AMF_change_flag⟫,
        ⟨pre.length + cn_snd_ho_cmd.nFresh, _, hstep.event,
          by simp [Rule.instAt, mkInstance, cn_snd_ho_cmd, Prem.isLinear], rfl⟩, hu0⟩
  | 1, _ | 2, _ => simp at hf

theorem st5cn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_5_CN CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ u4, LinStep0 es u4 u ∧
      es[u4]? = some (.st (.user (Fact.St_4_CN CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_5_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 4 := by
      have := hstep.checks.1
      simpa [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0)
        (by simp [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer]))
      simp only [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, List.zip_cons_cons,
        List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0
      exact ⟨u0, ⟨pre.length + cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer.nFresh, _,
        hstep.event, by simp [Rule.instAt, mkInstance,
          cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, Prem.isLinear], rfl⟩, hu0⟩
  | 1, _ => simp at hf

theorem st6cn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_6_CN CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ u5, LinStep0 es u5 u ∧
      es[u5]? = some (.st (.user (Fact.St_5_CN CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_rcv_ho_notify, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_6_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [cn_rcv_ho_notify] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_rcv_ho_notify]))
      simp only [cn_rcv_ho_notify, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0
      exact ⟨u0, ⟨pre.length + cn_rcv_ho_notify.nFresh, _, hstep.event,
        by simp [Rule.instAt, mkInstance, cn_rcv_ho_notify, Prem.isLinear], rfl⟩, hu0⟩

theorem st6acn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_6a_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ u6, LinStep0 es u6 u ∧
      es[u6]? = some (.st (.user (Fact.St_6_CN CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_snd_identity_req_suci, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_6a_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [cn_snd_identity_req_suci] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_snd_identity_req_suci]))
      simp only [cn_snd_identity_req_suci, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu0
      exact ⟨u0, ⟨pre.length + cn_snd_identity_req_suci.nFresh, _, hstep.event,
        by simp [Rule.instAt, mkInstance, cn_snd_identity_req_suci, Prem.isLinear], rfl⟩, hu0⟩

theorem st6bcn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_6b_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ u6a, LinStep0 es u6a u ∧
      es[u6a]? = some (.st (.user (Fact.St_6a_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_rcv_identity_rsp_suci_snd_identity_req_pei, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_6b_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 2 := by
      have := hstep.checks.1; simpa [cn_rcv_identity_rsp_suci_snd_identity_req_pei] using this
    match hs, hln with
    | [u0, u1], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_rcv_identity_rsp_suci_snd_identity_req_pei]))
      simp only [cn_rcv_identity_rsp_suci_snd_identity_req_pei, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, Prem.fact] at hu0
      exact ⟨u0, ⟨pre.length + cn_rcv_identity_rsp_suci_snd_identity_req_pei.nFresh, _, hstep.event,
        by simp [Rule.instAt, mkInstance, cn_rcv_identity_rsp_suci_snd_identity_req_pei, Prem.isLinear], rfl⟩, hu0⟩

theorem st7cn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_7_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ u6, es[u6]? = some (.st (.user (Fact.St_6_CN CN K Kamf Ks SRAN TRAN pduS pduT NH ncc HN))) ∧
      (LinStep0 es u6 u ∨
       ∃ u6a u6b, LinStep0 es u6 u6a ∧ LinStep0 es u6a u6b ∧ LinStep0 es u6b u ∧
         es[u6a]? = some (.st (.user (Fact.St_6a_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN)))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [cn_rcv_registration_req_snd_registration_accept, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_7_CN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
      have hln : hs.length = 3 := by
        have := hstep.checks.1; simpa [cn_rcv_registration_req_snd_registration_accept] using this
      match hs, hln with
      | [u0, u1, u2], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_rcv_registration_req_snd_registration_accept]))
        simp only [cn_rcv_registration_req_snd_registration_accept, List.zip_cons_cons, List.zip_nil_right,
          List.getElem_cons_zero, Prem.fact] at hu0
        exact ⟨u0, hu0, .inl ⟨pre.length + cn_rcv_registration_req_snd_registration_accept.nFresh, _, hstep.event,
          by simp [Rule.instAt, mkInstance, cn_rcv_registration_req_snd_registration_accept, Prem.isLinear], rfl⟩⟩
  · simp only [cn_rcv_identity_rsp_pei_snd_registration_accept, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_7_CN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
      have hln : hs.length = 2 := by
        have := hstep.checks.1; simpa [cn_rcv_identity_rsp_pei_snd_registration_accept] using this
      match hs, hln with
      | [u0, u1], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_rcv_identity_rsp_pei_snd_registration_accept]))
        simp only [cn_rcv_identity_rsp_pei_snd_registration_accept, List.zip_cons_cons, List.zip_nil_right,
          List.getElem_cons_zero, Prem.fact] at hu0
        obtain ⟨u6a, h6ab, hu6a⟩ := st6bcn_origin hes hu0
        obtain ⟨u6, h66a, hu6⟩ := st6acn_origin hes hu6a
        exact ⟨u6, hu6, .inr ⟨u6a, u0, h66a, h6ab,
          ⟨pre.length + cn_rcv_identity_rsp_pei_snd_registration_accept.nFresh, _, hstep.event,
            by simp [Rule.instAt, mkInstance, cn_rcv_identity_rsp_pei_snd_registration_accept, Prem.isLinear], rfl⟩,
          hu6a⟩⟩

theorem st8cn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_8_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ u7, LinStep0 es u7 u ∧
      es[u7]? = some (.st (.user (Fact.St_7_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_rcv_registration_complete_snd_rrc_iai, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_8_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 4 := by
      have := hstep.checks.1; simpa [cn_rcv_registration_complete_snd_rrc_iai] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_rcv_registration_complete_snd_rrc_iai]))
      simp only [cn_rcv_registration_complete_snd_rrc_iai, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, Prem.fact] at hu0
      exact ⟨u0, ⟨pre.length + cn_rcv_registration_complete_snd_rrc_iai.nFresh, _, hstep.event,
        by simp [Rule.instAt, mkInstance, cn_rcv_registration_complete_snd_rrc_iai, Prem.isLinear], rfl⟩, hu0⟩
  | 1, _ | 2, _ => simp at hf

theorem st9cn_origin (hes : ReachableE rules es) {u : Nat} {CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_9_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ u8, LinStep0 es u8 u ∧
      es[u8]? = some (.st (.user (Fact.St_8_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_snd_ue_context_release_cmd, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_9_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [cn_snd_ue_context_release_cmd] using this
    match hs, hln with
    | [u0, u1], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_snd_ue_context_release_cmd]))
      simp only [cn_snd_ue_context_release_cmd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hu0
      exact ⟨u0, ⟨pre.length + cn_snd_ue_context_release_cmd.nFresh, _, hstep.event,
        by simp [Rule.instAt, mkInstance, cn_snd_ue_context_release_cmd, Prem.isLinear], rfl⟩, hu0⟩
  | 1, _ => simp at hf

theorem st10cn_origin (hes : ReachableE rules es) {u : Nat} {CN Kamf SRAN TRAN pduT HN : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_10_CN CN Kamf SRAN TRAN pduT HN)))) :
    ∃ (u9 : Nat) (K Ks guti pduS NH ncc : Bytes), LinStep0 es u9 u ∧
      es[u9]? = some (.st (.user (Fact.St_9_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [cn_rcv_ue_context_release_complete, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_10_CN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 4 := by
      have := hstep.checks.1; simpa [cn_rcv_ue_context_release_complete] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_rcv_ue_context_release_complete]))
      simp only [cn_rcv_ue_context_release_complete, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, Prem.fact] at hu0
      exact ⟨u0, σ.K_SEAF, σ.K_gNB_star, σ.«5G_GUTI», σ.PDU_SESSION_ID_SRAN, σ.NH, σ.NCC,
        ⟨pre.length + cn_rcv_ue_context_release_complete.nFresh, _, hstep.event,
          by simp [Rule.instAt, mkInstance, cn_rcv_ue_context_release_complete, Prem.isLinear], rfl⟩, hu0⟩
  | 1, _ => simp at hf

/-- A `St_2_CN` uniquely determines any `St_7_CN` reached from it along the linear CN chain. -/
def Chain27 (es : List (Entry Fact Action)) (u2 u7 : Nat) : Prop :=
  ∃ u3 u4 u5 u6, LinStep0 es u2 u3 ∧ LinStep0 es u3 u4 ∧ LinStep0 es u4 u5 ∧ LinStep0 es u5 u6 ∧
    (LinStep0 es u6 u7 ∨
     ∃ u6a u6b CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN,
       LinStep0 es u6 u6a ∧ LinStep0 es u6a u6b ∧ LinStep0 es u6b u7 ∧
       es[u6a]? = some (.st (.user (Fact.St_6a_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN))))

theorem st7cn_chain27 (hes : ReachableE rules es) {u7 : Nat}
    {CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN : Bytes}
    (hu7 : es[u7]? = some (.st (.user (Fact.St_7_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN)))) :
    ∃ (u2 : Nat) (NASC : Bytes), Chain27 es u2 u7 ∧
      es[u2]? = some (.st (.user (Fact.St_2_CN CN K Kamf Ks SRAN TRAN NASC pduS pduT NH ncc HN))) := by
  obtain ⟨u6, hu6, h67⟩ := st7cn_origin hes hu7
  obtain ⟨u5, h56, hu5⟩ := st6cn_origin hes hu6
  obtain ⟨u4, h45, hu4⟩ := st5cn_origin hes hu5
  obtain ⟨u3, T2STC, NASC, h34, hu3⟩ := st4cn_origin hes hu4
  obtain ⟨u2, -, -, h23, hu2, -⟩ := st3cn_origin hes hu3
  refine ⟨u2, NASC, ⟨u3, u4, u5, u6, h23, h34, h45, h56, ?_⟩, hu2⟩
  rcases h67 with h | ⟨u6a, u6b, h1, h2, h3, hu6a⟩
  · exact .inl h
  · exact .inr ⟨u6a, u6b, CN, K, Kamf, Ks, guti, SRAN, TRAN, pduS, pduT, NH, ncc, HN, h1, h2, h3, hu6a⟩

theorem chain27_det (hl : LinearE es) {u2 u7 u7' : Nat}
    {CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN : Bytes}
    {CN' K' Kamf' Ks' guti' SRAN' TRAN' pduS' pduT' NH' ncc' HN' : Bytes}
    (hu7 : es[u7]? = some (.st (.user (Fact.St_7_CN CN K Kamf Ks guti SRAN TRAN pduS pduT NH ncc HN))))
    (hu7' : es[u7']? = some (.st (.user (Fact.St_7_CN CN' K' Kamf' Ks' guti' SRAN' TRAN' pduS' pduT' NH' ncc' HN'))))
    (hc1 : Chain27 es u2 u7) (hc2 : Chain27 es u2 u7') : u7 = u7' := by
  obtain ⟨u3, u4, u5, u6, h23, h34, h45, h56, h67⟩ := hc1
  obtain ⟨u3', u4', u5', u6', h23', h34', h45', h56', h67'⟩ := hc2
  obtain rfl := linStep0_det hl h23 h23'
  obtain rfl := linStep0_det hl h34 h34'
  obtain rfl := linStep0_det hl h45 h45'
  obtain rfl := linStep0_det hl h56 h56'
  rcases h67 with h1 | ⟨u6a, u6b, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, hu6a⟩
  · rcases h67' with h1' | ⟨u6a', _, _, _, _, _, _, _, _, _, _, _, _, _, h1', -, -, hu6a'⟩
    · exact linStep0_det hl h1 h1'
    · have heq := linStep0_det hl h1 h1'
      subst heq; rw [hu7] at hu6a'; cases hu6a'
  · rcases h67' with h1' | ⟨u6a', u6b', _, _, _, _, _, _, _, _, _, _, _, _, h1', h2', h3', -⟩
    · have heq := linStep0_det hl h1 h1'
      subst heq; rw [hu7'] at hu6a; cases hu6a
    · obtain rfl := linStep0_det hl h1 h1'
      obtain rfl := linStep0_det hl h2 h2'
      exact linStep0_det hl h3 h3'

/-- A `St_10_CN` traces back to `St_2_CN` (whose `pduT` is `fr[0]` of `cn_fwd_ho_req_hkd_*`),
    uniquely determined by `pduT`. -/
theorem st10cn_unique_of_pdu (hes : ReachableE rules es) (hl : LinearE es) {u10 u10' : Nat}
    {CN Kamf SRAN TRAN pduT HN CN' Kamf' SRAN' TRAN' HN' : Bytes}
    (h1 : es[u10]? = some (.st (.user (Fact.St_10_CN CN Kamf SRAN TRAN pduT HN))))
    (h2 : es[u10']? = some (.st (.user (Fact.St_10_CN CN' Kamf' SRAN' TRAN' pduT HN')))) :
    u10 = u10' := by
  obtain ⟨u9, _, _, _, _, _, _, h910, hu9⟩ := st10cn_origin hes h1
  obtain ⟨u8, h89, hu8⟩ := st9cn_origin hes hu9
  obtain ⟨u7, h78, hu7⟩ := st8cn_origin hes hu8
  obtain ⟨u2, _, hc1, hu2⟩ := st7cn_chain27 hes hu7
  obtain ⟨p1, r1, σ1, hs1, _, _, _, _, _, _, _, hst1, hu2_eq, _, _, _, _, hpdu1, _, hmode1⟩ := st2cn_origin hes hu2
  obtain ⟨u9', _, _, _, _, _, _, h910', hu9'⟩ := st10cn_origin hes h2
  obtain ⟨u8', h89', hu8'⟩ := st9cn_origin hes hu9'
  obtain ⟨u7', h78', hu7'⟩ := st8cn_origin hes hu8'
  obtain ⟨u2', _, hc2, hu2'⟩ := st7cn_chain27 hes hu7'
  obtain ⟨p2, r2, σ2, hs2, _, _, _, _, _, _, _, hst2, hu2'_eq, _, _, _, _, hpdu2, _, hmode2⟩ := st2cn_origin hes hu2'
  have hk1 : 0 < r1.nFresh := by rcases hmode1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hk2 : 0 < r2.nFresh := by rcases hmode2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨hpl, rfl, -⟩ := hst1.fresh_unique rule_names_nodup hst2 hk1 hk2 (hpdu1.symm.trans hpdu2)
  have hu2_same : u2 = u2' := by rw [hu2_eq, hu2'_eq, hpl]
  subst hu2_same
  have hu7_same := chain27_det hl hu7 hu7' hc1 hc2
  subst hu7_same
  obtain rfl := linStep0_det hl h78 h78'
  obtain rfl := linStep0_det hl h89 h89'
  exact linStep0_det hl h910 h910'

/-- Any `St_1_SRAN` and `St_1_CN` with the same `pdu` were produced by the exact same
    `init_UE` or `init_next_handover` step. -/
theorem st1sran_st1cn_same_step (hes : ReachableE rules es) (hl : LinearE es) {v_sran v_cn : Nat}
    {SRAN Kg pdu TRAN CN K_c Kamf_c SRAN_c TRAN_c NH_c ncc_c HN_c : Bytes}
    (hsran : es[v_sran]? = some (.st (.user (Fact.St_1_SRAN SRAN Kg pdu TRAN))))
    (hcn : es[v_cn]? = some (.st (.user (Fact.St_1_CN CN K_c Kamf_c SRAN_c TRAN_c pdu NH_c ncc_c HN_c)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat),
      StepAt rules es p r σ hs ∧ (r = init_UE ∨ r = init_next_handover) ∧
      v_sran = p.length + r.nFresh + 1 + 5 ∧ v_cn = p.length + r.nFresh + 1 + 7 := by
  obtain ⟨p1, r1, σ1, hs1, K1, S1, CN1, guti1, K01, HN1, hst1, hr1, hK1, -, hv1, -, -, hcn1⟩ :=
    st1sran_origin hes hsran
  obtain ⟨p1', r1', σ1', hs1', _, _, _, hst1', hsrc1, hK1', -, -, -, hcn1_eq, -, -⟩ := st1cn_origin hes hcn1
  obtain ⟨p2, r2, σ2, hs2, _, _, _, hst2, hsrc2, -, -, -, -, hv2, -, -⟩ := st1cn_origin hes hcn
  have hn1 : 0 < r1.nFresh := by rcases hr1 with rfl | rfl <;> decide
  have hn1' : 0 < r1'.nFresh := by rcases hsrc1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨h1l, h1r, -⟩ := hst1'.fresh_unique rule_names_nodup hst1 hn1' hn1 (hK1'.symm.trans hK1)
  have h1_eq : p1'.length = p1.length ∧ r1' = r1 := ⟨h1l, h1r⟩
  -- Now compare `hsrc1` and `hsrc2` (which both explain how `pdu` entered `St_1_CN`)
  have h12 : p1'.length = p2.length ∧ r1' = r2 := by
    rcases hsrc1 with ⟨rfl, hp1⟩ | ⟨rfl, u10, _, _, ri1, hev1, hl1, hu10⟩
    · rcases hsrc2 with ⟨rfl, hp2⟩ | ⟨rfl, u10', _, _, _, -, -, hu10'⟩
      · obtain ⟨hl', -, -⟩ := hst1'.fresh_unique rule_names_nodup hst2 (by decide) (by decide) (hp1.symm.trans hp2)
        exact ⟨hl', rfl⟩
      · obtain ⟨u9', _, _, _, _, _, _, _, hu9'⟩ := st10cn_origin hes hu10'
        obtain ⟨u8', _, hu8'⟩ := st9cn_origin hes hu9'
        obtain ⟨u7', _, hu7'⟩ := st8cn_origin hes hu8'
        obtain ⟨u2', _, _, hu2'⟩ := st7cn_chain27 hes hu7'
        obtain ⟨p_f, r_f, _, _, _, _, _, _, _, _, _, hst_f, -, -, -, -, -, hp_f, -, hmf⟩ := st2cn_origin hes hu2'
        have hkf : 0 < r_f.nFresh := by rcases hmf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        have hne : init_UE.name ≠ r_f.name := by rcases hmf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        exact absurd (hp1.symm.trans hp_f) (hst1'.fresh_ne rule_names_nodup hst_f (by decide) hkf hne)
    · rcases hsrc2 with ⟨rfl, hp2⟩ | ⟨rfl, u10', _, _, ri2, hev2, hl2, hu10'⟩
      · obtain ⟨u9, _, _, _, _, _, _, _, hu9⟩ := st10cn_origin hes hu10
        obtain ⟨u8, _, hu8⟩ := st9cn_origin hes hu9
        obtain ⟨u7, _, hu7⟩ := st8cn_origin hes hu8
        obtain ⟨u2, _, _, hu2⟩ := st7cn_chain27 hes hu7
        obtain ⟨p_f, r_f, _, _, _, _, _, _, _, _, _, hst_f, -, -, -, -, -, hp_f, -, hmf⟩ := st2cn_origin hes hu2
        have hkf : 0 < r_f.nFresh := by rcases hmf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        have hne : init_UE.name ≠ r_f.name := by rcases hmf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
        exact absurd (hp2.symm.trans hp_f) (hst2.fresh_ne rule_names_nodup hst_f (by decide) hkf hne)
      · have hu10_eq := st10cn_unique_of_pdu hes hl hu10 hu10'
        subst hu10_eq
        obtain ⟨hev_eq, -⟩ := hl _ _ 2 2 u10 _ _ hev1 hev2 hl1 hl2
        exact ⟨by omega, rfl⟩
  exact ⟨p1, r1, σ1, hs1, hst1, hr1, hv1, by
    rw [hv2, ← h12.1, ← h12.2, h1_eq.1, h1_eq.2]⟩

/-! ### Protocol message and commit/running origins -/

theorem ho_cmd_snd_origin (hes : ReachableE rules es) {x : Nat} {cid C SRAN ncc flag t2stc pduS : Bytes}
    (hx : es[x]? = some (.st (.user (Fact.SndS cid C SRAN ⟪pub "ho_cmd", ncc, ⟪pub "NASC", flag⟫, t2stc, pduS⟫)))) :
    ∃ (u3 updu : Nat) (K Kamf Ks TRAN pduT NH HN S : Bytes),
      es[u3]? = some (.st (.user (Fact.St_3_CN C K Kamf Ks SRAN TRAN t2stc ⟪pub "NASC", flag⟫ pduS pduT NH ncc HN))) ∧
      es[updu]? = some (.st (.user (Fact.PDU_Session pduS C S SRAN))) ∧
      t2stc = ⟪pub "TRAN", TRAN⟫ := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [sran_snd_ho_req, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_snd_ho_cmd, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, hmsg⟩ := hm
    have hinj := tuple_inj sig_known rfl (by simp) hmsg
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨-, rfl, hN, rfl, rfl⟩ := hinj
    obtain ⟨-, rfl⟩ := pair_inj' hN
    obtain ⟨u0, -, hu0⟩ := prem_get hstep 0 (by simp [cn_snd_ho_cmd])
    obtain ⟨u1, -, hu1⟩ := prem_get hstep 1 (by simp [cn_snd_ho_cmd])
    simp only [cn_snd_ho_cmd, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu0 hu1
    exact ⟨u0, u1, σ.K_SEAF, σ.K_AMF, σ.K_gNB_star, σ.TRAN_ID, σ.PDU_SESSION_ID_TRAN, σ.NH, σ.HN_ID, σ.SUPI,
      hu0, hu1, rfl⟩
  · simp only [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer.msgOutCN, tuple] using hm.2.2.2)).elim
  · simp only [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [tran_fwd_registration_req, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_rcv_registration_complete_snd_rrc_iai.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [cn_snd_ue_context_release_cmd, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_snd_ue_context_release_cmd.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [sran_rcv_ue_context_release_cmd_snd_complete, List.mem_cons, Fact.SndS.injEq, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [sran_rcv_ue_context_release_cmd_snd_complete.msgOut, tuple] using hm.2.2.2)).elim

theorem ho_req_ack_snd_origin (hes : ReachableE rules es) {x : Nat} {cid TRAN CN ncc NASC t2stc pduS : Bytes}
    (hx : es[x]? = some (.st (.user (Fact.SndS cid TRAN CN ⟪pub "ho_req_ack", ncc, NASC, t2stc, pduS⟫)))) :
    ∃ (updu ur : Nat) (NH S SRAN s2ttc : Bytes) (j : Nat),
      es[updu]? = some (.st (.user (Fact.PDU_Session pduS CN S SRAN))) ∧
      es[ur]? = some (.st (.user (Fact.RcvS cid CN TRAN ⟪pub "ho_req", NH, ncc, NASC, s2ttc, pduS⟫))) ∧
      ActionAt (build es) j (LAction.user (Action.Running TRAN S ⟪pub "UE", pub "TRAN", ⟪pub "K_gNB_star", KDF NH TRAN⟫⟫)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [sran_snd_ho_req, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, hmsg⟩ := hm
    have hinj := tuple_inj sig_known rfl (by simp) hmsg
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hinj
    obtain ⟨u0, -, hu0⟩ := prem_get hstep 0 (by simp [tran_rcv_ho_req_snd_ack])
    obtain ⟨u2, -, hu2⟩ := prem_get hstep 2 (by simp [tran_rcv_ho_req_snd_ack])
    simp only [tran_rcv_ho_req_snd_ack, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu0 hu2
    exact ⟨u0, u2, σ.NH, σ.SUPI, σ.SRAN_ID, σ.S2TTC, _, hu0, hu2,
      act_of_step hstep (by simp [tran_rcv_ho_req_snd_ack])⟩
  · simp only [cn_snd_ho_cmd, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer.msgOutCN, tuple] using hm.2.2.2)).elim
  · simp only [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [tran_fwd_registration_req, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_rcv_registration_complete_snd_rrc_iai.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [cn_snd_ue_context_release_cmd, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_snd_ue_context_release_cmd.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [sran_rcv_ue_context_release_cmd_snd_complete, List.mem_cons, Fact.SndS.injEq, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [sran_rcv_ue_context_release_cmd_snd_complete.msgOut, tuple] using hm.2.2.2)).elim

theorem ho_req_cn_snd_origin (hes : ReachableE rules es) {x : Nat} {cid CN TRAN NH ncc NASC s2ttc pduS : Bytes}
    (hx : es[x]? = some (.st (.user (Fact.SndS cid CN TRAN ⟪pub "ho_req", NH, ncc, NASC, s2ttc, pduS⟫)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat)
      (ri : RuleInstance Action) (u1 updu : Nat) (K Kamf0 SRAN NH0 ncc0 HN S : Bytes),
      StepAt rules es p r σ hs ∧
      es[p.length + r.nFresh]? = some (.ev ri) ∧
      ri.linear[0]? = some u1 ∧
      es[u1]? = some (.st (.user (Fact.St_1_CN CN K Kamf0 SRAN TRAN pduS NH0 ncc0 HN))) ∧
      es[updu]? = some (.st (.user (Fact.PDU_Session pduS CN S SRAN))) ∧
      ((r = cn_fwd_ho_req_hkd_old_kamf ∧ x = p.length + r.nFresh + 1 + 5 ∧
        NASC = ⟪pub "NASC", pub "0"⟫ ∧ NH = KDF Kamf0 NH0) ∨
       (r = cn_fwd_ho_req_hkd_new_kamf ∧ x = p.length + r.nFresh + 1 + 7 ∧
        NASC = ⟪pub "NASC", pub "1"⟫ ∧ NH = KDF (KDF Kamf0 K01) MAX)) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hx
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [sran_snd_ho_req, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    have hmsg := hm.2.2.2
    obtain ⟨-, h1⟩ := pair_inj' hmsg
    obtain ⟨-, h2⟩ := pair_inj' h1
    obtain ⟨-, h3⟩ := pair_inj' h2
    have hfp : isFresh σ.PDU_SESSION_ID = true := hstep.wf.2.2.1
    rw [app_free sig_known rfl (by decide)] at h3
    rw [← h3] at hfp
    simp [isFresh, bytes_disjoint.rnd_node] at hfp
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 5, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
      obtain ⟨rfl, rfl, rfl, hmsg⟩ := hf
      have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl, -, rfl, -, rfl⟩ := hinj
      have hln : hs.length = 6 := by have := hstep.checks.1; simpa [cn_fwd_ho_req_hkd_old_kamf] using this
      match hs, hln with
      | [u0, u1, u2, u3, u4, u5], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_fwd_ho_req_hkd_old_kamf]))
        obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [cn_fwd_ho_req_hkd_old_kamf]))
        simp only [cn_fwd_ho_req_hkd_old_kamf, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu0 hu3
        exact ⟨pre, cn_fwd_ho_req_hkd_old_kamf, σ, [u0, u1, u2, u3, u4, u5], _, u0, u3,
          σ.K_SEAF, σ.K_AMF, σ.SRAN_ID, σ.NH, σ.NCC, σ.HN_ID, σ.SUPI,
          hstep, hstep.event,
          by simp [Rule.instAt, mkInstance, cn_fwd_ho_req_hkd_old_kamf, Prem.isLinear],
          hu0, hu3, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp at hf
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 7, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
      obtain ⟨rfl, rfl, rfl, hmsg⟩ := hf
      have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl, -, rfl, -, rfl⟩ := hinj
      have hln : hs.length = 7 := by have := hstep.checks.1; simpa [cn_fwd_ho_req_hkd_new_kamf] using this
      match hs, hln with
      | [u0, u1, u2, u3, u4, u5, u6], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_fwd_ho_req_hkd_new_kamf]))
        obtain ⟨-, hu4⟩ := hstep.prem _ (List.getElem_mem (n := 4) (by simp [cn_fwd_ho_req_hkd_new_kamf]))
        simp only [cn_fwd_ho_req_hkd_new_kamf, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu0 hu4
        exact ⟨pre, cn_fwd_ho_req_hkd_new_kamf, σ, [u0, u1, u2, u3, u4, u5, u6], _, u0, u4,
          σ.K_SEAF, σ.K_AMF, σ.SRAN_ID, σ.NH, σ.NCC, σ.HN_ID, σ.SUPI,
          hstep, hstep.event,
          by simp [Rule.instAt, mkInstance, cn_fwd_ho_req_hkd_new_kamf, Prem.isLinear],
          hu0, hu4, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp at hf
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_snd_ho_cmd, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [sran_fwd_ho_cmd_snd_uplink_ran_status_transfer.msgOutCN, tuple] using hm.2.2.2)).elim
  · simp only [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [tran_fwd_registration_req, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_rcv_registration_complete_snd_rrc_iai.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [cn_snd_ue_context_release_cmd, List.mem_cons, Fact.SndS.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [cn_snd_ue_context_release_cmd.msgOut, tuple] using hm.2.2.2)).elim
  · simp only [sran_rcv_ue_context_release_cmd_snd_complete, List.mem_cons, Fact.SndS.injEq, List.not_mem_nil, or_false] at hm
    exact (pair_ne_pub (by simpa [sran_rcv_ue_context_release_cmd_snd_complete.msgOut, tuple] using hm.2.2.2)).elim

theorem st1tran_origin (hes : ReachableE rules es) {u : Nat} {TRAN Ks SRAN pdu : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_TRAN TRAN Ks SRAN pdu)))) :
    ∃ (ev : Nat) (ri : RuleInstance Action) (ur : Nat) (cid CN NH ncc NASC s2ttc : Bytes),
      es[ev]? = some (.ev ri) ∧ ri.linear[1]? = some ur ∧
      es[ur]? = some (.st (.user (Fact.RcvS cid CN TRAN ⟪pub "ho_req", NH, ncc, NASC, s2ttc, pdu⟫))) ∧
      Ks = KDF NH TRAN ∧ isFresh TRAN = true ∧ u = ev + 1 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  simp only [tran_rcv_ho_req_snd_ack, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.St_1_TRAN.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    have hln : hs.length = 5 := by have := hstep.checks.1; simpa [tran_rcv_ho_req_snd_ack] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [tran_rcv_ho_req_snd_ack]))
      simp only [tran_rcv_ho_req_snd_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
        List.getElem_cons_zero, Prem.fact] at hu2
      have hfT : isFresh σ.TRAN_ID = true := hstep.wf.2.2.2.2.2.1
      exact ⟨pre.length + tran_rcv_ho_req_snd_ack.nFresh, _, u2, σ.cid_N2, σ.CN_ID, σ.NH, σ.NCC,
        ⟪pub "NASC", σ.K_AMF_change_flag⟫, σ.S2TTC, hstep.event,
        by simp [Rule.instAt, mkInstance, tran_rcv_ho_req_snd_ack, Prem.isLinear], hu2, rfl, hfT, rfl⟩
  | 1, _ | 2, _ => simp at hf

/-! ### Commit and Running origins -/

theorem ue_commit_cn_origin (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action} {a b q : Bytes}
    (hri : es[i]? = some (.ev ri))
    (hmem : LAction.user (Action.Commit a b ⟪pub "UE", pub "CN", ⟪pub "K_AMF", q⟫⟫) ∈ ri.actions) :
    ∃ (u0 u2 : Nat) (guti K0 K Kamf Kg NH ncc SRAN HN T flag nccIn : Bytes),
      ri.linear[0]? = some u0 ∧
      es[u0]? = some (.st (.user (Fact.St_1_UE a guti K0 K Kamf Kg NH ncc SRAN b HN))) ∧
      es[u2]? = some (.st (.In senc(⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", T⟫⟫, Kg))) ∧
      ActionAt (build es) i (LAction.user (Action.Honest T)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest SRAN)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest a)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest b)) ∧
      ((flag = pub "0" ∧ q = Kamf) ∨ (flag = pub "1" ∧ q = KDF Kamf K01)) := by
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨rfl, rfl, hmsg⟩ | ⟨-, -, hmsg⟩
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
      have hln : hs.length = 3 := by have := hstep.checks.1; simpa [ue_rcv_ho_cmd_old_kamf] using this
      match hs, hln with
      | [u0, u1, u2], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ho_cmd_old_kamf]))
        obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [ue_rcv_ho_cmd_old_kamf]))
        simp only [ue_rcv_ho_cmd_old_kamf, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu0 hu2
        exact ⟨u0, u2, σ.«5G_GUTI», σ.K_SEAF_initial, σ.K_SEAF, σ.K_AMF, σ.K_gNB, σ.NH, σ.NCC, σ.SRAN_ID,
          σ.HN_ID, σ.TRAN_ID, pub "0", union(σ.NCC, pub "1"),
          by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_old_kamf, Prem.isLinear], hu0, hu2,
          act_of_step hstep (by simp [ue_rcv_ho_cmd_old_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_old_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_old_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_old_kamf]), .inl ⟨rfl, rfl⟩⟩
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      exact absurd hinj.2.1 (pub_ne (by decide))
  · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨rfl, rfl, hmsg⟩ | ⟨-, -, hmsg⟩
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
      have hln : hs.length = 3 := by have := hstep.checks.1; simpa [ue_rcv_ho_cmd_new_kamf] using this
      match hs, hln with
      | [u0, u1, u2], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ho_cmd_new_kamf]))
        obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [ue_rcv_ho_cmd_new_kamf]))
        simp only [ue_rcv_ho_cmd_new_kamf, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu0 hu2
        exact ⟨u0, u2, σ.«5G_GUTI», σ.K_SEAF_initial, σ.K_SEAF, σ.K_AMF, σ.K_gNB, σ.NH, σ.NCC, σ.SRAN_ID,
          σ.HN_ID, σ.TRAN_ID, pub "1", pub "0",
          by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_new_kamf, Prem.isLinear], hu0, hu2,
          act_of_step hstep (by simp [ue_rcv_ho_cmd_new_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_new_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_new_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_new_kamf]), .inr ⟨rfl, rfl⟩⟩
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      exact absurd hinj.2.1 (pub_ne (by decide))
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Action.Commit.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim

theorem ue_commit_tran_origin (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action} {a b r : Bytes}
    (hri : es[i]? = some (.ev ri))
    (hmem : LAction.user (Action.Commit a b ⟪pub "UE", pub "TRAN", ⟪pub "K_gNB_star", r⟫⟫) ∈ ri.actions) :
    ∃ (u0 u2 : Nat) (guti K0 K Kamf Kg NH ncc SRAN CN HN flag nccIn : Bytes),
      ri.linear[0]? = some u0 ∧
      es[u0]? = some (.st (.user (Fact.St_1_UE a guti K0 K Kamf Kg NH ncc SRAN CN HN))) ∧
      es[u2]? = some (.st (.In senc(⟪pub "ho_cmd", nccIn, ⟪pub "NASC", flag⟫, ⟪pub "TRAN", b⟫⟫, Kg))) ∧
      ActionAt (build es) i (LAction.user (Action.Honest b)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest SRAN)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest a)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest CN)) ∧
      ((flag = pub "0" ∧ r = KDF (KDF Kamf (KDF Kamf NH)) b) ∨
       (flag = pub "1" ∧ r = KDF (KDF (KDF Kamf K01) MAX) b)) := by
  obtain ⟨pre, r', σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, hmsg⟩ | ⟨rfl, rfl, hmsg⟩
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      exact absurd hinj.2.1 (pub_ne (by decide))
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
      have hln : hs.length = 3 := by have := hstep.checks.1; simpa [ue_rcv_ho_cmd_old_kamf] using this
      match hs, hln with
      | [u0, u1, u2], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ho_cmd_old_kamf]))
        obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [ue_rcv_ho_cmd_old_kamf]))
        simp only [ue_rcv_ho_cmd_old_kamf, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu0 hu2
        exact ⟨u0, u2, σ.«5G_GUTI», σ.K_SEAF_initial, σ.K_SEAF, σ.K_AMF, σ.K_gNB, σ.NH, σ.NCC, σ.SRAN_ID,
          σ.CN_ID, σ.HN_ID, pub "0", union(σ.NCC, pub "1"),
          by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_old_kamf, Prem.isLinear], hu0, hu2,
          act_of_step hstep (by simp [ue_rcv_ho_cmd_old_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_old_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_old_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_old_kamf]), .inl ⟨rfl, rfl⟩⟩
  · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, hmsg⟩ | ⟨rfl, rfl, hmsg⟩
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      exact absurd hinj.2.1 (pub_ne (by decide))
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
      have hln : hs.length = 3 := by have := hstep.checks.1; simpa [ue_rcv_ho_cmd_new_kamf] using this
      match hs, hln with
      | [u0, u1, u2], _ =>
        obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ho_cmd_new_kamf]))
        obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [ue_rcv_ho_cmd_new_kamf]))
        simp only [ue_rcv_ho_cmd_new_kamf, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hu0 hu2
        exact ⟨u0, u2, σ.«5G_GUTI», σ.K_SEAF_initial, σ.K_SEAF, σ.K_AMF, σ.K_gNB, σ.NH, σ.NCC, σ.SRAN_ID,
          σ.CN_ID, σ.HN_ID, pub "1", pub "0",
          by simp [Rule.instAt, mkInstance, ue_rcv_ho_cmd_new_kamf, Prem.isLinear], hu0, hu2,
          act_of_step hstep (by simp [ue_rcv_ho_cmd_new_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_new_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_new_kamf]),
          act_of_step hstep (by simp [ue_rcv_ho_cmd_new_kamf]), .inr ⟨rfl, rfl⟩⟩
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Action.Commit.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim

theorem ue_running_cn_origin (hes : ReachableE rules es) {j : Nat} {S C q : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Running S C ⟪pub "CN", pub "UE", ⟪pub "K_AMF", q⟫⟫))) :
    ∃ (K : Bytes) (k_ue : Nat) (P : Bytes),
      isFresh K = true ∧
      (q = KDF K S ∨ q = KDF (KDF K S) K01) ∧
      es[k_ue]? = some (.st (.user (Fact.UE S P C))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Action.Running.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨rfl, rfl, hmsg⟩ | ⟨-, -, hmsg⟩
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
      obtain ⟨u0, -, hu0⟩ := prem_get hstep 0 (by simp [ue_rcv_ho_cmd_old_kamf])
      obtain ⟨u1, -, hu1⟩ := prem_get hstep 1 (by simp [ue_rcv_ho_cmd_old_kamf])
      simp only [ue_rcv_ho_cmd_old_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu0 hu1
      obtain ⟨-, -, -, -, -, -, -, hKamf, -, -, -, -⟩ := st1ue_origin hes hu0
      exact ⟨σ.K_SEAF, u1, σ.PEI, hstep.wf.2.2.2.1, .inl hKamf, hu1⟩
    · exact (tag_ne (by decide) hmsg).elim
  · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨rfl, rfl, hmsg⟩ | ⟨-, -, hmsg⟩
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
      obtain ⟨u0, -, hu0⟩ := prem_get hstep 0 (by simp [ue_rcv_ho_cmd_new_kamf])
      obtain ⟨u1, -, hu1⟩ := prem_get hstep 1 (by simp [ue_rcv_ho_cmd_new_kamf])
      simp only [ue_rcv_ho_cmd_new_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu0 hu1
      obtain ⟨-, -, -, -, -, -, -, hKamf, -, -, -, -⟩ := st1ue_origin hes hu0
      exact ⟨σ.K_SEAF, u1, σ.PEI, hstep.wf.2.2.2.1,
        .inr (by simp only [ue_rcv_ho_cmd_new_kamf.K_AMF_new, hKamf]), hu1⟩
    · exact (tag_ne (by decide) hmsg).elim

theorem ue_running_tran_origin (hes : ReachableE rules es) {j : Nat} {S T r : Bytes}
    (hj : ActionAt (build es) j (LAction.user (Action.Running S T ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", r⟫⟫))) :
    ∃ K, r = KDF (KDF (KDF K S) (KDF (KDF K S) (KDF (KDF K S) MAX))) T ∨
         r = KDF (KDF (KDF (KDF K S) K01) MAX) T := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r', σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Action.Running.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, hmsg⟩ | ⟨rfl, rfl, hmsg⟩
    · exact (tag_ne (by decide) hmsg).elim
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
      obtain ⟨u0, -, hu0⟩ := prem_get hstep 0 (by simp [ue_rcv_ho_cmd_old_kamf])
      simp only [ue_rcv_ho_cmd_old_kamf, List.getElem_cons_zero, Prem.fact] at hu0
      obtain ⟨-, -, -, -, -, -, -, hKamf, hKg, hNh, -, -⟩ := st1ue_origin hes hu0
      exact ⟨σ.K_SEAF, .inl (by simp only [ue_rcv_ho_cmd_old_kamf.K_gNB_star, ue_rcv_ho_cmd_old_kamf.NH_fresh, hNh, hKg, hKamf])⟩
  · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, hmsg⟩ | ⟨rfl, rfl, hmsg⟩
    · exact (tag_ne (by decide) hmsg).elim
    · have hinj := tuple_inj sig_known rfl (by simp) hmsg
      simp only [List.cons.injEq, and_true] at hinj
      obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
      obtain ⟨u0, -, hu0⟩ := prem_get hstep 0 (by simp [ue_rcv_ho_cmd_new_kamf])
      simp only [ue_rcv_ho_cmd_new_kamf, List.getElem_cons_zero, Prem.fact] at hu0
      obtain ⟨-, -, -, -, -, -, -, hKamf, -, -, -, -⟩ := st1ue_origin hes hu0
      exact ⟨σ.K_SEAF, .inr (by simp only [ue_rcv_ho_cmd_new_kamf.K_gNB_star, ue_rcv_ho_cmd_new_kamf.K_gNB_new,
        ue_rcv_ho_cmd_new_kamf.K_AMF_new, hKamf])⟩

theorem cn_commit_ue_origin (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action} {a b q : Bytes}
    (hri : es[i]? = some (.ev ri))
    (hmem : LAction.user (Action.Commit a b ⟪pub "CN", pub "UE", ⟪pub "K_AMF", q⟫⟫) ∈ ri.actions) :
    ∃ (u0 u2 u3 : Nat) (K Ks guti SRAN TRAN pduS pduT NH ncc HN : Bytes),
      ri.linear[0]? = some u0 ∧
      es[u0]? = some (.st (.user (Fact.St_7_CN a K q Ks guti SRAN TRAN pduS pduT NH ncc HN))) ∧
      es[u2]? = some (.st (.user (Fact.PDU_Session pduS a b SRAN))) ∧
      es[u3]? = some (.st (.In senc(pub "registration_complete", q))) ∧
      ActionAt (build es) i (LAction.user (Action.Honest TRAN)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest SRAN)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest b)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest a)) := by
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, hmsg⟩ | ⟨-, -, hmsg⟩ <;> exact (tag_ne (by decide) hmsg).elim
  · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, hmsg⟩ | ⟨-, -, hmsg⟩ <;> exact (tag_ne (by decide) hmsg).elim
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Action.Commit.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl, hmsg⟩ := hact
    have hinj := tuple_inj sig_known rfl (by simp) hmsg
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
    have hln : hs.length = 4 := by
      have := hstep.checks.1; simpa [cn_rcv_registration_complete_snd_rrc_iai] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [cn_rcv_registration_complete_snd_rrc_iai]))
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [cn_rcv_registration_complete_snd_rrc_iai]))
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [cn_rcv_registration_complete_snd_rrc_iai]))
      simp only [cn_rcv_registration_complete_snd_rrc_iai, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu0 hu2 hu3
      exact ⟨u0, u2, u3, σ.K_SEAF, σ.K_gNB_star, σ.«5G_GUTI», σ.SRAN_ID, σ.TRAN_ID,
        σ.PDU_SESSION_ID_SRAN, σ.PDU_SESSION_ID_TRAN, σ.NH, σ.NCC, σ.HN_ID,
        by simp [Rule.instAt, mkInstance, cn_rcv_registration_complete_snd_rrc_iai, Prem.isLinear],
        hu0, hu2, by simpa [tuple] using hu3,
        act_of_step hstep (by simp [cn_rcv_registration_complete_snd_rrc_iai]),
        act_of_step hstep (by simp [cn_rcv_registration_complete_snd_rrc_iai]),
        act_of_step hstep (by simp [cn_rcv_registration_complete_snd_rrc_iai]),
        act_of_step hstep (by simp [cn_rcv_registration_complete_snd_rrc_iai])⟩

theorem tran_commit_ue_origin (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action} {a b r : Bytes}
    (hri : es[i]? = some (.ev ri))
    (hmem : LAction.user (Action.Commit a b ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", r⟫⟫) ∈ ri.actions) :
    ∃ (u0 u2 u4 : Nat) (SRAN CN pdu : Bytes),
      ri.linear[0]? = some u0 ∧
      es[u0]? = some (.st (.user (Fact.St_1_TRAN a r SRAN pdu))) ∧
      es[u2]? = some (.st (.user (Fact.PDU_Session pdu CN b SRAN))) ∧
      es[u4]? = some (.st (.In senc(pub "handover_confirm", r))) ∧
      ActionAt (build es) i (LAction.user (Action.Honest a)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest SRAN)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest b)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest CN)) := by
  obtain ⟨pre, r', σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, hmsg⟩ | ⟨-, -, hmsg⟩ <;> exact (tag_ne (by decide) hmsg).elim
  · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    rcases hact with ⟨-, -, hmsg⟩ | ⟨-, -, hmsg⟩ <;> exact (tag_ne (by decide) hmsg).elim
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Action.Commit.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl, hmsg⟩ := hact
    have hinj := tuple_inj sig_known rfl (by simp) hmsg
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨-, rfl⟩ := pair_inj' hinj.2.2
    have hln : hs.length = 5 := by
      have := hstep.checks.1; simpa [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify] using this
    match hs, hln with
    | [u0, u1, u2, u3, u4], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify]))
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify]))
      obtain ⟨-, hu4⟩ := hstep.prem _ (List.getElem_mem (n := 4) (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify]))
      simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hu0 hu2 hu4
      exact ⟨u0, u2, u4, σ.SRAN_ID, σ.CN_ID, σ.PDU_SESSION_ID,
        by simp [Rule.instAt, mkInstance, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, Prem.isLinear],
        hu0, hu2, by simpa [tuple] using hu4,
        act_of_step hstep (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify]),
        act_of_step hstep (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify]),
        act_of_step hstep (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify]),
        act_of_step hstep (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify])⟩
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim

end AgreeOrigin

end KeyInv

end «5G_n2_handover»
