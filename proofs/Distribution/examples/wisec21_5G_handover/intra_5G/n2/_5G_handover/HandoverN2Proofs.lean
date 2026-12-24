/-
  Design document §16 (D70): the lemmas `PDUidunique`, `PDUorigin`, `PDUargsconstant`, `ValueOrigin` and `ValueReset` of
  `examples/wisec21-5G-handover/intra-5G/n2/5G_handover.spthy`, without hypotheses (as for the
  `xn` model, `HandoverXnProofs`).

  `CreatePDUSession(p, q)` is logged by `init_UE` and the two `cn_fwd_ho_req_hkd_*` rules, each with
  a fresh value `p` of its step and a single such action; two steps with the same fresh value are
  the same step (`StepAt.fresh_unique`). Every stored `PDU_Session(p, c, s, x)` comes from such a
  step with `CreatePDUSession(p, <c, s, x>)` (induction on positions: the other rules that store it
  consume the same fact), and every `UsePDUSession(p, <c, s, x>)` consumes one. Every UE state along
  `St_1_UE … St_5_UE` has an identity and initial key that `init_UE` initialised together. The core
  network's states `St_1_CN … St_9_CN` do not store the UE's identity: their session was created for
  an identity whose values `<s, k, ka>` were created or reset, and the session consumed with
  `UseValues` has that identity (`PDUidunique`; pairs are nodes, as no equation has `pair` at its
  root).
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace «5G_n2_handover»

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

section

variable {es : List (Entry Fact Action)}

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
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- `CreatePDUSession(p, q)` is logged by a step whose fresh value is `p`, and which logs
    `CreatePDUSession(p, q')` only for `q' = q`. -/
theorem create_step (hes : ReachableE rules es) {a : Nat} {p q : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.CreatePDUSession p q))) :
    ∃ (pre : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat) (k : Nat)
      (_ : k < r.nFresh), StepAt rules es pre r σ hs ∧ a = pre.length + r.nFresh ∧
      p = freshValue (pre.length + k) 32 ∧
      Action.CreatePDUSession p q ∈ r.actions σ (freshVec pre.length r.nFresh) ∧
      ∀ q', Action.CreatePDUSession p q' ∈ r.actions σ (freshVec pre.length r.nFresh) → q' = q := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · have hact' := hact
    simp only [init_UE, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, init_UE, σ, hs, 2, by decide, hstep, rfl, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [init_UE] using hq'
  · have hact' := hact
    simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, cn_fwd_ho_req_hkd_old_kamf, σ, hs, 0, by decide, hstep, rfl, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [cn_fwd_ho_req_hkd_old_kamf] using hq'
  · have hact' := hact
    simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, cn_fwd_ho_req_hkd_new_kamf, σ, hs, 0, by decide, hstep, rfl, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [cn_fwd_ho_req_hkd_new_kamf] using hq'

/-- **Every stored `PDU_Session(p, c, s, x)` was created** with `CreatePDUSession(p, <c, s, x>)`. -/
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
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [init_UE, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    exact ⟨_, act_of_step hstep (by simp [init_UE])⟩
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨t', hlt, hf'⟩ := prem_get hstep 3 (by simp [cn_fwd_ho_req_hkd_old_kamf])
      simp only [cn_fwd_ho_req_hkd_old_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ih t' (by omega) hf'
    · exact ⟨_, act_of_step hstep (by simp [cn_fwd_ho_req_hkd_old_kamf])⟩
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨t', hlt, hf'⟩ := prem_get hstep 4 (by simp [cn_fwd_ho_req_hkd_new_kamf])
      simp only [cn_fwd_ho_req_hkd_new_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ih t' (by omega) hf'
    · exact ⟨_, act_of_step hstep (by simp [cn_fwd_ho_req_hkd_new_kamf])⟩
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [tran_rcv_ho_req_snd_ack])
    simp only [tran_rcv_ho_req_snd_ack, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_snd_ho_cmd, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 1 (by simp [cn_snd_ho_cmd])
    simp only [cn_snd_ho_cmd, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify])
    simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [cn_rcv_registration_complete_snd_rrc_iai])
    simp only [cn_rcv_registration_complete_snd_rrc_iai, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_rcv_ue_context_release_complete, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 2 (by simp [cn_rcv_ue_context_release_complete])
    simp only [cn_rcv_ue_context_release_complete, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [init_next_handover, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 5 (by simp [init_next_handover])
    simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'

/-- `UsePDUSession(p, q)` is logged by a step that consumes `PDU_Session(p, c, s, x)` with
    `q = <c, s, x>`. -/
theorem use_consumes (hes : ReachableE rules es) {a : Nat} {p q : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.UsePDUSession p q))) :
    ∃ (t : Nat) (c s x : Bytes), es[t]? = some (.st (.user (Fact.PDU_Session p c s x))) ∧ q = ⟪c, s, x⟫ := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 3 (by simp [cn_fwd_ho_req_hkd_old_kamf])
    simp only [cn_fwd_ho_req_hkd_old_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 4 (by simp [cn_fwd_ho_req_hkd_new_kamf])
    simp only [cn_fwd_ho_req_hkd_new_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 0 (by simp [tran_rcv_ho_req_snd_ack])
    simp only [tran_rcv_ho_req_snd_ack, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [cn_snd_ho_cmd, List.mem_cons, Action.UsePDUSession.injEq,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 1 (by simp [cn_snd_ho_cmd])
    simp only [cn_snd_ho_cmd, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 2 (by simp [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify])
    simp only [tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 2 (by simp [cn_rcv_registration_complete_snd_rrc_iai])
    simp only [cn_rcv_registration_complete_snd_rrc_iai, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [cn_rcv_ue_context_release_complete, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 2 (by simp [cn_rcv_ue_context_release_complete])
    simp only [cn_rcv_ue_context_release_complete, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [init_next_handover, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 5 (by simp [init_next_handover])
    simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩

/-- The initial key `ki` and the identity `s` of a UE were initialised together. -/
def ueInit (s ki : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.Init (pub "K_SEAF") ki)) ∧
    ActionAt tr j (LAction.user (Action.Init (pub "SUPI") s))

/-- What the UE states stored at position `t` satisfy. -/
def UEP (es : List (Entry Fact Action)) (t : Nat) : Prop :=
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_1_UE x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → ueInit x0 x2 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_2_UE x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → ueInit x0 x2 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_3_UE x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → ueInit x0 x2 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_4_UE x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → ueInit x0 x2 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_4a_UE x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → ueInit x0 x2 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_4b_UE x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → ueInit x0 x2 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5, es[t]? = some (.st (.user (Fact.St_5_UE x0 x1 x2 x3 x4 x5))) → ueInit x0 x2 (build es))

/-- **The UE states**: their identity and initial key were initialised together (induction on
    positions along the UE's state chain). -/
theorem ue_states (hes : ReachableE rules es) : ∀ t : Nat, UEP es t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [init_UE, List.mem_cons, Fact.St_1_UE.injEq, reduceCtorEq, false_or, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨_, act_of_step hstep (by simp [init_UE]), act_of_step hstep (by simp [init_UE])⟩
    · simp only [init_next_handover, List.mem_cons, Fact.St_1_UE.injEq, reduceCtorEq, false_or, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 1 (by simp [init_next_handover])
      simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.2.2 _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Fact.St_2_UE.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_ho_cmd_old_kamf])
      simp only [ue_rcv_ho_cmd_old_kamf, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).1 _ _ _ _ _ _ _ _ _ _ _ hf'
    · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Fact.St_2_UE.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_ho_cmd_new_kamf])
      simp only [ue_rcv_ho_cmd_new_kamf, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).1 _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [ue_snd_ho_confirm, List.mem_cons, Fact.St_3_UE.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_snd_ho_confirm])
      simp only [ue_snd_ho_confirm, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [ue_snd_registration_req, List.mem_cons, Fact.St_4_UE.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_snd_registration_req])
      simp only [ue_snd_registration_req, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [ue_rcv_identity_req_suci_snd_rsp, List.mem_cons, Fact.St_4a_UE.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_identity_req_suci_snd_rsp])
      simp only [ue_rcv_identity_req_suci_snd_rsp, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [ue_rcv_identity_req_pei_snd_rsp, List.mem_cons, Fact.St_4b_UE.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_identity_req_pei_snd_rsp])
      simp only [ue_rcv_identity_req_pei_snd_rsp, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [ue_rcv_registration_accept_snd_registration_complete_1, List.mem_cons, Fact.St_5_UE.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_registration_accept_snd_registration_complete_1])
      simp only [ue_rcv_registration_accept_snd_registration_complete_1, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
    · simp only [ue_rcv_registration_accept_snd_registration_complete_2, List.mem_cons, Fact.St_5_UE.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_registration_accept_snd_registration_complete_2])
      simp only [ue_rcv_registration_accept_snd_registration_complete_2, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'

/-- The values `<s, k, ka>` were created or reset. -/
def valsOrigin (p : Bytes) (tr : ExecTrace) : Prop :=
  (∃ j, ActionAt tr j (LAction.user (Action.CreateValues p))) ∨
    (∃ j, ActionAt tr j (LAction.user (Action.ResetValues p)))

/-- **The first UE state** `St_1_UE(s, g, ki, k, ka, …)` comes with `CreateValues(<s, k, ka>)` or
    `ResetValues(<s, k, ka>)`. -/
theorem ue1_values (hes : ReachableE rules es) :
    ∀ (t : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bytes), es[t]? = some (.st (.user (Fact.St_1_UE x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) →
      valsOrigin ⟪x0, x3, x4⟫ (build es) := by
  intro t x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
  obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hn
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
  · simp only [init_UE, List.mem_cons, Fact.St_1_UE.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact .inl ⟨_, act_of_step hstep (by simp [init_UE])⟩
  · simp only [init_next_handover, List.mem_cons, Fact.St_1_UE.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact .inr ⟨_, act_of_step hstep (by simp [init_next_handover])⟩

/-- The core network's key `k`, key `ka` and session `p`: the session was created for some
    identity `s` with values `<s, k, ka>` created or reset. -/
def cnVals (k ka p : Bytes) (tr : ExecTrace) : Prop :=
  ∃ c s x, (∃ j, ActionAt tr j (LAction.user (Action.CreatePDUSession p ⟪c, s, x⟫))) ∧
    valsOrigin ⟪s, k, ka⟫ tr

/-- What the core network's states stored at position `t` satisfy. -/
def CNP (es : List (Entry Fact Action)) (t : Nat) : Prop :=
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8, es[t]? = some (.st (.user (Fact.St_1_CN x0 x1 x2 x3 x4 x5 x6 x7 x8))) → cnVals x1 x2 x5 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11, es[t]? = some (.st (.user (Fact.St_2_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11))) → cnVals x1 x2 x7 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12, es[t]? = some (.st (.user (Fact.St_3_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12))) → cnVals x1 x2 x8 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_4_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → cnVals x1 x2 x6 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_5_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → cnVals x1 x2 x6 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10, es[t]? = some (.st (.user (Fact.St_6_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10))) → cnVals x1 x2 x6 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11, es[t]? = some (.st (.user (Fact.St_6a_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11))) → cnVals x1 x2 x7 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11, es[t]? = some (.st (.user (Fact.St_6b_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11))) → cnVals x1 x2 x7 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11, es[t]? = some (.st (.user (Fact.St_7_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11))) → cnVals x1 x2 x7 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11, es[t]? = some (.st (.user (Fact.St_8_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11))) → cnVals x1 x2 x7 (build es)) ∧
  (∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11, es[t]? = some (.st (.user (Fact.St_9_CN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11))) → cnVals x1 x2 x7 (build es))

/-- **The core network's states** `St_1_CN … St_9_CN` (induction on positions along its state
    chain). -/
theorem cn_states (hes : ReachableE rules es) : ∀ t : Nat, CNP es t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [init_UE, List.mem_cons, Fact.St_1_CN.injEq, reduceCtorEq, false_or, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      refine ⟨σ.CN_ID, σ.SUPI, σ.SRAN_ID, ⟨_, act_of_step hstep ?_⟩, .inl ⟨_, act_of_step hstep ?_⟩⟩ <;>
        simp [init_UE]
    · simp only [init_next_handover, List.mem_cons, Fact.St_1_CN.injEq, reduceCtorEq, false_or, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', -, hf'⟩ := prem_get hstep 5 (by simp [init_next_handover])
      simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ⟨_, _, _, pdu_created hes t' hf', .inr ⟨_, act_of_step hstep (by simp [init_next_handover])⟩⟩
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_fwd_ho_req_hkd_old_kamf, List.mem_cons, Fact.St_2_CN.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_fwd_ho_req_hkd_old_kamf])
      simp only [cn_fwd_ho_req_hkd_old_kamf, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).1 _ _ _ _ _ _ _ _ _ hf'
    · simp only [cn_fwd_ho_req_hkd_new_kamf, List.mem_cons, Fact.St_2_CN.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', -, hf'⟩ := prem_get hstep 4 (by simp [cn_fwd_ho_req_hkd_new_kamf])
      simp only [cn_fwd_ho_req_hkd_new_kamf, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ⟨_, _, _, pdu_created hes t' hf', .inl ⟨_, act_of_step hstep (by simp [cn_fwd_ho_req_hkd_new_kamf])⟩⟩
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_rcv_ho_req_ack, List.mem_cons, Fact.St_3_CN.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_rcv_ho_req_ack])
      simp only [cn_rcv_ho_req_ack, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.1 _ _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_snd_ho_cmd, List.mem_cons, Fact.St_4_CN.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_snd_ho_cmd])
      simp only [cn_snd_ho_cmd, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, List.mem_cons, Fact.St_5_CN.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer])
      simp only [cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_rcv_ho_notify, List.mem_cons, Fact.St_6_CN.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_rcv_ho_notify])
      simp only [cn_rcv_ho_notify, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_snd_identity_req_suci, List.mem_cons, Fact.St_6a_CN.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_snd_identity_req_suci])
      simp only [cn_snd_identity_req_suci, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_rcv_identity_rsp_suci_snd_identity_req_pei, List.mem_cons, Fact.St_6b_CN.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_rcv_identity_rsp_suci_snd_identity_req_pei])
      simp only [cn_rcv_identity_rsp_suci_snd_identity_req_pei, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_rcv_registration_req_snd_registration_accept, List.mem_cons, Fact.St_7_CN.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_rcv_registration_req_snd_registration_accept])
      simp only [cn_rcv_registration_req_snd_registration_accept, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ hf'
    · simp only [cn_rcv_identity_rsp_pei_snd_registration_accept, List.mem_cons, Fact.St_7_CN.injEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_rcv_identity_rsp_pei_snd_registration_accept])
      simp only [cn_rcv_identity_rsp_pei_snd_registration_accept, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_rcv_registration_complete_snd_rrc_iai, List.mem_cons, Fact.St_8_CN.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_rcv_registration_complete_snd_rrc_iai])
      simp only [cn_rcv_registration_complete_snd_rrc_iai, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ hf'
  · intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hm; done)
    · simp only [cn_snd_ue_context_release_cmd, List.mem_cons, Fact.St_9_CN.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [cn_snd_ue_context_release_cmd])
      simp only [cn_snd_ue_context_release_cmd, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ hf'

end

/-- **`PDUidunique`**: the two steps that log `CreatePDUSession(p, _)` have the fresh value `p`,
    so they are the same step. -/
theorem PDUidunique_proof : PDUidunique := by
  intro tr h _ _ p q r i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, R, σ, hs, k, hk, hst, -, hp, -, hq⟩ := create_step hes hi
  obtain ⟨pre', R', σ', hs', k', hk', hst', -, hp', hm', -⟩ := create_step hes hj
  obtain ⟨hl, rfl, rfl⟩ := hst.fresh_unique rule_names_nodup hst' hk hk' (hp.symm.trans hp')
  have h1 := hst.event
  have h2 := hst'.event
  rw [← hl, h1] at h2
  simp only [Option.some.injEq, Entry.ev.injEq] at h2
  have hacts := congrArg RuleInstance.actions h2
  simp only [Rule.instAt, mkInstance] at hacts
  rw [← hl] at hm'
  have hmem : LAction.user (Action.CreatePDUSession p r) ∈
      (R.actions σ' (freshVec pre.length R.nFresh)).map LAction.user := List.mem_map_of_mem hm'
  rw [← hacts] at hmem
  obtain ⟨a, ha, he⟩ := List.mem_map.1 hmem
  simp only [LAction.user.injEq] at he
  subst he
  exact (hq r ha).symm

/-- **`PDUorigin`**: the consumed `PDU_Session` fact was created with `CreatePDUSession`. -/
theorem PDUorigin_proof : PDUorigin := by
  intro tr h _ _ p q i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨t, c, s, x, ht, rfl⟩ := use_consumes hes hi
  exact pdu_created hes t ht

/-- **`PDUargsconstant`**: both uses come with a `CreatePDUSession(p, _)` (`PDUorigin`), whose
    arguments are unique (`PDUidunique`). -/
theorem PDUargsconstant_proof : PDUargsconstant := by
  intro tr h hl hr p q r i j ⟨hi, hj⟩
  obtain ⟨j1, h1⟩ := PDUorigin_proof tr h hl hr p q i hi
  obtain ⟨j2, h2⟩ := PDUorigin_proof tr h hl hr p r j hj
  exact PDUidunique_proof tr h hl hr p q r j1 j2 ⟨h1, h2⟩

/-- Pairs of this theory are nodes: no equation has `pair` at its root. -/
theorem pair_node (a b : Bytes) : pair(a, b) = node "pair" [a, b] := by
  unfold Tamarin.app
  have : sig.rules.findSome? (fun r => r.rewrite? "pair" [a, b]) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    cases hrw : r.rewrite? "pair" [a, b] with
    | none => rfl
    | some _ => exact absurd (List.mem_filterMap.2 ⟨r, hr, Semantics.RRule.root?_of_rewrite hrw⟩) (by decide)
  rw [this]
  simp [sig, Semantics.Signature.dhSyms]
  rfl

theorem tuple3_mid {a b c a' b' c' : Bytes} (h : ⟪a, b, c⟫ = ⟪a', b', c'⟫) : b = b' := by
  simp only [tuple, pair_node] at h
  obtain ⟨-, h⟩ := node_inj h
  simp only [List.cons.injEq] at h
  obtain ⟨-, h, -⟩ := h
  obtain ⟨-, h⟩ := node_inj h
  simp only [List.cons.injEq] at h
  exact h.1

/-- **`ValueOrigin`**: the UE's `UseValues` comes with its first state; the core network's with its
    state, whose session's identity is the consumed session's (`PDUidunique`). -/
theorem ValueOrigin_proof : ValueOrigin := by
  intro tr h hl hr p i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  · simp only [ue_rcv_ho_cmd_old_kamf, List.mem_cons, Action.UseValues.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    subst hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_ho_cmd_old_kamf])
    simp only [ue_rcv_ho_cmd_old_kamf, List.getElem_cons_zero, Prem.fact] at hf'
    exact ue1_values hes t' _ _ _ _ _ _ _ _ _ _ _ hf'
  · simp only [ue_rcv_ho_cmd_new_kamf, List.mem_cons, Action.UseValues.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    subst hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_ho_cmd_new_kamf])
    simp only [ue_rcv_ho_cmd_new_kamf, List.getElem_cons_zero, Prem.fact] at hf'
    exact ue1_values hes t' _ _ _ _ _ _ _ _ _ _ _ hf'
  · simp only [cn_rcv_ue_context_release_complete, List.mem_cons, Action.UseValues.injEq, reduceCtorEq,
      false_or, List.not_mem_nil, or_false] at hact
    subst hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 0 (by simp [cn_rcv_ue_context_release_complete])
    simp only [cn_rcv_ue_context_release_complete, List.getElem_cons_zero, Prem.fact] at hf'
    obtain ⟨c, s, x, ⟨j1, h1⟩, hv⟩ := (cn_states hes t').2.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ _ _ _ _ _ _ hf'
    obtain ⟨t2, -, hf2⟩ := prem_get hstep 2 (by simp [cn_rcv_ue_context_release_complete])
    simp only [cn_rcv_ue_context_release_complete, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hf2
    obtain ⟨j2, h2⟩ := pdu_created hes t2 hf2
    have he := tuple3_mid (PDUidunique_proof _ h hl hr _ _ _ j1 j2 ⟨h1, h2⟩)
    rw [← he]
    exact hv

/-- **`ValueReset`**: `Reset(k, s)` is logged with the initial key and the identity of the UE's
    state, initialised together. -/
theorem ValueReset_proof : ValueReset := by
  intro tr h _ _ p s i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_HN, init_RAN, create_UE, init_UE, connect_networks_N2, reveal_sk_HN, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req, cn_fwd_ho_req_hkd_old_kamf, cn_fwd_ho_req_hkd_new_kamf, tran_rcv_ho_req_snd_ack, cn_rcv_ho_req_ack, cn_snd_ho_cmd, sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, ue_rcv_ho_cmd_old_kamf, ue_rcv_ho_cmd_new_kamf, cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, ue_snd_ho_confirm, tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, cn_rcv_ho_notify, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_snd_registration_accept, cn_snd_identity_req_suci, ue_rcv_identity_req_suci_snd_rsp, cn_rcv_identity_rsp_suci_snd_identity_req_pei, ue_rcv_identity_req_pei_snd_rsp, cn_rcv_identity_rsp_pei_snd_registration_accept, ue_rcv_registration_accept_snd_registration_complete_1, ue_rcv_registration_accept_snd_registration_complete_2, cn_rcv_registration_complete_snd_rrc_iai, tran_rcv_rrc_iai, cn_snd_ue_context_release_cmd, sran_rcv_ue_context_release_cmd_snd_complete, cn_rcv_ue_context_release_complete, init_next_handover] at hact; done)
  simp only [init_next_handover, List.mem_cons, Action.Reset.injEq, reduceCtorEq, false_or, List.not_mem_nil,
    or_false] at hact
  obtain ⟨rfl, rfl⟩ := hact
  obtain ⟨t', -, hf'⟩ := prem_get hstep 1 (by simp [init_next_handover])
  simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
  exact (ue_states hes t').2.2.2.2.2.2 _ _ _ _ _ _ hf'

end «5G_n2_handover»
