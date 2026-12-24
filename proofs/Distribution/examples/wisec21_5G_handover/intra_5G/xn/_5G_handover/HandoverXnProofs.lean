/-
  Design document §16 (D70): the lemmas `PDUidunique`, `PDUorigin`, `PDUargsconstant`, `ValueOrigin`,
  `ValueReset`, `secret_supi` and `secret_k_seaf` of
  `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy`, without hypotheses.

  `CreatePDUSession(p, q)` is logged by `init_UE` and `cn_snd_n2_path_switch_req_ack`, each with a
  fresh value `p` of its step and a single such action; two steps with the same fresh value are
  the same step (`StepAt.fresh_unique`), so the same rule instance. Every stored
  `PDU_Session(p, c, s, x)` comes from such a step with `CreatePDUSession(p, <c, s, x>)` (induction
  on positions: the other rules that store it consume the same fact), and every
  `UsePDUSession(p, <c, s, x>)` consumes one. Likewise along the UE's state chain
  `St_1_UE … St_5_UE`: its values were created (`init_UE`) or reset (`init_next_handover`), and its
  initial key was initialised.

  `secret_supi` and `secret_k_seaf`, with Bob DyLean's methodology: a UE's SUPI is corrupt once
  revealed to the UE (`Rev(SUPI, <'SUPI', SUPI>)`), a `K_SEAF` once revealed to its UE; neither is
  ever sent, they only enter key derivations, whose label is public. Every other value in the
  messages and states is publishable.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXn
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace «5G_xn_handover»

#tamarin_proof_traces roles [("KDF", Tamarin.Role.kdf)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

section

variable {es : List (Entry Fact Action)}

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
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hact; done)
  · have hact' := hact
    simp only [init_UE, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, init_UE, σ, hs, 3, by decide, hstep, rfl, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [init_UE] using hq'
  · have hact' := hact
    simp only [cn_snd_n2_path_switch_req_ack, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq,
      List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, cn_snd_n2_path_switch_req_ack, σ, hs, 0, by decide, hstep, rfl, freshVec_get _ _ _ _, hact,
      fun q' hq' => ?_⟩
    simpa [cn_snd_n2_path_switch_req_ack] using hq'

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
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  · simp only [init_UE, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or, List.not_mem_nil,
      or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    exact ⟨_, act_of_step hstep (by simp [init_UE])⟩
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [tran_rcv_ho_req_snd_ack])
    simp only [tran_rcv_ho_req_snd_ack, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.mem_cons, Fact.PDU_Session.injEq,
      reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 1 (by simp [tran_rcv_sn_status_transfer_and_ran_completion])
    simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq,
      false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 1 (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
    simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_snd_n2_path_switch_req_ack, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    exact ⟨_, act_of_step hstep (by simp [cn_snd_n2_path_switch_req_ack])⟩
  · simp only [init_next_handover, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 3 (by simp [init_next_handover])
    simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'

/-- `UsePDUSession(p, q)` is logged by a step that consumes `PDU_Session(p, c, s, x)` with
    `q = <c, s, x>`. -/
theorem use_consumes (hes : ReachableE rules es) {a : Nat} {p q : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.UsePDUSession p q))) :
    ∃ (t : Nat) (c s x : Bytes), es[t]? = some (.st (.user (Fact.PDU_Session p c s x))) ∧ q = ⟪c, s, x⟫ := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hact; done)
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 0 (by simp [tran_rcv_ho_req_snd_ack])
    simp only [tran_rcv_ho_req_snd_ack, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.mem_cons, Action.UsePDUSession.injEq,
      reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 1 (by simp [tran_rcv_sn_status_transfer_and_ran_completion])
    simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, List.mem_cons, Action.UsePDUSession.injEq,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 1 (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
    simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [cn_snd_n2_path_switch_req_ack, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 2 (by simp [cn_snd_n2_path_switch_req_ack])
    simp only [cn_snd_n2_path_switch_req_ack, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩
  · simp only [init_next_handover, List.mem_cons, Action.UsePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl⟩ := hact
    obtain ⟨t', -, hf'⟩ := prem_get hstep 3 (by simp [init_next_handover])
    simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ⟨t', _, _, _, hf', rfl⟩

/-- The values of a UE state were created or reset, and its initial key was initialised. -/
def ueVals (supi guti kinit k kamf : Bytes) (tr : ExecTrace) : Prop :=
  ((∃ j, ActionAt tr j (LAction.user (Action.CreateValues ⟪supi, guti, k, kamf⟫))) ∨
    (∃ j, ActionAt tr j (LAction.user (Action.ResetValues ⟪supi, guti, k, kamf⟫)))) ∧
  ∃ j, ActionAt tr j (LAction.user (Action.Init (pub "K_SEAF") kinit))

/-- What the UE states stored at position `t` satisfy. -/
def UEP (es : List (Entry Fact Action)) (t : Nat) : Prop :=
  (∀ s g ki k ka a b c d, es[t]? = some (.st (.user (Fact.St_1_UE s g ki k ka a b c d))) →
    ueVals s g ki k ka (build es)) ∧
  (∀ s g ki k ka a b c d e, es[t]? = some (.st (.user (Fact.St_2_UE s g ki k ka a b c d e))) →
    ueVals s g ki k ka (build es)) ∧
  (∀ s g ki k ka a b c d e, es[t]? = some (.st (.user (Fact.St_3_UE s g ki k ka a b c d e))) →
    ueVals s g ki k ka (build es)) ∧
  (∀ s g ki k ka a b c d e, es[t]? = some (.st (.user (Fact.St_4_UE s g ki k ka a b c d e))) →
    ueVals s g ki k ka (build es)) ∧
  (∀ s g ki a b, es[t]? = some (.st (.user (Fact.St_5_UE s g ki a b))) →
    ∃ j, ActionAt (build es) j (LAction.user (Action.Init (pub "K_SEAF") ki)))

/-- **The UE states**: their values were created or reset, and their initial key initialised
    (induction on positions along the UE's state chain). -/
theorem ue_states (hes : ReachableE rules es) : ∀ t : Nat, UEP es t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s g ki k ka a b c d ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
    · simp only [init_UE, List.mem_cons, Fact.St_1_UE.injEq, reduceCtorEq, false_or, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      exact ⟨.inl ⟨_, act_of_step hstep (by simp [init_UE])⟩, ⟨_, act_of_step hstep (by simp [init_UE])⟩⟩
    · simp only [init_next_handover, List.mem_cons, Fact.St_1_UE.injEq, reduceCtorEq, false_or,
        List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 1 (by simp [init_next_handover])
      simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
      exact ⟨.inr ⟨_, act_of_step hstep (by simp [init_next_handover])⟩,
        (ih t' (by omega)).2.2.2.2 _ _ _ _ _ hf'⟩
  · intro s g ki k ka a b c d e ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
    · simp only [ue_rcv_ran_init_hkd, List.mem_cons, Fact.St_2_UE.injEq, reduceCtorEq,
        List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_ran_init_hkd])
      simp only [ue_rcv_ran_init_hkd, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).1 _ _ _ _ _ _ _ _ _ hf'
    · simp only [ue_rcv_ran_init_vkd, List.mem_cons, Fact.St_2_UE.injEq, reduceCtorEq,
        List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_ran_init_vkd])
      simp only [ue_rcv_ran_init_vkd, List.getElem_cons_zero, Prem.fact] at hf'
      exact (ih t' (by omega)).1 _ _ _ _ _ _ _ _ _ hf'
  · intro s g ki k ka a b c d e ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
    simp only [ue_snd_ran_completion, List.mem_cons, Fact.St_3_UE.injEq,
      List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_snd_ran_completion])
    simp only [ue_snd_ran_completion, List.getElem_cons_zero, Prem.fact] at hf'
    exact (ih t' (by omega)).2.1 _ _ _ _ _ _ _ _ _ _ hf'
  · intro s g ki k ka a b c d e ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
    simp only [ue_snd_registration_req, List.mem_cons, Fact.St_4_UE.injEq,
      List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_snd_registration_req])
    simp only [ue_snd_registration_req, List.getElem_cons_zero, Prem.fact] at hf'
    exact (ih t' (by omega)).2.2.1 _ _ _ _ _ _ _ _ _ _ hf'
  · intro s g ki a b ht
    obtain ⟨pre, r, σ, hs, n, hn, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hn
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
    simp only [ue_rcv_registration_accept, List.mem_cons, Fact.St_5_UE.injEq,
      List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_registration_accept])
    simp only [ue_rcv_registration_accept, List.getElem_cons_zero, Prem.fact] at hf'
    exact ((ih t' (by omega)).2.2.2.1 _ _ _ _ _ _ _ _ _ _ hf').2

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

/-- **`ValueOrigin`**: `UseValues` is logged with the values of the UE's state. -/
theorem ValueOrigin_proof : ValueOrigin := by
  intro tr h _ _ p i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hact; done)
  simp only [ue_rcv_registration_accept, List.mem_cons, Action.UseValues.injEq, reduceCtorEq, false_or,
    List.not_mem_nil, or_false] at hact
  subst hact
  obtain ⟨t', -, hf'⟩ := prem_get hstep 0 (by simp [ue_rcv_registration_accept])
  simp only [ue_rcv_registration_accept, List.getElem_cons_zero, Prem.fact] at hf'
  exact ((ue_states hes t').2.2.2.1 _ _ _ _ _ _ _ _ _ _ hf').1

/-- **`ValueReset`**: `Reset('K_SEAF', k)` is logged with the initial key of the UE's state. -/
theorem ValueReset_proof : ValueReset := by
  intro tr h _ _ p i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hact; done)
  simp only [init_next_handover, List.mem_cons, Action.Reset.injEq, reduceCtorEq, false_or, List.not_mem_nil,
    or_false, true_and] at hact
  subst hact
  obtain ⟨t', -, hf'⟩ := prem_get hstep 1 (by simp [init_next_handover])
  simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
  exact (ue_states hes t').2.2.2.2 _ _ _ _ _ hf'


/-! ## `secret_supi` and `secret_k_seaf`: labels and predicates

A UE's SUPI is corrupt once revealed to the UE itself (`Rev(SUPI, <'SUPI', SUPI>)`), a `K_SEAF` once
revealed to its UE (`Rev(SUPI, <'K_SEAF', K>)`). Neither is ever sent: they only enter key
derivations, whose label is public (the attacker learns nothing about a `KDF`'s arguments from
it). Every other value in messages and states is publishable. -/

/-- The label of a SUPI: corrupt once revealed to the UE. -/
def supiLabel (S : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Rev S ⟪pub "SUPI", S⟫))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

/-- The label of a `K_SEAF`: corrupt once revealed to its UE. -/
def seafLabel (S K : Bytes) : Label where
  IsCorrupt tr := ∃ j, ActionAt tr j (LAction.user (Action.Rev S ⟪pub "K_SEAF", K⟫))
  isCorrupt_mono _ _ hle := fun ⟨j, h⟩ => ⟨j, actionAt_later hle h⟩

instance preds : AppPreds where
  encPred _ _ _ := True
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  kdfLabel _ _ := Label.pub

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

def supiOk (S : Bytes) (tr : ProofTrace) : Prop := S.Invariant tr ∧ S.label tr = supiLabel S
def seafOk (S K : Bytes) (tr : ProofTrace) : Prop := K.Invariant tr ∧ K.label tr = seafLabel S K

theorem supiOk_later {S : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : supiOk S tr1) : supiOk S tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono S tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

theorem seafOk_later {S K : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : seafOk S K tr1) : seafOk S K tr2 :=
  ⟨Bytes.Invariant.mono_fast _ _ _ hle h.1,
    by rw [← Bytes.label.mono K tr1 tr2 hle (Bytes.wellFormed_of_invariant _ _ h.1)]; exact h.2⟩

/-- A UE's state: its SUPI and `K_SEAF`, the others publishable. -/
def ueSt (S guti K0 K Kamf Kg : Bytes) (tr : ProofTrace) : Prop :=
  supiOk S tr ∧ seafOk S K tr ∧ K0.Invariant tr ∧ guti.Publishable tr ∧ Kamf.Publishable tr ∧ Kg.Publishable tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .SndS cid _ _ m => cid.Publishable tr ∧ m.Publishable tr
    | .Sec cid _ _ m => cid.Publishable tr ∧ m.Publishable tr
    | .RcvS cid _ _ m => cid.Publishable tr ∧ m.Publishable tr
    | .CN x => x.Publishable tr
    | .NG_RAN x => x.Publishable tr
    | .UE S c => supiOk S tr ∧ c.Publishable tr
    | .Ltk_sym S _ d => supiOk S tr ∧ ∃ K, d = ⟪pub "K_SEAF", K⟫ ∧ seafOk S K tr
    | .Session_key _ _ d => ∃ t k, d = ⟪t, k⟫ ∧ k.Publishable tr
    | .Intermediate_key _ _ _ d => ∃ t k, d = ⟪t, k⟫ ∧ k.Publishable tr
    | .PDU_Session p c S _ => p.Publishable tr ∧ c.Publishable tr ∧ S.Invariant tr
    | .St_1_SRAN _ Kg C NH _ p => Kg.Publishable tr ∧ C.Publishable tr ∧ NH.Publishable tr ∧ p.Publishable tr
    | .St_2_SRAN _ Kg _ T C ncc cid => Kg.Publishable tr ∧ T.Publishable tr ∧ C.Publishable tr ∧
        ncc.Publishable tr ∧ cid.Publishable tr
    | .St_3_SRAN _ Kg _ T C ncc cid => Kg.Publishable tr ∧ T.Publishable tr ∧ C.Publishable tr ∧
        ncc.Publishable tr ∧ cid.Publishable tr
    | .St_4_SRAN _ _ _ _ cid => cid.Publishable tr
    | .St_5_SRAN _ _ _ _ cid => cid.Publishable tr
    | .St_1_TRAN _ _ Ks C p _ cid => Ks.Publishable tr ∧ C.Publishable tr ∧ p.Publishable tr ∧ cid.Publishable tr
    | .St_2_TRAN _ _ Ks C p _ cid => Ks.Publishable tr ∧ C.Publishable tr ∧ p.Publishable tr ∧ cid.Publishable tr
    | .St_3_TRAN _ _ Ks C _ cid => Ks.Publishable tr ∧ C.Publishable tr ∧ cid.Publishable tr
    | .St_4_TRAN _ _ Ks C _ _ cid => Ks.Publishable tr ∧ C.Publishable tr ∧ cid.Publishable tr
    | .St_5_TRAN _ _ _ C => C.Publishable tr
    | .Xn a b => a.Publishable tr ∧ b.Publishable tr
    | .St_1_UE S guti K0 K Kamf Kg NH _ _ => ueSt S guti K0 K Kamf Kg tr ∧ NH.Publishable tr
    | .St_2_UE S guti K0 K Kamf Ks _ _ _ _ => ueSt S guti K0 K Kamf Ks tr
    | .St_3_UE S guti K0 K Kamf Ks _ _ _ _ => ueSt S guti K0 K Kamf Ks tr
    | .St_4_UE S guti K0 K Kamf Ks _ _ _ _ => ueSt S guti K0 K Kamf Ks tr
    | .St_5_UE S guti K0 _ c => supiOk S tr ∧ K0.Invariant tr ∧ guti.Publishable tr ∧ c.Publishable tr
    | .St_1_CN _ _ Kamf p NH _ _ => Kamf.Publishable tr ∧ p.Publishable tr ∧ NH.Publishable tr
    | .St_2_CN _ _ Kamf p NH _ _ => Kamf.Publishable tr ∧ p.Publishable tr ∧ NH.Publishable tr
    | .St_3_CN _ _ Kamf p _ _ _ => Kamf.Publishable tr ∧ p.Publishable tr
    | .St_4_CN _ p _ => p.Publishable tr
    | .N2 cid _ _ => cid.Publishable tr
    | .N3 cid _ _ => cid.Publishable tr
  inv_later := by
    intro f tr1 tr2 hle h
    have hp : ∀ {x : Bytes}, x.Publishable tr1 → x.Publishable tr2 := fun h => Bytes.Publishable.mono_fast _ _ _ hle h
    have hi : ∀ {x : Bytes}, x.Invariant tr1 → x.Invariant tr2 := fun h => Bytes.Invariant.mono_fast _ _ _ hle h
    have hue : ∀ {S guti K0 K Kamf Kg : Bytes}, ueSt S guti K0 K Kamf Kg tr1 → ueSt S guti K0 K Kamf Kg tr2 :=
      fun ⟨a, b, c, d, e, g⟩ => ⟨supiOk_later hle a, seafOk_later hle b, hi c, hp d, hp e, hp g⟩
    cases f with
    | SndS cid A B m => exact ⟨hp h.1, hp h.2⟩
    | Sec cid A B m => exact ⟨hp h.1, hp h.2⟩
    | RcvS cid A B m => exact ⟨hp h.1, hp h.2⟩
    | CN x => exact hp h
    | NG_RAN x => exact hp h
    | UE S c => exact ⟨supiOk_later hle h.1, hp h.2⟩
    | Ltk_sym S c d => obtain ⟨hs, K, hd, hk⟩ := h; exact ⟨supiOk_later hle hs, K, hd, seafOk_later hle hk⟩
    | Session_key S X d => obtain ⟨t, k, hd, hk⟩ := h; exact ⟨t, k, hd, hp hk⟩
    | Intermediate_key S R c d => obtain ⟨t, k, hd, hk⟩ := h; exact ⟨t, k, hd, hp hk⟩
    | PDU_Session p c S R => exact ⟨hp h.1, hp h.2.1, hi h.2.2⟩
    | St_1_SRAN R Kg C NH ncc p => exact ⟨hp h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_2_SRAN R Kg Ks T C ncc cid => exact ⟨hp h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2.1, hp h.2.2.2.2⟩
    | St_3_SRAN R Kg Ks T C ncc cid => exact ⟨hp h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2.1, hp h.2.2.2.2⟩
    | St_4_SRAN R Kg Ks T cid => exact hp h
    | St_5_SRAN R Kg Ks T cid => exact hp h
    | St_1_TRAN T R Ks C p ncc cid => exact ⟨hp h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_2_TRAN T R Ks C p ncc cid => exact ⟨hp h.1, hp h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_3_TRAN T R Ks C ncc cid => exact ⟨hp h.1, hp h.2.1, hp h.2.2⟩
    | St_4_TRAN T R Ks C NH ncc cid => exact ⟨hp h.1, hp h.2.1, hp h.2.2⟩
    | St_5_TRAN T R Ks C => exact hp h
    | Xn a b => exact ⟨hp h.1, hp h.2⟩
    | St_1_UE S guti K0 K Kamf Kg NH ncc R => exact ⟨hue h.1, hp h.2⟩
    | St_2_UE S guti K0 K Kamf Ks NH ncc R T => exact hue h
    | St_3_UE S guti K0 K Kamf Ks NH ncc R T => exact hue h
    | St_4_UE S guti K0 K Kamf Ks NH ncc R T => exact hue h
    | St_5_UE S guti K0 T c => exact ⟨supiOk_later hle h.1, hi h.2.1, hp h.2.2.1, hp h.2.2.2⟩
    | St_1_CN c K Kamf p NH ncc R => exact ⟨hp h.1, hp h.2.1, hp h.2.2⟩
    | St_2_CN c K Kamf p NH ncc R => exact ⟨hp h.1, hp h.2.1, hp h.2.2⟩
    | St_3_CN c K Kamf p NH ncc T => exact ⟨hp h.1, hp h.2⟩
    | St_4_CN c p T => exact hp h
    | N2 cid R c => exact hp h
    | N3 cid R c => exact hp h

/-- A UE's secrets, with its honest SUPI. -/
def secInv (d : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  (∀ K, d = ⟪pub "K_SEAF", K⟫ → ∃ S, seafOk S K tr ∧ LAction.user (Action.Honest S) ∈ acts) ∧
  (∀ S, d = ⟪pub "SUPI", S⟫ → supiOk S tr ∧ LAction.user (Action.Honest S) ∈ acts)

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Secret d => secInv d acts tr
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## Terms -/

theorem ek (xs : List Bytes) : app sig "KDF" xs = node "KDF" xs := app_free sig_known rfl (by decide)
theorem esenc (xs : List Bytes) : app sig "senc" xs = node "senc" xs := app_free sig_known rfl (by decide)
theorem kdf_role : AppRoles.role "KDF" = some .kdf := rfl

/-- A key derivation of values that satisfy their invariants is publishable (its label is public). -/
theorem kdfP {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    KDF(a, b).Publishable tr := by
  refine ⟨?_, ?_⟩
  · rw [ek]; exact (node_Invariant_kdf kdf_role (by decide) _ _).2 (by simp [ha, hb])
  · rw [ek, node_label_kdf kdf_role (by decide)]
    intro T _ _
    simp only [Label.isCorrupt_join]
    exact .inl trivial

theorem pair_inj' {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem union_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    union(a, b).Publishable tr :=
  app_publishable sig_known _ _ (by simp [ha, hb])

/-- An encryption of a publishable message is publishable (under any key). -/
theorem senc_pub {m k : Bytes} {tr : ProofTrace} (hm : m.Publishable tr) (hk : k.Invariant tr) :
    senc(m, k).Publishable tr := by
  rw [esenc]
  exact senc_publishable hm.1 hk (.inl ⟨publishable_canFlow hm _, trivial⟩)

/-- The message of a publishable encryption under a publishable key is publishable. -/
theorem senc_msg_pub {m k : Bytes} {tr : ProofTrace} (h : senc(m, k).Publishable tr)
    (hk : k.Publishable tr) : m.Publishable tr := by
  rw [esenc] at h
  obtain ⟨hm, h'⟩ := senc_inv h
  rcases h' with ⟨hc, -⟩ | ⟨hp, -⟩
  · exact ⟨hm, Label.canFlow_trans _ _ _ _ hc hk.2⟩
  · exact hp

theorem fresh_pub {x : Bytes} {tr : ProofTrace} (h : x.Invariant tr ∧ x.label tr = Label.pub ∧ x.HasUsage Usage.nothing tr) :
    x.Publishable tr := ⟨h.1, by rw [h.2.1]; exact Label.canFlow_refl _ _⟩

theorem lpub {x : Bytes} {tr tr' : ProofTrace} (hle : tr ≤ tr') (h : x.Publishable tr) : x.Publishable tr' :=
  Bytes.Publishable.mono_fast _ _ _ hle h

abbrev noL : (Bytes → Label) × Usage := (fun _ => Label.pub, Usage.nothing)


/-! ## The rules keep the invariant -/

theorem send_ok : RuleInvF send_secure (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.SndS σ.cid σ.A σ.B σ.m))) (by simp [send_secure])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, send_secure], fun tr' hle _ _ => ⟨?_, by simp [send_secure]⟩⟩
  intro c hc
  simp only [send_secure, List.mem_singleton] at hc
  subst hc
  exact FactInv.inv_later (Fact.Sec σ.cid σ.A σ.B σ.m) _ _ hle h1⟩

theorem receive_ok : RuleInvF receive_secure (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [receive_secure])
  simp only [Prem.fact, stateInv_user] at h1
  refine ⟨by simp [eventInv_mkInstance, receive_secure], fun tr' hle _ _ => ⟨?_, by simp [receive_secure]⟩⟩
  intro c hc
  simp only [receive_secure, List.mem_singleton] at hc
  subst hc
  exact FactInv.inv_later (Fact.RcvS σ.cid σ.A σ.B σ.m) _ _ hle h1⟩

theorem cin_ok : RuleInvF secureChannel_compromised_in (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.cid, σ.A, σ.B, σ.x⟫)) (by simp [secureChannel_compromised_in])
  simp only [Prem.fact, stateInv_In] at h1
  have hp := tuple_args_publishable sig_known rfl h1 (by simp)
  refine ⟨by simp [eventInv_mkInstance, secureChannel_compromised_in, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [secureChannel_compromised_in]⟩⟩
  intro c hc
  simp only [secureChannel_compromised_in, List.mem_singleton] at hc
  subst hc
  exact ⟨lpub hle (hp _ (by simp)), lpub hle (hp _ (by simp))⟩⟩

theorem cout_ok : RuleInvF secureChannel_compromised_out (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Sec σ.cid σ.A σ.B σ.m))) (by simp [secureChannel_compromised_out])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hc, hm⟩ := (h1 : σ.cid.Publishable tr ∧ σ.m.Publishable tr)
  refine ⟨by simp [eventInv_mkInstance, secureChannel_compromised_out, ActInv.inv], fun tr' hle _ _ =>
    ⟨by simp [secureChannel_compromised_out], ?_⟩⟩
  intro o ho
  simp only [secureChannel_compromised_out, List.mem_singleton] at ho
  subst ho
  exact lpub hle (tuple_pub (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hc, hm⟩))⟩

theorem initCN_ok : RuleInvF init_CN (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, init_CN, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := fresh_pub (lift3 hle (hfr 0 (by decide)))
  refine ⟨fun c hc => ?_, fun o ho => ?_⟩
  · simp only [init_CN, List.mem_singleton] at hc; subst hc; exact h0
  · simp only [init_CN, List.mem_singleton] at ho; subst ho; exact h0⟩

theorem initRAN_ok : RuleInvF init_RAN (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, init_RAN, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := fresh_pub (lift3 hle (hfr 0 (by decide)))
  refine ⟨fun c hc => ?_, fun o ho => ?_⟩
  · simp only [init_RAN, List.mem_singleton] at hc; subst hc; exact h0
  · simp only [init_RAN, List.mem_singleton] at ho; subst ho; exact h0⟩

theorem createUE_ok : RuleInvF create_UE (fun _ _ => (fun v => supiLabel v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.CN σ.CN_ID))) (by simp [create_UE])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : σ.CN_ID.Publishable tr := h1
  refine ⟨by simp [eventInv_mkInstance, create_UE, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [create_UE]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  intro c hc
  simp only [create_UE, List.mem_singleton] at hc
  subst hc
  exact ⟨⟨h0.1, h0.2.1⟩, lpub hle h1⟩⟩

/-- The labels of a UE's fresh values: its `K_SEAF`, and public ones. -/
def ueL (S : Bytes) (i : Nat) : (Bytes → Label) × Usage :=
  if i = 0 then (fun v => seafLabel S v, Usage.nothing) else noL

theorem initUE_ok : RuleInvF init_UE (fun σ i => ueL σ.SUPI i) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.UE σ.SUPI σ.CN_ID))) (by simp [init_UE])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hs1, hcn⟩ := (h1 : supiOk σ.SUPI tr ∧ σ.CN_ID.Publishable tr)
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = seafLabel σ.SUPI fr[0] ∧ fr[0].HasUsage Usage.nothing tr :=
    hfr 0 (by decide)
  have h1' : fr[1].Invariant tr ∧ fr[1].label tr = Label.pub ∧ fr[1].HasUsage Usage.nothing tr := hfr 1 (by decide)
  have h2' : fr[2].Invariant tr ∧ fr[2].label tr = Label.pub ∧ fr[2].HasUsage Usage.nothing tr := hfr 2 (by decide)
  have h3' : fr[3].Invariant tr ∧ fr[3].label tr = Label.pub ∧ fr[3].HasUsage Usage.nothing tr := hfr 3 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_UE, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [init_UE]⟩⟩
  have hs' := supiOk_later hle hs1
  have hk : seafOk σ.SUPI fr[0] tr' := ⟨Bytes.Invariant.mono_fast _ _ _ hle h0.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h0.1)]; exact h0.2.1⟩
  have hc := fresh_pub (lift3 hle h1')
  have hg := fresh_pub (lift3 hle h2')
  have hpd := fresh_pub (lift3 hle h3')
  have hamf := kdfP hk.1 hs'.1
  have hkg := kdfP hamf.1 (pub_publishable "MAX_NAS_COUNT" tr').1
  have hnh := kdfP hamf.1 hkg.1
  intro c hc'
  simp only [init_UE, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hs', fr[0], rfl, hk⟩
  · exact ⟨_, _, rfl, hamf⟩
  · exact ⟨_, _, rfl, hkg⟩
  · exact ⟨_, _, rfl, hnh⟩
  · exact ⟨hpd, lpub hle hcn, hs'.1⟩
  · exact ⟨hkg, hc, pub_publishable _ _, hpd⟩
  · exact ⟨⟨hs', hk, hk.1, hg, hamf, hkg⟩, hkg⟩
  · exact ⟨hamf, hpd, hnh⟩⟩

theorem connXn_ok : RuleInvF connect_networks_Xn (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.NG_RAN σ.SRAN_ID))) (by simp [connect_networks_Xn])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.NG_RAN σ.TRAN_ID))) (by simp [connect_networks_Xn])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.SRAN_ID.Publishable tr := h1
  have h2 : σ.TRAN_ID.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, connect_networks_Xn, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [connect_networks_Xn]⟩⟩
  intro c hc
  simp only [connect_networks_Xn, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨lpub hle h1, lpub hle h2⟩
  · exact ⟨lpub hle h2, lpub hle h1⟩⟩

theorem connN2_ok : RuleInvF connect_networks_N2_N3 (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ _
  refine ⟨by simp [eventInv_mkInstance, connect_networks_N2_N3, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [connect_networks_N2_N3]⟩⟩
  intro c hc
  simp only [connect_networks_N2_N3, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact fresh_pub (lift3 hle (hfr 0 (by decide)))
  · exact fresh_pub (lift3 hle (hfr 1 (by decide)))⟩

theorem revSupi_ok : RuleInvF reveal_supi (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym σ.SUPI σ.CN_ID ⟪pub "K_SEAF", σ.K_SEAF⟫)))
    (by simp [reveal_supi])
  simp only [Prem.fact, stateInv_user] at h1
  have hs1 : supiOk σ.SUPI tr := h1.1
  refine ⟨by simp [eventInv_mkInstance, reveal_supi, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [reveal_supi], ?_⟩⟩
  intro o ho
  simp only [reveal_supi, List.mem_singleton] at ho
  subst ho
  have hs' := supiOk_later hle hs1
  refine ⟨hs'.1, ?_⟩
  rw [hs'.2]
  intro T hT _
  exact ⟨tr.length, actionAt_later hT (actionAt_of_loggedAt hlog (by simp [reveal_supi]))⟩⟩

theorem revSeaf_ok : RuleInvF reveal_ltk_k_seaf (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.persistent (LFact.user (Fact.Ltk_sym σ.SUPI σ.CN_ID ⟪pub "K_SEAF", σ.K_SEAF⟫)))
    (by simp [reveal_ltk_k_seaf])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨-, K, hd, hk⟩ := (h1 : supiOk σ.SUPI tr ∧ ∃ K, ⟪pub "K_SEAF", σ.K_SEAF⟫ =
    ⟪pub "K_SEAF", K⟫ ∧ seafOk σ.SUPI K tr)
  obtain ⟨-, rfl⟩ := pair_inj' hd
  refine ⟨by simp [eventInv_mkInstance, reveal_ltk_k_seaf, ActInv.inv], fun tr' hle _ hlog =>
    ⟨by simp [reveal_ltk_k_seaf], ?_⟩⟩
  intro o ho
  simp only [reveal_ltk_k_seaf, List.mem_singleton] at ho
  subst ho
  have hk' := seafOk_later hle hk
  refine ⟨hk'.1, ?_⟩
  rw [hk'.2]
  intro T hT _
  exact ⟨tr.length, actionAt_later hT (actionAt_of_loggedAt hlog (by simp [reveal_ltk_k_seaf]))⟩⟩

theorem revAmf_ok : RuleInvF reveal_session_key_k_amf (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.CN_ID ⟪pub "K_AMF", σ.K_AMF⟫)))
    (by simp [reveal_session_key_k_amf])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨t, k, hd, hk⟩ := (h1 : ∃ t k, _ ∧ _)
  obtain ⟨-, rfl⟩ := pair_inj' hd
  refine ⟨by simp [eventInv_mkInstance, reveal_session_key_k_amf, ActInv.inv], fun tr' hle _ _ =>
    ⟨by simp [reveal_session_key_k_amf], ?_⟩⟩
  intro o ho
  simp only [reveal_session_key_k_amf, List.mem_singleton] at ho
  subst ho
  exact lpub hle hk⟩

theorem revGnb_ok : RuleInvF reveal_session_key_k_gnb (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Session_key σ.SUPI σ.RAN_ID ⟪pub "K_gNB", σ.K_gNB⟫)))
    (by simp [reveal_session_key_k_gnb])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨t, k, hd, hk⟩ := (h1 : ∃ t k, _ ∧ _)
  obtain ⟨-, rfl⟩ := pair_inj' hd
  refine ⟨by simp [eventInv_mkInstance, reveal_session_key_k_gnb, ActInv.inv], fun tr' hle _ _ =>
    ⟨by simp [reveal_session_key_k_gnb], ?_⟩⟩
  intro o ho
  simp only [reveal_session_key_k_gnb, List.mem_singleton] at ho
  subst ho
  exact lpub hle hk⟩

theorem revNh_ok : RuleInvF reveal_intermediate_key_nh (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Intermediate_key σ.SUPI σ.RAN_ID σ.CN_ID
    ⟪pub "NH", σ.NH⟫))) (by simp [reveal_intermediate_key_nh])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨t, k, hd, hk⟩ := (h1 : ∃ t k, _ ∧ _)
  obtain ⟨-, rfl⟩ := pair_inj' hd
  refine ⟨by simp [eventInv_mkInstance, reveal_intermediate_key_nh, ActInv.inv], fun tr' hle _ _ =>
    ⟨by simp [reveal_intermediate_key_nh], ?_⟩⟩
  intro o ho
  simp only [reveal_intermediate_key_nh, List.mem_singleton] at ho
  subst ho
  exact lpub hle hk⟩

theorem sranHkd_ok : RuleInvF sran_snd_ho_req_hkd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SRAN σ.SRAN_ID σ.K_gNB σ.C_RNTI σ.NH σ.NCC σ.PDU_SESSION_ID)))
    (by simp [sran_snd_ho_req_hkd])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Xn σ.SRAN_ID σ.TRAN_ID))) (by simp [sran_snd_ho_req_hkd])
  have h3 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [sran_snd_ho_req_hkd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  obtain ⟨hkg, hc, -, hp⟩ := (h1 : σ.K_gNB.Publishable tr ∧ _ ∧ _ ∧ _)
  have ht : σ.TRAN_ID.Publishable tr := (h2 : _ ∧ _).2
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, sran_snd_ho_req_hkd, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_snd_ho_req_hkd]⟩⟩
  have hks := kdfP (lpub hle hkg).1 (lpub hle ht).1
  intro c hc'
  simp only [sran_snd_ho_req_hkd, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact ⟨lpub hle hkg, lpub hle ht, lpub hle hc, lpub hle h3, lpub hle h0⟩
  · refine ⟨lpub hle h0, tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle ht, hks, lpub hle h3, lpub hle hc, lpub hle hp⟩)⟩⟩

theorem sranVkd_ok : RuleInvF sran_snd_ho_req_vkd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_SRAN σ.SRAN_ID σ.K_gNB σ.C_RNTI σ.NH σ.NCC σ.PDU_SESSION_ID)))
    (by simp [sran_snd_ho_req_vkd])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Xn σ.SRAN_ID σ.TRAN_ID))) (by simp [sran_snd_ho_req_vkd])
  have h3 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [sran_snd_ho_req_vkd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  obtain ⟨hkg, hc, hnh, hp⟩ := (h1 : σ.K_gNB.Publishable tr ∧ _ ∧ _ ∧ _)
  have ht : σ.TRAN_ID.Publishable tr := (h2 : _ ∧ _).2
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, sran_snd_ho_req_vkd, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_snd_ho_req_vkd]⟩⟩
  have hks := kdfP (lpub hle hnh).1 (lpub hle ht).1
  have hu := union_pub (lpub hle h3) (pub_publishable "1" tr')
  intro c hc'
  simp only [sran_snd_ho_req_vkd, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact ⟨lpub hle hkg, lpub hle ht, lpub hle hc, hu, lpub hle h0⟩
  · refine ⟨lpub hle h0, tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle ht, hks, hu, lpub hle hc, lpub hle hp⟩)⟩⟩

theorem tranRcv_ok : RuleInvF tran_rcv_ho_req_snd_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [tran_rcv_ho_req_snd_ack])
  have h3 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_Xn σ.SRAN_ID σ.TRAN_ID
    ⟪pub "ho_req", σ.TRAN_ID, σ.K_gNB_star, σ.NCC, σ.C_RNTI_current, σ.PDU_SESSION_ID⟫)))
    (by simp [tran_rcv_ho_req_snd_ack])
  have h4 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [tran_rcv_ho_req_snd_ack])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3 h4
  obtain ⟨hcid, hm⟩ := (h3 : σ.cid_Xn.Publishable tr ∧ _)
  have hparts := tuple_args_publishable sig_known rfl hm (by simp)
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_ho_req_snd_ack, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_rcv_ho_req_snd_ack]⟩⟩
  intro c hc
  simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨lpub hle (hparts _ (by simp)), lpub hle h0, lpub hle (hparts _ (by simp)), lpub hle hcid⟩
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h1
  · refine ⟨lpub hle hcid, tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle h4, lpub hle (hparts _ (by simp)), lpub hle h0⟩)⟩⟩

theorem sranAck_ok : RuleInvF sran_rcv_ho_req_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_SRAN σ.SRAN_ID σ.K_gNB σ.K_gNB_star σ.TRAN_ID σ.C_RNTI σ.NCC
    σ.cid_Xn))) (by simp [sran_rcv_ho_req_ack])
  have h2 := hprems (Prem.linear (LFact.user (Fact.RcvS σ.cid_Xn σ.TRAN_ID σ.SRAN_ID
    ⟪pub "ho_req_ack", σ.NCC, σ.C_RNTI, σ.C_RNTI_new⟫))) (by simp [sran_rcv_ho_req_ack])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hkg, ht, -, hncc, hcid⟩ := (h1 : σ.K_gNB.Publishable tr ∧ _ ∧ _ ∧ _ ∧ _)
  have hcn := tuple_args_publishable sig_known rfl (h2 : _ ∧ _).2 (by simp) σ.C_RNTI_new (by simp)
  refine ⟨by simp [eventInv_mkInstance, sran_rcv_ho_req_ack, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_rcv_ho_req_ack]⟩⟩
  intro c hc
  simp only [sran_rcv_ho_req_ack, List.mem_singleton] at hc
  subst hc
  exact ⟨lpub hle hkg, lpub hle ht, lpub hle hcn, lpub hle hncc, lpub hle hcid⟩⟩

theorem sranInit_ok : RuleInvF sran_snd_ran_init_and_sn_status_transfer (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_SRAN σ.SRAN_ID σ.K_gNB σ.K_gNB_star σ.TRAN_ID σ.C_RNTI_new
    σ.NCC σ.cid_Xn))) (by simp [sran_snd_ran_init_and_sn_status_transfer])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hkg, ht, hcn, hncc, hcid⟩ := (h1 : σ.K_gNB.Publishable tr ∧ _ ∧ _ ∧ _ ∧ _)
  refine ⟨by simp [eventInv_mkInstance, sran_snd_ran_init_and_sn_status_transfer, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [sran_snd_ran_init_and_sn_status_transfer, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact lpub hle hcid
    · exact ⟨lpub hle hcid, by simpa [tuple] using pub_publishable "sn_status_transfer" tr'⟩
  · intro o ho
    simp only [sran_snd_ran_init_and_sn_status_transfer, List.mem_singleton] at ho
    subst ho
    exact senc_pub (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle ht, lpub hle hncc, lpub hle hcn⟩)) (lpub hle hkg).1⟩

theorem ueHkd_ok : RuleInvF ue_rcv_ran_init_hkd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB
    σ.NH σ.NCC σ.SRAN_ID))) (by simp [ue_rcv_ran_init_hkd])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "ho_init", σ.TRAN_ID, σ.NCC, σ.C_RNTI_new⟫,
    σ.K_gNB))) (by simp [ue_rcv_ran_init_hkd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3
  obtain ⟨⟨hs1, hk, hk0, hg, hamf, hkg⟩, hnh⟩ := (h1 : ueSt σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB tr ∧ _)
  have hm := senc_msg_pub h3 hkg
  have ht := tuple_args_publishable sig_known rfl hm (by simp) σ.TRAN_ID (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [ue_rcv_ran_init_hkd]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_ran_init_hkd, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
  · have hks := kdfP (lpub hle hkg).1 (lpub hle ht).1
    intro c hc
    simp only [ue_rcv_ran_init_hkd, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨supiOk_later hle hs1, seafOk_later hle hk, Bytes.Invariant.mono_fast _ _ _ hle hk0, lpub hle hg,
        lpub hle hamf, hks⟩
    · exact ⟨_, _, rfl, hks⟩⟩

theorem ueVkd_ok : RuleInvF ue_rcv_ran_init_vkd (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB
    σ.NH σ.NCC σ.SRAN_ID))) (by simp [ue_rcv_ran_init_vkd])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "ho_init", σ.TRAN_ID,
    union(σ.NCC, pub "1"), σ.C_RNTI_new⟫, σ.K_gNB))) (by simp [ue_rcv_ran_init_vkd])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h3
  obtain ⟨⟨hs1, hk, hk0, hg, hamf, hkg⟩, hnh⟩ := (h1 : ueSt σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB tr ∧ _)
  have hm := senc_msg_pub h3 hkg
  have ht := tuple_args_publishable sig_known rfl hm (by simp) σ.TRAN_ID (by simp)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [ue_rcv_ran_init_vkd]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_ran_init_vkd, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    exact ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
  · have hnf := kdfP (lpub hle hamf).1 (lpub hle hnh).1
    have hks := kdfP hnf.1 (lpub hle ht).1
    intro c hc
    simp only [ue_rcv_ran_init_vkd, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨supiOk_later hle hs1, seafOk_later hle hk, Bytes.Invariant.mono_fast _ _ _ hle hk0, lpub hle hg,
        lpub hle hamf, hks⟩
    · exact ⟨_, _, rfl, hks⟩⟩

theorem ueCompl_ok : RuleInvF ue_snd_ran_completion (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF
    σ.K_gNB_star σ.NH σ.NCC σ.SRAN_ID σ.TRAN_ID))) (by simp [ue_snd_ran_completion])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ueSt σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star tr := h1
  refine ⟨by simp [eventInv_mkInstance, ue_snd_ran_completion, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_snd_ran_completion, List.mem_singleton] at hc
    subst hc
    exact FactInv.inv_later (Fact.St_2_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF
      σ.K_gNB_star σ.NH σ.NCC σ.SRAN_ID σ.TRAN_ID) _ _ hle h1
  · intro o ho
    simp only [ue_snd_ran_completion, List.mem_singleton] at ho
    subst ho
    exact senc_pub (by simpa [tuple] using pub_publishable "RRCReconfigurationComplete" tr') (lpub hle h1.2.2.2.2.2).1⟩

theorem tranSn_ok : RuleInvF tran_rcv_sn_status_transfer_and_ran_completion (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI
    σ.PDU_SESSION_ID σ.NCC σ.cid_Xn))) (by simp [tran_rcv_sn_status_transfer_and_ran_completion])
  have h2 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [tran_rcv_sn_status_transfer_and_ran_completion])
  simp only [Prem.fact, stateInv_user] at h1 h2
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_sn_status_transfer_and_ran_completion, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [tran_rcv_sn_status_transfer_and_ran_completion]⟩⟩
  intro c hc
  simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · obtain ⟨a, b, d, e⟩ := (h1 : _ ∧ _ ∧ _ ∧ _)
    exact ⟨lpub hle a, lpub hle b, lpub hle d, lpub hle e⟩
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h2⟩

theorem tranN2_ok : RuleInvF tran_snd_n2_path_switch_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI
    σ.PDU_SESSION_ID σ.NCC σ.cid_Xn))) (by simp [tran_snd_n2_path_switch_req])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [tran_snd_n2_path_switch_req])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨a, b, d, e⟩ := (h1 : σ.K_gNB_star.Publishable tr ∧ σ.C_RNTI.Publishable tr ∧ _ ∧ _)
  have h2 : σ.cid_N2.Publishable tr := h2
  refine ⟨by simp [eventInv_mkInstance, tran_snd_n2_path_switch_req, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_snd_n2_path_switch_req]⟩⟩
  intro c hc
  simp only [tran_snd_n2_path_switch_req, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨lpub hle a, lpub hle b, lpub hle e⟩
  · exact ⟨lpub hle h2, tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle d⟩)⟩⟩

theorem cnN2_ok : RuleInvF cn_rcv_n2_path_switch_req_snd_n3_end_marker (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_1_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.PDU_SESSION_ID σ.NH σ.NCC
    σ.SRAN_ID))) (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
  have h2 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
  have h4 := hprems (Prem.persistent (LFact.user (Fact.N3 σ.cid_N3 σ.SRAN_ID σ.CN_ID)))
    (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
  simp only [Prem.fact, stateInv_user] at h1 h2 h4
  have h4 : σ.cid_N3.Publishable tr := h4
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_n2_path_switch_req_snd_n3_end_marker, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker]⟩⟩
  intro c hc
  simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · obtain ⟨a, b, d⟩ := (h1 : _ ∧ _ ∧ _)
    exact ⟨lpub hle a, lpub hle b, lpub hle d⟩
  · exact ⟨lpub hle h4, by simpa [tuple] using pub_publishable "n3_end_marker" tr'⟩
  · exact FactInv.inv_later (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID) _ _ hle h2⟩

theorem sranN3_ok : RuleInvF sran_fwd_n3_end_marker (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_SRAN σ.SRAN_ID σ.K_gNB σ.K_gNB_star σ.TRAN_ID σ.cid_Xn)))
    (by simp [sran_fwd_n3_end_marker])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : σ.cid_Xn.Publishable tr := h1
  refine ⟨by simp [eventInv_mkInstance, sran_fwd_n3_end_marker, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [sran_fwd_n3_end_marker]⟩⟩
  intro c hc
  simp only [sran_fwd_n3_end_marker, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact lpub hle h1
  · exact ⟨lpub hle h1, by simpa [tuple] using pub_publishable "n3_end_marker" tr'⟩⟩

theorem cnAck_ok : RuleInvF cn_snd_n2_path_switch_req_ack (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_2_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.PDU_SESSION_ID σ.NH σ.NCC
    σ.SRAN_ID))) (by simp [cn_snd_n2_path_switch_req_ack])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [cn_snd_n2_path_switch_req_ack])
  have h3 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.SRAN_ID)))
    (by simp [cn_snd_n2_path_switch_req_ack])
  have h5 := hprems (Prem.linear (LFact.In σ.NCC)) (by simp [cn_snd_n2_path_switch_req_ack])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3 h5
  obtain ⟨hamf, -, hnh⟩ := (h1 : σ.K_AMF.Publishable tr ∧ _ ∧ _)
  have h2 : σ.cid_N2.Publishable tr := h2
  obtain ⟨-, hcn, hs1⟩ := (h3 : σ.PDU_SESSION_ID.Publishable tr ∧ _ ∧ _)
  have h0 := fresh_pub (hfr 0 (by decide))
  refine ⟨by simp [eventInv_mkInstance, cn_snd_n2_path_switch_req_ack, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [cn_snd_n2_path_switch_req_ack]⟩⟩
  have hnf := kdfP (lpub hle hamf).1 (lpub hle hnh).1
  have hu := union_pub (lpub hle h5) (pub_publishable "1" tr')
  intro c hc
  simp only [cn_snd_n2_path_switch_req_ack, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨lpub hle hamf, lpub hle h0⟩
  · exact ⟨_, _, rfl, hnf⟩
  · exact ⟨lpub hle h0, lpub hle hcn, Bytes.Invariant.mono_fast _ _ _ hle hs1⟩
  · exact ⟨lpub hle h2, tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, hnf, hu⟩)⟩⟩

theorem tranRel_ok : RuleInvF tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI σ.NCC
    σ.cid_Xn))) (by simp [tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨a, b, d⟩ := (h1 : σ.K_gNB_star.Publishable tr ∧ σ.C_RNTI.Publishable tr ∧ σ.cid_Xn.Publishable tr)
  refine ⟨by simp [eventInv_mkInstance, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources,
    ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources]⟩⟩
  intro c hc
  simp only [tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨lpub hle a, lpub hle b, lpub hle d⟩
  · exact ⟨lpub hle d, by simpa [tuple] using pub_publishable "release_resources" tr'⟩⟩

theorem sranRel_ok : RuleInvF sran_receve_release_resources (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, sran_receve_release_resources, ActInv.inv], fun tr' hle _ _ =>
    ⟨by simp [sran_receve_release_resources], by simp [sran_receve_release_resources]⟩⟩⟩

theorem ueReg_ok : RuleInvF ue_snd_registration_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF
    σ.K_gNB_star σ.NH σ.NCC σ.SRAN_ID σ.TRAN_ID))) (by simp [ue_snd_registration_req])
  simp only [Prem.fact, stateInv_user] at h1
  have h1 : ueSt σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star tr := h1
  refine ⟨by simp [eventInv_mkInstance, ue_snd_registration_req, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [ue_snd_registration_req, List.mem_singleton] at hc
    subst hc
    exact FactInv.inv_later (Fact.St_3_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF
      σ.K_gNB_star σ.NH σ.NCC σ.SRAN_ID σ.TRAN_ID) _ _ hle h1
  · intro o ho
    simp only [ue_snd_registration_req, List.mem_singleton] at ho
    subst ho
    exact senc_pub (tuple_pub (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨pub_publishable _ _, lpub hle h1.2.2.2.1⟩)) (lpub hle h1.2.2.2.2.2).1⟩

theorem tranReg_ok : RuleInvF tran_fwd_registration_req (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI σ.NH σ.NCC
    σ.cid_Xn))) (by simp [tran_fwd_registration_req])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.N2 σ.cid_N2 σ.TRAN_ID σ.CN_ID)))
    (by simp [tran_fwd_registration_req])
  have h3 := hprems (Prem.linear (LFact.In senc(⟪pub "MRU", σ.«5G_GUTI»⟫, σ.K_gNB_star)))
    (by simp [tran_fwd_registration_req])
  simp only [Prem.fact, stateInv_user, stateInv_In] at h1 h2 h3
  obtain ⟨hks, hc, -⟩ := (h1 : σ.K_gNB_star.Publishable tr ∧ σ.C_RNTI.Publishable tr ∧ _)
  have h2 : σ.cid_N2.Publishable tr := h2
  have hm := senc_msg_pub h3 hks
  refine ⟨by simp [eventInv_mkInstance, tran_fwd_registration_req, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [tran_fwd_registration_req]⟩⟩
  intro c hc'
  simp only [tran_fwd_registration_req, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · exact lpub hle hc
  · exact ⟨lpub hle h2, lpub hle hm⟩⟩

theorem cnReg_ok : RuleInvF cn_rcv_registration_req_registration_accept (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_3_CN σ.CN_ID σ.K_SEAF σ.K_AMF σ.PDU_SESSION_ID σ.NH σ.NCC
    σ.TRAN_ID))) (by simp [cn_rcv_registration_req_registration_accept])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hamf, hp⟩ := (h1 : σ.K_AMF.Publishable tr ∧ σ.PDU_SESSION_ID.Publishable tr)
  refine ⟨by simp [eventInv_mkInstance, cn_rcv_registration_req_registration_accept, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [cn_rcv_registration_req_registration_accept, List.mem_singleton] at hc
    subst hc
    exact lpub hle hp
  · intro o ho
    simp only [cn_rcv_registration_req_registration_accept, List.mem_singleton] at ho
    subst ho
    exact senc_pub (by simpa [tuple] using pub_publishable "registration_accept" tr') (lpub hle hamf).1⟩

theorem ueAccept_ok : RuleInvF ue_rcv_registration_accept (fun _ _ => noL) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_4_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF
    σ.K_gNB_star σ.NH σ.NCC σ.SRAN_ID σ.TRAN_ID))) (by simp [ue_rcv_registration_accept])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.UE σ.SUPI σ.CN_ID))) (by simp [ue_rcv_registration_accept])
  simp only [Prem.fact, stateInv_user] at h1 h2
  obtain ⟨hs1, hk, hk0, hg, -, -⟩ := (h1 : ueSt σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.K_SEAF σ.K_AMF σ.K_gNB_star tr)
  have hcn : σ.CN_ID.Publishable tr := (h2 : _ ∧ _).2
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [ue_rcv_registration_accept]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [ue_rcv_registration_accept, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · refine ⟨fun K h => ?_, fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
      obtain ⟨-, rfl⟩ := pair_inj' h
      exact ⟨σ.SUPI, hk, by simp [ue_rcv_registration_accept]⟩
    · exact ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
    · exact ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide))⟩
    · refine ⟨fun _ h => absurd (pair_inj' h).1 (pub_ne (by decide)), fun S h => ?_⟩
      obtain ⟨-, rfl⟩ := pair_inj' h
      exact ⟨hs1, by simp [ue_rcv_registration_accept]⟩
  · intro c hc
    simp only [ue_rcv_registration_accept, List.mem_singleton] at hc
    subst hc
    exact ⟨supiOk_later hle hs1, Bytes.Invariant.mono_fast _ _ _ hle hk0, lpub hle hg, lpub hle hcn⟩⟩

theorem nextHo_ok : RuleInvF init_next_handover (fun σ _ => (fun v => seafLabel σ.SUPI v, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.St_5_TRAN σ.TRAN_ID σ.SRAN_ID σ.K_gNB_star σ.C_RNTI)))
    (by simp [init_next_handover])
  have h2 := hprems (Prem.linear (LFact.user (Fact.St_5_UE σ.SUPI σ.«5G_GUTI» σ.K_SEAF_initial σ.TRAN_ID σ.CN_ID)))
    (by simp [init_next_handover])
  have h3 := hprems (Prem.linear (LFact.user (Fact.St_4_CN σ.CN_ID σ.PDU_SESSION_ID σ.TRAN_ID)))
    (by simp [init_next_handover])
  have h4 := hprems (Prem.linear (LFact.user (Fact.PDU_Session σ.PDU_SESSION_ID σ.CN_ID σ.SUPI σ.TRAN_ID)))
    (by simp [init_next_handover])
  simp only [Prem.fact, stateInv_user] at h1 h2 h3 h4
  have hc : σ.C_RNTI.Publishable tr := h1
  obtain ⟨hs1, hk0, hg, hcn⟩ := (h2 : supiOk σ.SUPI tr ∧ _ ∧ _ ∧ _)
  have hp : σ.PDU_SESSION_ID.Publishable tr := h3
  have h0 : fr[0].Invariant tr ∧ fr[0].label tr = seafLabel σ.SUPI fr[0] ∧ fr[0].HasUsage Usage.nothing tr :=
    hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, init_next_handover, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [init_next_handover]⟩⟩
  have hs' := supiOk_later hle hs1
  have hk : seafOk σ.SUPI fr[0] tr' := ⟨Bytes.Invariant.mono_fast _ _ _ hle h0.1,
    by rw [← Bytes.label.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ h0.1)]; exact h0.2.1⟩
  have hamf := kdfP hk.1 hs'.1
  have hkg := kdfP hamf.1 (pub_publishable "MAX_NAS_COUNT" tr').1
  have hnh := kdfP hamf.1 hkg.1
  intro c hc'
  simp only [init_next_handover, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hs', fr[0], rfl, hk⟩
  · exact ⟨_, _, rfl, hamf⟩
  · exact ⟨_, _, rfl, hkg⟩
  · exact ⟨_, _, rfl, hnh⟩
  · exact ⟨lpub hle hp, lpub hle hcn, hs'.1⟩
  · exact ⟨hkg, lpub hle hc, hnh, lpub hle hp⟩
  · exact ⟨⟨hs', hk, Bytes.Invariant.mono_fast _ _ _ hle hk0, lpub hle hg, hamf, hkg⟩, hkg⟩
  · exact ⟨hamf, lpub hle hp, hnh⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvU r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, send_ok.toU⟩
  · exact ⟨_, receive_ok.toU⟩
  · exact ⟨_, cin_ok.toU⟩
  · exact ⟨_, cout_ok.toU⟩
  · exact ⟨_, initCN_ok.toU⟩
  · exact ⟨_, initRAN_ok.toU⟩
  · exact ⟨_, createUE_ok.toU⟩
  · exact ⟨_, initUE_ok.toU⟩
  · exact ⟨_, connXn_ok.toU⟩
  · exact ⟨_, connN2_ok.toU⟩
  · exact ⟨_, revSupi_ok.toU⟩
  · exact ⟨_, revSeaf_ok.toU⟩
  · exact ⟨_, revAmf_ok.toU⟩
  · exact ⟨_, revGnb_ok.toU⟩
  · exact ⟨_, revNh_ok.toU⟩
  · exact ⟨_, sranHkd_ok.toU⟩
  · exact ⟨_, sranVkd_ok.toU⟩
  · exact ⟨_, tranRcv_ok.toU⟩
  · exact ⟨_, sranAck_ok.toU⟩
  · exact ⟨_, sranInit_ok.toU⟩
  · exact ⟨_, ueHkd_ok.toU⟩
  · exact ⟨_, ueVkd_ok.toU⟩
  · exact ⟨_, ueCompl_ok.toU⟩
  · exact ⟨_, tranSn_ok.toU⟩
  · exact ⟨_, tranN2_ok.toU⟩
  · exact ⟨_, cnN2_ok.toU⟩
  · exact ⟨_, sranN3_ok.toU⟩
  · exact ⟨_, cnAck_ok.toU⟩
  · exact ⟨_, tranRel_ok.toU⟩
  · exact ⟨_, sranRel_ok.toU⟩
  · exact ⟨_, ueReg_ok.toU⟩
  · exact ⟨_, tranReg_ok.toU⟩
  · exact ⟨_, cnReg_ok.toU⟩
  · exact ⟨_, ueAccept_ok.toU⟩
  · exact ⟨_, nextHo_ok.toU⟩

/-! ## The secrecy lemmas -/

/-- **`secret_supi`**: a known SUPI was revealed to the UE itself, which is honest. -/
theorem secret_supi_proof : secret_supi := by
  rintro tr h - - s i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨hs, hS⟩ := hsec.2 s rfl
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K s : LAction Action)
  · obtain ⟨j, hj⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji), ← label_trP (Bytes.wellFormed_of_invariant _ _ hs.1),
      hs.2] at hjc
    obtain ⟨k, hk⟩ := hjc
    exact .inr ⟨s, k, hk, ri, hri, hS⟩
  · exact .inl hK

/-- **`secret_k_seaf`**: a known `K_SEAF` was revealed to its UE, which is honest. -/
theorem secret_k_seaf_proof : secret_k_seaf := by
  rintro tr h - - p i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, -, hsec⟩ := act_inv hinv hi
  obtain ⟨S, hk, hS⟩ := hsec.1 p rfl
  by_cases hK : ∃ j, ActionAt trP.erase j (LAction.K p : LAction Action)
  · obtain ⟨j, hj⟩ := hK
    obtain ⟨hji, hjc⟩ := known_corrupt hinv hj
    rw [label_trP (Bytes.wellFormed_of_invariant _ _ hji), ← label_trP (Bytes.wellFormed_of_invariant _ _ hk.1),
      hk.2] at hjc
    obtain ⟨k, hk'⟩ := hjc
    exact .inr ⟨S, k, hk', ri, hri, hS⟩
  · exact .inl hK

end «5G_xn_handover»
