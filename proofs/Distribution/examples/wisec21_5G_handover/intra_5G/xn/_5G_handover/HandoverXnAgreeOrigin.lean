/-
  Shared origin and linearity lemmas for the two injective-agreement proofs of
  `examples/wisec21-5G-handover/intra-5G/xn/5G_handover.spthy`:
  `injectiveagreement_ue_tran_k_gnb` and `injectiveagreement_tran_ue_k_gnb`.
-/
import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnKeyInv

open DY Tamarin
open Tamarin.Notation

namespace «5G_xn_handover»

namespace KeyInv

section AgreeOrigin

variable {es : List (Entry Fact Action)}

/-- `union(pub a, pub b)` is a `union`-node, hence never equal to a public constant. -/
theorem union_pub_ne_pub {a b c : String} : union(pub a, pub b) ≠ pub c := by
  have hua : unionArgs (pub a) = [pub a] := by
    unfold unionArgs pub
    rw [bytes_disjoint.app_lit]
  have hub : unionArgs (pub b) = [pub b] := by
    unfold unionArgs pub
    rw [bytes_disjoint.app_lit]
  have hms : sig.multiset = true := rfl
  have hmk : union(pub a, pub b) = mkUnion [pub a, pub b] := by
    unfold Tamarin.app; simp [hms]
  intro he
  rw [hmk] at he
  unfold mkUnion at he
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hua, hub, List.cons_append,
    List.nil_append] at he
  have hlen : ([pub a, pub b].mergeSort (fun x y => compare x y != .gt)).length = 2 := by
    simp; split <;> rfl
  match hm : [pub a, pub b].mergeSort (fun x y => compare x y != .gt), hlen with
  | [x, y], _ =>
    rw [hm] at he
    have hp := isPub_pub c
    rw [← he] at hp
    simp [isPub, bytes_disjoint.lit_node] at hp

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

private theorem step_concl_get {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars}
    {hs : List Nat} (hstep : StepAt rules es pre r σ hs) (c : Nat)
    (hc : c < (r.concs σ (freshVec pre.length r.nFresh)).length) :
    es[pre.length + r.nFresh + 1 + c]? =
      some (.st (.user (r.concs σ (freshVec pre.length r.nFresh))[c])) :=
  hstep.conc c hc

/-! ### PDU_Session argument constancy -/

theorem pdu_create_step (hes : ReachableE rules es) {a : Nat} {p q : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.CreatePDUSession p q))) :
    ∃ (pre : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat) (k : Nat)
      (_ : k < r.nFresh), StepAt rules es pre r σ hs ∧ a = pre.length + r.nFresh ∧
      p = freshValue (pre.length + k) 32 ∧
      Action.CreatePDUSession p q ∈ r.actions σ (freshVec pre.length r.nFresh) ∧
      ∀ q', Action.CreatePDUSession p q' ∈ r.actions σ (freshVec pre.length r.nFresh) → q' = q := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hact; done)
  · have hact' := hact
    simp only [init_UE, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, init_UE, σ, hs, 3, by decide, hstep, rfl, freshVec_get _ _ _ _, hact, fun q' hq' => ?_⟩
    simpa [init_UE] using hq'
  · have hact' := hact
    simp only [cn_snd_n2_path_switch_req_ack, List.mem_cons, Action.CreatePDUSession.injEq, reduceCtorEq,
      List.not_mem_nil, or_false] at hact'
    obtain ⟨rfl, rfl⟩ := hact'
    refine ⟨pre, cn_snd_n2_path_switch_req_ack, σ, hs, 0, by decide, hstep, rfl, freshVec_get _ _ _ _,
      hact, fun q' hq' => ?_⟩
    simpa [cn_snd_n2_path_switch_req_ack] using hq'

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
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, List.mem_cons, Fact.PDU_Session.injEq,
      reduceCtorEq, false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 1 (by simp [cn_rcv_n2_path_switch_req_snd_n3_end_marker])
    simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hf'
    exact ih t' (by omega) hf'
  · simp only [cn_snd_n2_path_switch_req_ack, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq,
      false_or, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    exact ⟨_, act_of_step hstep (by simp [cn_snd_n2_path_switch_req_ack])⟩
  · simp only [init_next_handover, List.mem_cons, Fact.PDU_Session.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    obtain ⟨t', hlt, hf'⟩ := prem_get hstep 3 (by simp [init_next_handover])
    simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at hf'
    exact ih t' (by omega) hf'

/-- Two stored `PDU_Session` facts with the same session ID carry the same `(CN, SUPI, RAN)` triple. -/
theorem pdu_args_eq (hes : ReachableE rules es) {t1 t2 : Nat} {p c1 s1 x1 c2 s2 x2 : Bytes}
    (h1 : es[t1]? = some (.st (.user (Fact.PDU_Session p c1 s1 x1))))
    (h2 : es[t2]? = some (.st (.user (Fact.PDU_Session p c2 s2 x2)))) :
    c1 = c2 ∧ s1 = s2 ∧ x1 = x2 := by
  obtain ⟨j1, hj1⟩ := pdu_created hes t1 h1
  obtain ⟨j2, hj2⟩ := pdu_created hes t2 h2
  obtain ⟨pre, R, σ, hs, k, hk, hst, -, hp, -, hq⟩ := pdu_create_step hes hj1
  obtain ⟨pre', R', σ', hs', k', hk', hst', -, hp', hm', -⟩ := pdu_create_step hes hj2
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

/-- A stored `RcvS` was produced by `receive_secure`, consuming a stored `Sec` at `linear[0]`. -/
theorem rcvs_sec (hes : ReachableE rules es) {r : Nat} {cid A B m : Bytes}
    (hu : es[r]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    ∃ (ev : Nat) (ri : RuleInstance Action) (s : Nat), es[ev]? = some (.ev ri) ∧ ri.linear[0]? = some s ∧
      es[s]? = some (.st (.user (Fact.Sec cid A B m))) ∧ r = ev + 1 := by
  obtain ⟨pre, r', σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  simp only [receive_secure, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [receive_secure] using this
  match hs, hln with
  | [u0], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu0
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.RcvS.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨pre.length + receive_secure.nFresh, _, u0, hstep.event,
        by simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear], hu0, rfl⟩

/-- A stored `Sec(cid, A, B, m)` came from `send_secure` consuming `SndS` at `linear[0]`, or was
    injected via `secureChannel_compromised_in` (logging `Rev(A, "secureChannel")` and requiring
    attacker knowledge of `⟨cid, A, B, m⟩`). -/
theorem sec_src (hes : ReachableE rules es) {s : Nat} {cid A B m : Bytes}
    (hs0 : es[s]? = some (.st (.user (Fact.Sec cid A B m)))) :
    (∃ (ev : Nat) (ri : RuleInstance Action) (x : Nat), es[ev]? = some (.ev ri) ∧ ri.linear[0]? = some x ∧
      es[x]? = some (.st (.user (Fact.SndS cid A B m))) ∧ s = ev + 1) ∨
    ((∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev A (pub "secureChannel")))) ∧
      ∃ k1, ActionAt (build es) k1 (LAction.K ⟪cid, A, B, m⟫ : LAction Action)) := by
  obtain ⟨pre, r', σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hs0
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  · simp only [send_secure, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 1 := by have := hstep.checks.1; simpa [send_secure] using this
    match hs, hln with
    | [u0], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [send_secure]))
      simp only [send_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hu0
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
      simp only [secureChannel_compromised_in, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, Prem.fact] at hu0
      match c, hc with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Fact.Sec.injEq] at hf
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
        obtain ⟨p0, hp0, -, -, -⟩ := in_origin hes hu0
        refine .inr ⟨⟨_, act_of_step hstep (by simp [secureChannel_compromised_in])⟩, p0.length, ?_⟩
        rw [actionAt_build trace_disjoint]
        refine ⟨isendInst ⟪σ.cid, σ.A, σ.B, σ.x⟫, ?_, by simp [isendInst]⟩
        rw [getElem?_of_prefix hp0 (by simp)]
        simp

theorem rcvs_origin (hes : ReachableE rules es) {r : Nat} {cid A B m : Bytes}
    (hu : es[r]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    (∃ x : Nat, es[x]? = some (.st (.user (Fact.SndS cid A B m)))) ∨
    ((∃ k0, ActionAt (build es) k0 (LAction.user (Action.Rev A (pub "secureChannel")))) ∧
      ∃ k1, ActionAt (build es) k1 (LAction.K ⟪cid, A, B, m⟫ : LAction Action)) := by
  obtain ⟨-, -, s, -, -, hs0, -⟩ := rcvs_sec hes hu
  rcases sec_src hes hs0 with ⟨-, -, x, -, -, hx, -⟩ | h
  · exact .inl ⟨x, hx⟩
  · exact .inr h

/-! ### UE and S-RAN state origins -/

/-- A stored `St_1_UE` comes from `init_UE` or `init_next_handover` (conclusion `6`, `fr[0] = K_SEAF`). -/
theorem st1ue_origin (hes : ReachableE rules es) {u : Nat} {S guti K0 K Kamf Kg NH ncc R : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_UE S guti K0 K Kamf Kg NH ncc R)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat),
      StepAt rules es p r σ hs ∧ (r = init_UE ∨ r = init_next_handover) ∧
      K = freshValue (p.length + 0) 32 ∧ Kamf = KDF K S ∧ Kg = KDF Kamf MAX ∧
      NH = Kg ∧ ncc = pub "0" ∧ u = p.length + r.nFresh + 1 + 6 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  · simp only [init_UE, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 6, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_UE.injEq] at hf
      obtain ⟨rfl, rfl, rfl, h4, h5, h6, h7, h8, rfl⟩ := hf
      refine ⟨pre, init_UE, σ, hs, hstep, .inl rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [← h4]; exact freshVec_get _ _ 0 (by decide)
      · rw [← h5, ← h4]
      · rw [← h6, ← h5]
      · rw [← h7, ← h6]
      · exact h8.symm
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ => simp at hf
  · simp only [init_next_handover, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 6, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_UE.injEq] at hf
      obtain ⟨rfl, rfl, rfl, h4, h5, h6, h7, h8, rfl⟩ := hf
      refine ⟨pre, init_next_handover, σ, hs, hstep, .inr rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [← h4]; exact freshVec_get _ _ 0 (by decide)
      · rw [← h5, ← h4]
      · rw [← h6, ← h5]
      · rw [← h7, ← h6]
      · exact h8.symm
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ => simp at hf

/-- A stored `St_1_SRAN` comes from `init_UE` or `init_next_handover` (conclusion `5`), alongside
    `PDU_Session` (conclusion `4`) and `St_1_UE` (conclusion `6`) for the same `K_SEAF = fr[0]`. -/
theorem st1sran_origin (hes : ReachableE rules es) {u : Nat} {R Kg C NH ncc pdu : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_SRAN R Kg C NH ncc pdu)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat)
      (K S CN guti K0 : Bytes),
      StepAt rules es p r σ hs ∧
      ((r = init_UE ∧ NH = pub "0") ∨ (r = init_next_handover ∧ NH = KDF (KDF K S) Kg)) ∧
      K = freshValue (p.length + 0) 32 ∧ Kg = KDF (KDF K S) MAX ∧ ncc = pub "0" ∧
      u = p.length + r.nFresh + 1 + 5 ∧
      es[p.length + r.nFresh + 1 + 4]? = some (.st (.user (Fact.PDU_Session pdu CN S R))) ∧
      es[p.length + r.nFresh + 1 + 6]? =
        some (.st (.user (Fact.St_1_UE S guti K0 K (KDF K S) Kg Kg (pub "0") R))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  · simp only [init_UE, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 5, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_SRAN.injEq] at hf
      obtain ⟨rfl, h2, rfl, h4, h5, rfl⟩ := hf
      have hc4 := step_concl_get hstep 4 (by simp [init_UE])
      have hc6 := step_concl_get hstep 6 (by simp [init_UE])
      simp only [init_UE, List.getElem_cons_succ, List.getElem_cons_zero] at hc4 hc6
      refine ⟨pre, init_UE, σ, hs, (freshVec pre.length init_UE.nFresh)[0], σ.SUPI, σ.CN_ID,
        (freshVec pre.length init_UE.nFresh)[2], (freshVec pre.length init_UE.nFresh)[0],
        hstep, .inl ⟨rfl, by rw [← h4]⟩, freshVec_get _ _ 0 (by decide), ?_, ?_, rfl, hc4, ?_⟩
      · rw [← h2]; rfl
      · exact h5.symm
      · rw [← h2]; exact hc6
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ => simp at hf
  · simp only [init_next_handover, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 5, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.St_1_SRAN.injEq] at hf
      obtain ⟨rfl, h2, rfl, h4, h5, rfl⟩ := hf
      have hc4 := step_concl_get hstep 4 (by simp [init_next_handover])
      have hc6 := step_concl_get hstep 6 (by simp [init_next_handover])
      simp only [init_next_handover, List.getElem_cons_succ, List.getElem_cons_zero] at hc4 hc6
      refine ⟨pre, init_next_handover, σ, hs, (freshVec pre.length init_next_handover.nFresh)[0],
        σ.SUPI, σ.CN_ID, σ.«5G_GUTI», σ.K_SEAF_initial, hstep,
        .inr ⟨rfl, by rw [← h4, ← h2]; rfl⟩, freshVec_get _ _ 0 (by decide), ?_, ?_, rfl, hc4, ?_⟩
      · rw [← h2]; rfl
      · exact h5.symm
      · rw [← h2]; exact hc6
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ => simp at hf

theorem st3sran_origin (hes : ReachableE rules es) {u : Nat} {R Kg Ks T Cn ncc cid : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_3_SRAN R Kg Ks T Cn ncc cid)))) :
    ∃ (u0 u1 : Nat) (Co : Bytes),
      es[u0]? = some (.st (.user (Fact.St_2_SRAN R Kg Ks T Co ncc cid))) ∧
      es[u1]? = some (.st (.user (Fact.RcvS cid T R ⟪pub "ho_req_ack", ncc, Co, Cn⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  simp only [sran_rcv_ho_req_ack, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [sran_rcv_ho_req_ack] using this
  match hs, hln with
  | [u0, u1], _ =>
    obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [sran_rcv_ho_req_ack]))
    obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [sran_rcv_ho_req_ack]))
    simp only [sran_rcv_ho_req_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hu0 hu1
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_3_SRAN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨u0, u1, σ.C_RNTI, hu0, hu1⟩

theorem st2sran_origin (hes : ReachableE rules es) {u : Nat} {R Kg Ks T Co ncc cid : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_2_SRAN R Kg Ks T Co ncc cid)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat)
      (u0 : Nat) (NH ncc0 pdu : Bytes),
      StepAt rules es p r σ hs ∧ cid = freshValue (p.length + 0) 32 ∧
      es[u0]? = some (.st (.user (Fact.St_1_SRAN R Kg Co NH ncc0 pdu))) ∧
      es[p.length + r.nFresh + 1 + 1]? =
        some (.st (.user (Fact.SndS cid R T ⟪pub "ho_req", T, Ks, ncc, Co, pdu⟫))) ∧
      ((r = sran_snd_ho_req_hkd ∧ Ks = KDF Kg T ∧ ncc = ncc0) ∨
       (r = sran_snd_ho_req_vkd ∧ Ks = KDF NH T ∧ ncc = union(ncc0, pub "1") ∧
        ActionAt (build es) (p.length + r.nFresh) (LAction.user (Action.InEq NH (pub "0"))))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  · simp only [sran_snd_ho_req_hkd, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [sran_snd_ho_req_hkd] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [sran_snd_ho_req_hkd]))
      simp only [sran_snd_ho_req_hkd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hu0
      match c, hc with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Fact.St_2_SRAN.injEq] at hf
        obtain ⟨rfl, rfl, h3, rfl, rfl, rfl, h7⟩ := hf
        have hc1 := step_concl_get hstep 1 (by simp [sran_snd_ho_req_hkd])
        simp only [sran_snd_ho_req_hkd, List.getElem_cons_succ, List.getElem_cons_zero] at hc1
        refine ⟨pre, sran_snd_ho_req_hkd, σ, _, u0, σ.NH, σ.NCC, σ.PDU_SESSION_ID, hstep, ?_, hu0, ?_,
          .inl ⟨rfl, h3.symm, rfl⟩⟩
        · rw [← h7]; exact freshVec_get _ _ 0 (by decide)
        · rw [← h7, ← h3]; exact hc1
      | 1, _ => simp at hf
  · simp only [sran_snd_ho_req_vkd, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [sran_snd_ho_req_vkd] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [sran_snd_ho_req_vkd]))
      simp only [sran_snd_ho_req_vkd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hu0
      match c, hc with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Fact.St_2_SRAN.injEq] at hf
        obtain ⟨rfl, rfl, h3, rfl, rfl, h6, h7⟩ := hf
        have hc1 := step_concl_get hstep 1 (by simp [sran_snd_ho_req_vkd])
        simp only [sran_snd_ho_req_vkd, List.getElem_cons_succ, List.getElem_cons_zero] at hc1
        refine ⟨pre, sran_snd_ho_req_vkd, σ, _, u0, σ.NH, σ.NCC, σ.PDU_SESSION_ID, hstep, ?_, hu0, ?_,
          .inr ⟨rfl, h3.symm, h6.symm, act_of_step hstep (by simp [sran_snd_ho_req_vkd])⟩⟩
        · rw [← h7]; exact freshVec_get _ _ 0 (by decide)
        · rw [← h7, ← h3, ← h6]; exact hc1
      | 1, _ => simp at hf

/-! ### `SndS` origins (`ho_req_ack` and `ho_req`) and `St_1_TRAN` -/

theorem ho_req_ack_snd_origin (hes : ReachableE rules es) {i : Nat} {cid T R ncc Co Cn : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cid T R ⟪pub "ho_req_ack", ncc, Co, Cn⟫)))) :
    ∃ (ev u0 u2 : Nat) (Ks pdu CN S : Bytes),
      ActionAt (build es) ev (LAction.user (Action.Running T S ⟪pub "UE", pub "TRAN", ⟪pub "K_gNB_star", Ks⟫⟫)) ∧
      es[u0]? = some (.st (.user (Fact.PDU_Session pdu CN S R))) ∧
      es[u2]? = some (.st (.user (Fact.RcvS cid R T ⟪pub "ho_req", T, Ks, ncc, Co, pdu⟫))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  -- The 10 rules that produce SndS: sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack,
  -- sran_snd_ran_init_and_sn_status_transfer, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker,
  -- sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources,
  -- tran_fwd_registration_req.
  · simp only [sran_snd_ho_req_hkd, sran_snd_ho_req_hkd.msgOut, List.mem_cons, List.not_mem_nil,
      or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [sran_snd_ho_req_vkd, sran_snd_ho_req_vkd.msgOut, List.mem_cons, List.not_mem_nil,
      or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [tran_rcv_ho_req_snd_ack, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 4 := by have := hstep.checks.1; simpa [tran_rcv_ho_req_snd_ack] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [tran_rcv_ho_req_snd_ack]))
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [tran_rcv_ho_req_snd_ack]))
      simp only [tran_rcv_ho_req_snd_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hu0 hu2
      match c, hc with
      | 2, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have hinj := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at hinj
        subst h1 h2 h3
        obtain ⟨-, rfl, rfl, -⟩ := hinj
        exact ⟨_, u0, u2, σ.K_gNB_star, σ.PDU_SESSION_ID, σ.CN_ID, σ.SUPI,
          act_of_step hstep (by simp [tran_rcv_ho_req_snd_ack]), hu0, hu2⟩
      | 0, _ | 1, _ => simp at hf
  · simp only [sran_snd_ran_init_and_sn_status_transfer, sran_snd_ran_init_and_sn_status_transfer.msgOutTRAN,
      List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, tuple] at hm
    exact (pair_ne_pub hm.2.2.2).elim
  · simp only [tran_snd_n2_path_switch_req, tran_snd_n2_path_switch_req.msgOut, List.mem_cons,
      List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, cn_rcv_n2_path_switch_req_snd_n3_end_marker.msgOut,
      List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, tuple] at hm
    exact (pair_ne_pub hm.2.2.2).elim
  · simp only [sran_fwd_n3_end_marker, sran_fwd_n3_end_marker.msgOut, List.mem_cons, List.not_mem_nil,
      or_false, Fact.SndS.injEq, reduceCtorEq, false_or, tuple] at hm
    exact (pair_ne_pub hm.2.2.2).elim
  · simp only [cn_snd_n2_path_switch_req_ack, cn_snd_n2_path_switch_req_ack.msgOut, List.mem_cons,
      List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources,
      tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources.msgOut, List.mem_cons,
      List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, tuple] at hm
    exact (pair_ne_pub hm.2.2.2).elim
  · simp only [tran_fwd_registration_req, tran_fwd_registration_req.msgOut, List.mem_cons,
      List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim

theorem ho_req_snd_origin (hes : ReachableE rules es) {i : Nat} {cid R T T' Ks ncc Co pdu : Bytes}
    (hi : es[i]? = some (.st (.user (Fact.SndS cid R T ⟪pub "ho_req", T', Ks, ncc, Co, pdu⟫)))) :
    ∃ (p : List (Entry Fact Action)) (r : Rule Fact Action) (σ : r.Vars) (hs : List Nat)
      (ri : RuleInstance Action) (u0 u1 : Nat) (Kg NH ncc0 : Bytes),
      StepAt rules es p r σ hs ∧ cid = freshValue (p.length + 0) 32 ∧ T' = T ∧
      i = p.length + r.nFresh + 1 + 1 ∧ es[p.length + r.nFresh]? = some (.ev ri) ∧
      ri.linear[0]? = some u0 ∧
      es[u0]? = some (.st (.user (Fact.St_1_SRAN R Kg Co NH ncc0 pdu))) ∧
      es[u1]? = some (.st (.user (Fact.Xn R T))) ∧
      ((r = sran_snd_ho_req_hkd ∧ Ks = KDF Kg T ∧ ncc = ncc0) ∨
       (r = sran_snd_ho_req_vkd ∧ Ks = KDF NH T ∧ ncc = union(ncc0, pub "1") ∧
        ActionAt (build es) (p.length + r.nFresh) (LAction.user (Action.InEq NH (pub "0"))))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hi
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  · simp only [sran_snd_ho_req_hkd, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [sran_snd_ho_req_hkd] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [sran_snd_ho_req_hkd]))
      obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [sran_snd_ho_req_hkd]))
      simp only [sran_snd_ho_req_hkd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hu0 hu1
      match c, hc with
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have hinj := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at hinj
        subst h2 h3
        obtain ⟨-, rfl, hks, rfl, rfl, rfl⟩ := hinj
        refine ⟨pre, sran_snd_ho_req_hkd, σ, _, _, u0, u1, σ.K_gNB, σ.NH, σ.NCC, hstep, ?_, rfl, rfl,
          hstep.event, by simp [Rule.instAt, mkInstance, sran_snd_ho_req_hkd, Prem.isLinear], hu0, hu1,
          .inl ⟨rfl, hks.symm, rfl⟩⟩
        rw [← h1]; exact freshVec_get _ _ 0 (by decide)
      | 0, _ => simp at hf
  · simp only [sran_snd_ho_req_vkd, List.length_cons, List.length_nil] at hc hf
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [sran_snd_ho_req_vkd] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [sran_snd_ho_req_vkd]))
      obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [sran_snd_ho_req_vkd]))
      simp only [sran_snd_ho_req_vkd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hu0 hu1
      match c, hc with
      | 1, _ =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.SndS.injEq] at hf
        obtain ⟨h1, h2, h3, h4⟩ := hf
        have hinj := tuple_inj sig_known rfl (by simp) h4
        simp only [List.cons.injEq, and_true] at hinj
        subst h2 h3
        obtain ⟨-, rfl, hks, hncc, rfl, rfl⟩ := hinj
        refine ⟨pre, sran_snd_ho_req_vkd, σ, _, _, u0, u1, σ.K_gNB, σ.NH, σ.NCC, hstep, ?_, rfl, rfl,
          hstep.event, by simp [Rule.instAt, mkInstance, sran_snd_ho_req_vkd, Prem.isLinear], hu0, hu1,
          .inr ⟨rfl, hks.symm, hncc.symm,
            act_of_step hstep (by simp [sran_snd_ho_req_vkd])⟩⟩
        rw [← h1]; exact freshVec_get _ _ 0 (by decide)
      | 0, _ => simp at hf
  · simp only [tran_rcv_ho_req_snd_ack, tran_rcv_ho_req_snd_ack.msgOut, List.mem_cons, List.not_mem_nil,
      or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [sran_snd_ran_init_and_sn_status_transfer, sran_snd_ran_init_and_sn_status_transfer.msgOutTRAN,
      List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, tuple] at hm
    exact (pair_ne_pub hm.2.2.2).elim
  · simp only [tran_snd_n2_path_switch_req, tran_snd_n2_path_switch_req.msgOut, List.mem_cons,
      List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [cn_rcv_n2_path_switch_req_snd_n3_end_marker, cn_rcv_n2_path_switch_req_snd_n3_end_marker.msgOut,
      List.mem_cons, List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, tuple] at hm
    exact (pair_ne_pub hm.2.2.2).elim
  · simp only [sran_fwd_n3_end_marker, sran_fwd_n3_end_marker.msgOut, List.mem_cons, List.not_mem_nil,
      or_false, Fact.SndS.injEq, reduceCtorEq, false_or, tuple] at hm
    exact (pair_ne_pub hm.2.2.2).elim
  · simp only [cn_snd_n2_path_switch_req_ack, cn_snd_n2_path_switch_req_ack.msgOut, List.mem_cons,
      List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim
  · simp only [tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources,
      tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources.msgOut, List.mem_cons,
      List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or, tuple] at hm
    exact (pair_ne_pub hm.2.2.2).elim
  · simp only [tran_fwd_registration_req, tran_fwd_registration_req.msgOut, List.mem_cons,
      List.not_mem_nil, or_false, Fact.SndS.injEq, reduceCtorEq, false_or] at hm
    exact (tag_ne (by decide) hm.2.2.2).elim

/-- A stored `St_1_TRAN` is conclusion `0` of `tran_rcv_ho_req_snd_ack`, consuming `RcvS ho_req` at
    `linear[1]`. -/
theorem st1tran_origin (hes : ReachableE rules es) {u : Nat} {T R Ks Cn pdu ncc cid : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.St_1_TRAN T R Ks Cn pdu ncc cid)))) :
    ∃ (ev : Nat) (ri : RuleInstance Action) (r_ho : Nat) (Co : Bytes),
      es[ev]? = some (.ev ri) ∧ ri.linear[1]? = some r_ho ∧
      es[r_ho]? = some (.st (.user (Fact.RcvS cid R T ⟪pub "ho_req", T, Ks, ncc, Co, pdu⟫))) ∧
      u = ev + 1 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes hu
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hm; done)
  simp only [tran_rcv_ho_req_snd_ack, List.length_cons, List.length_nil] at hc hf
  have hln : hs.length = 4 := by have := hstep.checks.1; simpa [tran_rcv_ho_req_snd_ack] using this
  match hs, hln with
  | [u0, u1, u2, u3], _ =>
    obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [tran_rcv_ho_req_snd_ack]))
    simp only [tran_rcv_ho_req_snd_ack, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hu2
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_1_TRAN.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hf
      exact ⟨pre.length + tran_rcv_ho_req_snd_ack.nFresh, _, u2, σ.C_RNTI_current, hstep.event,
        by simp [Rule.instAt, mkInstance, tran_rcv_ho_req_snd_ack, Prem.isLinear], hu2, rfl⟩
    | 1, _ | 2, _ => simp at hf

/-! ### Commit and Running action origins -/

/-- A UE commit `Commit(a, b, <"UE", "TRAN", <"K_gNB_star", r>>)` comes from `ue_rcv_ran_init_hkd`
    or `ue_rcv_ran_init_vkd`, consuming `St_1_UE` at `linear[0]` and `In(senc(<"ho_init", ...>, Kg))`. -/
theorem ue_commit_origin (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action}
    {a b r : Bytes} (hri : es[i]? = some (.ev ri))
    (hmem : LAction.user (Action.Commit a b ⟪pub "UE", pub "TRAN", ⟪pub "K_gNB_star", r⟫⟫) ∈ ri.actions) :
    ∃ (u0 u2 : Nat) (guti K0 K Kamf Kg NH ncc SRAN CN Cn ncc_in : Bytes),
      ri.linear[0]? = some u0 ∧
      es[u0]? = some (.st (.user (Fact.St_1_UE a guti K0 K Kamf Kg NH ncc SRAN))) ∧
      es[u2]? = some (.st (.In senc(⟪pub "ho_init", b, ncc_in, Cn⟫, Kg))) ∧
      ActionAt (build es) i (LAction.user (Action.Honest b)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest SRAN)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest a)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest CN)) ∧
      ((ncc_in = ncc ∧ r = KDF Kg b) ∨
       (ncc_in = union(ncc, pub "1") ∧ r = KDF (KDF Kamf NH) b)) := by
  obtain ⟨pre, ru, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hact; done)
  · simp only [ue_rcv_ran_init_hkd, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl, h3⟩ := hact
    have hinj := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨-, -, hks⟩ := hinj
    have hks' := (pair_inj' hks).2
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [ue_rcv_ran_init_hkd] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ran_init_hkd]))
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [ue_rcv_ran_init_hkd]))
      simp only [ue_rcv_ran_init_hkd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hu0 hu2
      exact ⟨u0, u2, σ.«5G_GUTI», σ.K_SEAF_initial, σ.K_SEAF, σ.K_AMF, σ.K_gNB, σ.NH, σ.NCC,
        σ.SRAN_ID, σ.CN_ID, σ.C_RNTI_new, σ.NCC,
        by simp [Rule.instAt, mkInstance, ue_rcv_ran_init_hkd, Prem.isLinear],
        hu0, hu2,
        act_of_step hstep (by simp [ue_rcv_ran_init_hkd]),
        act_of_step hstep (by simp [ue_rcv_ran_init_hkd]),
        act_of_step hstep (by simp [ue_rcv_ran_init_hkd]),
        act_of_step hstep (by simp [ue_rcv_ran_init_hkd]),
        .inl ⟨rfl, hks'⟩⟩
  · simp only [ue_rcv_ran_init_vkd, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl, h3⟩ := hact
    have hinj := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at hinj
    obtain ⟨-, -, hks⟩ := hinj
    have hks' := (pair_inj' hks).2
    have hln : hs.length = 3 := by have := hstep.checks.1; simpa [ue_rcv_ran_init_vkd] using this
    match hs, hln with
    | [u0, u1, u2], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [ue_rcv_ran_init_vkd]))
      obtain ⟨-, hu2⟩ := hstep.prem _ (List.getElem_mem (n := 2) (by simp [ue_rcv_ran_init_vkd]))
      simp only [ue_rcv_ran_init_vkd, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        List.getElem_cons_succ, Prem.fact] at hu0 hu2
      exact ⟨u0, u2, σ.«5G_GUTI», σ.K_SEAF_initial, σ.K_SEAF, σ.K_AMF, σ.K_gNB, σ.NH, σ.NCC,
        σ.SRAN_ID, σ.CN_ID, σ.C_RNTI_new, union(σ.NCC, pub "1"),
        by simp [Rule.instAt, mkInstance, ue_rcv_ran_init_vkd, Prem.isLinear],
        hu0, hu2,
        act_of_step hstep (by simp [ue_rcv_ran_init_vkd]),
        act_of_step hstep (by simp [ue_rcv_ran_init_vkd]),
        act_of_step hstep (by simp [ue_rcv_ran_init_vkd]),
        act_of_step hstep (by simp [ue_rcv_ran_init_vkd]),
        .inr ⟨rfl, hks'⟩⟩
  · simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.mem_cons, Action.Commit.injEq,
      reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim

/-- A UE `Running(S, T, <"TRAN", "UE", <"K_gNB_star", Ks>>)` carries a `K_gNB*` derived from `S`
    and `T`. -/
theorem ue_running_tran_origin (hes : ReachableE rules es) {j : Nat} {S T Ks : Bytes}
    (hj : ActionAt (build es) j
      (LAction.user (Action.Running S T ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", Ks⟫⟫))) :
    ∃ K, Ks = KDF (KDF (KDF K S) MAX) T ∨ Ks = KDF (KDF (KDF K S) (KDF (KDF K S) MAX)) T := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, ru, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hact; done)
  · simp only [tran_rcv_ho_req_snd_ack, List.mem_cons, Action.Running.injEq, reduceCtorEq,
      List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [ue_rcv_ran_init_hkd, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl, h3⟩ := hact
    have hinj := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at hinj
    have hks := (pair_inj' hinj.2.2).2
    obtain ⟨u0, -, hu0⟩ := prem_get hstep 0 (by simp [ue_rcv_ran_init_hkd])
    simp only [ue_rcv_ran_init_hkd, List.getElem_cons_zero, Prem.fact] at hu0
    obtain ⟨-, -, -, -, -, -, -, hKamf, hKg, -, -, -⟩ := st1ue_origin hes hu0
    exact ⟨σ.K_SEAF, .inl (by simp only [hks, ue_rcv_ran_init_hkd.K_gNB_star, hKg, hKamf])⟩
  · simp only [ue_rcv_ran_init_vkd, List.mem_cons, Action.Running.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl, h3⟩ := hact
    have hinj := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at hinj
    have hks := (pair_inj' hinj.2.2).2
    obtain ⟨u0, -, hu0⟩ := prem_get hstep 0 (by simp [ue_rcv_ran_init_vkd])
    simp only [ue_rcv_ran_init_vkd, List.getElem_cons_zero, Prem.fact] at hu0
    obtain ⟨-, -, -, -, -, -, -, hKamf, hKg, hNh, -, -⟩ := st1ue_origin hes hu0
    exact ⟨σ.K_SEAF, .inr (by simp only [hks, ue_rcv_ran_init_vkd.K_gNB_star,
      ue_rcv_ran_init_vkd.NH_fresh, hNh, hKg, hKamf])⟩

/-- A T-RAN commit `Commit(a, b, <"TRAN", "UE", <"K_gNB_star", r>>)` comes from
    `tran_rcv_sn_status_transfer_and_ran_completion`, consuming `St_1_TRAN` at `linear[0]`,
    `PDU_Session`, and `In(senc("RRCReconfigurationComplete", r))`. -/
theorem tran_commit_origin (hes : ReachableE rules es) {i : Nat} {ri : RuleInstance Action}
    {a b r : Bytes} (hri : es[i]? = some (.ev ri))
    (hmem : LAction.user (Action.Commit a b ⟪pub "TRAN", pub "UE", ⟪pub "K_gNB_star", r⟫⟫) ∈ ri.actions) :
    ∃ (u0 u1 u3 : Nat) (SRAN CN C pdu ncc cid : Bytes),
      ri.linear[0]? = some u0 ∧
      es[u0]? = some (.st (.user (Fact.St_1_TRAN a SRAN r C pdu ncc cid))) ∧
      es[u1]? = some (.st (.user (Fact.PDU_Session pdu CN b SRAN))) ∧
      es[u3]? = some (.st (.In senc(pub "RRCReconfigurationComplete", r))) ∧
      ActionAt (build es) i (LAction.user (Action.Honest a)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest SRAN)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest b)) ∧
      ActionAt (build es) i (LAction.user (Action.Honest CN)) := by
  obtain ⟨pre, ru, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_CN, init_RAN, create_UE, init_UE, connect_networks_Xn, connect_networks_N2_N3, reveal_supi, reveal_ltk_k_seaf, reveal_session_key_k_amf, reveal_session_key_k_gnb, reveal_intermediate_key_nh, sran_snd_ho_req_hkd, sran_snd_ho_req_vkd, tran_rcv_ho_req_snd_ack, sran_rcv_ho_req_ack, sran_snd_ran_init_and_sn_status_transfer, ue_rcv_ran_init_hkd, ue_rcv_ran_init_vkd, ue_snd_ran_completion, tran_rcv_sn_status_transfer_and_ran_completion, tran_snd_n2_path_switch_req, cn_rcv_n2_path_switch_req_snd_n3_end_marker, sran_fwd_n3_end_marker, cn_snd_n2_path_switch_req_ack, tran_rcv_n3_end_marker_and_n2_path_switch_ack_snd_relsease_resources, sran_receve_release_resources, ue_snd_registration_req, tran_fwd_registration_req, cn_rcv_registration_req_registration_accept, ue_rcv_registration_accept, init_next_handover] at hact; done)
  · simp only [ue_rcv_ran_init_hkd, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [ue_rcv_ran_init_vkd, List.mem_cons, Action.Commit.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hact
    exact (tag_ne (by decide) hact.2.2).elim
  · simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.mem_cons, Action.Commit.injEq,
      reduceCtorEq, false_or, List.not_mem_nil, or_false] at hact
    obtain ⟨rfl, rfl, h3⟩ := hact
    have hinj := tuple_inj sig_known rfl (by simp) h3
    simp only [List.cons.injEq, and_true] at hinj
    have hks := (pair_inj' hinj.2.2).2
    subst hks
    have hln : hs.length = 4 := by
      have := hstep.checks.1; simpa [tran_rcv_sn_status_transfer_and_ran_completion] using this
    match hs, hln with
    | [u0, u1, u2, u3], _ =>
      obtain ⟨-, hu0⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [tran_rcv_sn_status_transfer_and_ran_completion]))
      obtain ⟨-, hu1⟩ := hstep.prem _ (List.getElem_mem (n := 1) (by simp [tran_rcv_sn_status_transfer_and_ran_completion]))
      obtain ⟨-, hu3⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [tran_rcv_sn_status_transfer_and_ran_completion]))
      simp only [tran_rcv_sn_status_transfer_and_ran_completion, List.zip_cons_cons, List.zip_nil_right,
        List.getElem_cons_zero, List.getElem_cons_succ, Prem.fact,
        tran_rcv_sn_status_transfer_and_ran_completion.msgInUE, tuple] at hu0 hu1 hu3
      exact ⟨u0, u1, u3, σ.SRAN_ID, σ.CN_ID, σ.C_RNTI, σ.PDU_SESSION_ID, σ.NCC, σ.cid_Xn,
        by simp [Rule.instAt, mkInstance, tran_rcv_sn_status_transfer_and_ran_completion, Prem.isLinear],
        hu0, hu1, hu3,
        act_of_step hstep (by simp [tran_rcv_sn_status_transfer_and_ran_completion]),
        act_of_step hstep (by simp [tran_rcv_sn_status_transfer_and_ran_completion]),
        act_of_step hstep (by simp [tran_rcv_sn_status_transfer_and_ran_completion]),
        act_of_step hstep (by simp [tran_rcv_sn_status_transfer_and_ran_completion])⟩

end AgreeOrigin

end KeyInv

end «5G_xn_handover»
