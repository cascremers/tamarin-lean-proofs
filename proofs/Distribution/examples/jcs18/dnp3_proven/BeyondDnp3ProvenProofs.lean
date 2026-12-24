/-
  Beyond Tamarin (improvement item 20, D267): `countervalue_uniqueness` of `examples/jcs18/dnp3-proven.spthy`, the copy of `examples/jcs18/dnp3.spthy` that
  Tamarin printed with its proofs (functions instead of builtins, `let`s expanded, conjunctions
  nested to the left), on which Tamarin times out within the corpus's limits (`results/replay.tsv`
  status `tamarin-timeout`; it verifies these lemmas of the original). The proof of `Distribution/examples/jcs18/dnp3/Dnp3Proofs.lean`,
  unchanged except for the import, the namespace and the left-nested premise. Without hypotheses
  (D70); listed in the historical `beyond.tsv` inventory. The original's description follows.
-/
/-
  Design document §16 (D70): `countervalue_uniqueness` of `examples/jcs18/dnp3.spthy`, without hypotheses.

  `Initial_key_pre_distribution` stores `L_Counter(~uid, '0')` and `L_Counter(~oid, '0')` for fresh
  `~uid`, `~oid`; `CountUp` consumes `L_Counter(~id, val)` and stores `L_Counter(~id, h(val))`. Stored
  `L_Counter` facts with the same `id` and value are one fact (induction on positions: a fresh value
  marks one step, `h` is free, and facts are linear), so two steps that log `NewCounterValue(id, x)`
  are the same step.
-/
import Distribution.examples.jcs18.dnp3_proven.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace DNP3AsymmProven

#tamarin_disjointness

theorem h_node (x : Bytes) : h(x) = node "h" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem h_inj {x y : Bytes} (h : h(x) = h(y)) : x = y := by
  rw [h_node, h_node] at h; simpa using (node_inj h).2

theorem pub_ne_h {s : String} {x : Bytes} (h : pub s = h(x)) : False := by
  rw [h_node] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

section

variable {es : List (Entry Fact Action)}

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem cnt_prem {pre : List (Entry Fact Action)} {σ : CountUp.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre CountUp σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.L_Counter σ.id σ.val))) ∧
      (CountUp.instAt σ hs pre.length).linear[0]? = some u ∧ u < pre.length := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [CountUp] using this
  match hs, hln with
  | [u], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [CountUp]))
    simp only [CountUp, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf hlt
    exact ⟨u, hf, by simp [Rule.instAt, mkInstance, CountUp, Prem.isLinear], hlt⟩

/-- A stored counter: from the initial distribution (a fresh value, `'0'`), or from `CountUp`. -/
theorem lc_prod (hes : ReachableE rules es) {t : Nat} {id v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.L_Counter id v)))) :
    (∃ (p : List (Entry Fact Action)) (σ : Initial_key_pre_distribution.Vars) (hs : List Nat) (k : Nat),
      StepAt rules es p Initial_key_pre_distribution σ hs ∧ k < Initial_key_pre_distribution.nFresh ∧ (k = 1 ∨ k = 2) ∧
      id = freshValue (p.length + k) 32 ∧ v = pub "0" ∧ t = p.length + Initial_key_pre_distribution.nFresh + 1 + (k + 8)) ∨
    (∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (val : Bytes), es[e]? = some (.ev ri) ∧
      ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.L_Counter id val))) ∧ u < e ∧
      v = h(val) ∧ t = e + 1) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
  all_goals first
    | (obtain ⟨u, hu, hlu, hult⟩ := cnt_prem hstep
       simp only [CountUp, List.length_cons, List.length_nil] at hc hf
       match c, hc with
       | 0, _ =>
         simp only [List.getElem_cons_zero, Fact.L_Counter.injEq] at hf
         have h0 : CountUp.nFresh = 0 := rfl
         exact .inr ⟨pre.length + CountUp.nFresh, _, u, σ.val, hstep.event, hlu, by rw [← hf.1]; exact hu,
           by omega, hf.2.symm, rfl⟩
       | 1, _ => simp at hf)
    | (have hi := hstep.event
       simp only [Initial_key_pre_distribution, List.length_cons, List.length_nil] at hc hf
       match c, hc with
       | 9, _ =>
         simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.L_Counter.injEq] at hf
         refine .inl ⟨pre, σ, hs, 1, hstep, by simp [Initial_key_pre_distribution], .inl rfl, ?_, hf.2.symm, rfl⟩
         (rw [← hf.1]; try dsimp only [Initial_key_pre_distribution.UK_i_USR_O, Initial_key_pre_distribution.linkid, Initial_key_pre_distribution.oid, Initial_key_pre_distribution.os, Initial_key_pre_distribution.ou, Initial_key_pre_distribution.outstation_priv_key, Initial_key_pre_distribution.uid, Initial_key_pre_distribution.us, Initial_key_pre_distribution.user_priv_key, Initial_key_pre_distribution.uu]; rw [freshVec_get _ _ 1 (by decide)])
       | 10, _ =>
         simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.L_Counter.injEq] at hf
         refine .inl ⟨pre, σ, hs, 2, hstep, by simp [Initial_key_pre_distribution], .inr rfl, ?_, hf.2.symm, rfl⟩
         (rw [← hf.1]; try dsimp only [Initial_key_pre_distribution.UK_i_USR_O, Initial_key_pre_distribution.linkid, Initial_key_pre_distribution.oid, Initial_key_pre_distribution.os, Initial_key_pre_distribution.ou, Initial_key_pre_distribution.outstation_priv_key, Initial_key_pre_distribution.uid, Initial_key_pre_distribution.us, Initial_key_pre_distribution.user_priv_key, Initial_key_pre_distribution.uu]; rw [freshVec_get _ _ 2 (by decide)])
       | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 11, _ => simp at hf
       | 12, _ | 13, _ => simp at hf)

/-- **Stored counters of one `id` with the same value are one fact.** -/
theorem lc_unique (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {t' : Nat} {id v : Bytes},
    es[t]? = some (.st (.user (Fact.L_Counter id v))) → es[t']? = some (.st (.user (Fact.L_Counter id v))) → t = t' := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro t' id v ht ht'
  rcases lc_prod hes ht with ⟨p, σ, hs, k, hst, hk, -, hid, hv, rfl⟩ | ⟨e, ri, u, val, he, hlu, hu, hue, hv, rfl⟩ <;>
    rcases lc_prod hes ht' with ⟨p', σ', hs', k', hst', hk', -, hid', hv', rfl⟩ |
      ⟨e', ri', u', val', he', hlu', hu', hue', hv', rfl⟩
  · obtain ⟨hp, -, rfl⟩ := hst.fresh_unique rule_names_nodup hst' hk hk' (hid.symm.trans hid')
    omega
  · exact (pub_ne_h (hv.symm.trans hv')).elim
  · exact (pub_ne_h (hv'.symm.trans hv)).elim
  · have := h_inj (hv.symm.trans hv')
    subst this
    have := ih u (by omega) hu hu'
    subst this
    have := (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
    omega

/-- The steps that log `NewCounterValue(id, x)`. -/
theorem ncv_step (hes : ReachableE rules es) {t : Nat} {id x : Bytes}
    (h : ActionAt (build es) t (LAction.user (Action.NewCounterValue id x))) :
    (∃ (p : List (Entry Fact Action)) (σ : Initial_key_pre_distribution.Vars) (hs : List Nat) (k : Nat),
      StepAt rules es p Initial_key_pre_distribution σ hs ∧ k < Initial_key_pre_distribution.nFresh ∧
      id = freshValue (p.length + k) 32 ∧ x = pub "0" ∧ t = p.length + Initial_key_pre_distribution.nFresh) ∨
    (∃ (ri : RuleInstance Action) (u : Nat) (val : Bytes), es[t]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧
      es[u]? = some (.st (.user (Fact.L_Counter id val))) ∧ x = h(val)) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
  all_goals first
    | (obtain ⟨u, hu, hlu, -⟩ := cnt_prem hst
       simp only [CountUp, List.mem_singleton, Action.NewCounterValue.injEq] at hm
       exact .inr ⟨_, u, σ.val, hst.event, hlu, by rw [hm.1]; exact hu, hm.2⟩)
    | (have hi := hst.event
       simp only [Initial_key_pre_distribution, List.mem_cons, List.not_mem_nil, or_false,
         Action.NewCounterValue.injEq, reduceCtorEq, false_or] at hm
       rcases hm with hm | hm
       · exact .inl ⟨pre, σ, hs, 1, hst, by simp [Initial_key_pre_distribution],
           by (rw [hm.1]; try dsimp only [Initial_key_pre_distribution.UK_i_USR_O, Initial_key_pre_distribution.linkid, Initial_key_pre_distribution.oid, Initial_key_pre_distribution.os, Initial_key_pre_distribution.ou, Initial_key_pre_distribution.outstation_priv_key, Initial_key_pre_distribution.uid, Initial_key_pre_distribution.us, Initial_key_pre_distribution.user_priv_key, Initial_key_pre_distribution.uu]; rw [freshVec_get _ _ 1 (by decide)]), hm.2, rfl⟩
       · exact .inl ⟨pre, σ, hs, 2, hst, by simp [Initial_key_pre_distribution],
           by (rw [hm.1]; try dsimp only [Initial_key_pre_distribution.UK_i_USR_O, Initial_key_pre_distribution.linkid, Initial_key_pre_distribution.oid, Initial_key_pre_distribution.os, Initial_key_pre_distribution.ou, Initial_key_pre_distribution.outstation_priv_key, Initial_key_pre_distribution.uid, Initial_key_pre_distribution.us, Initial_key_pre_distribution.user_priv_key, Initial_key_pre_distribution.uu]; rw [freshVec_get _ _ 2 (by decide)]), hm.2, rfl⟩)

end

theorem countervalue_uniqueness_proof : countervalue_uniqueness := by
  rintro tr h hlin - id x i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  rcases ncv_step hes hi with ⟨p, σ, hs, k, hst, hk, hid, hx, rfl⟩ | ⟨ri, u, val, he, hlu, hu, hx⟩ <;>
    rcases ncv_step hes hj with ⟨p', σ', hs', k', hst', hk', hid', hx', rfl⟩ | ⟨ri', u', val', he', hlu', hu', hx'⟩
  · obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' hk hk' (hid.symm.trans hid')
    omega
  · exact (pub_ne_h (hx.symm.trans hx')).elim
  · exact (pub_ne_h (hx'.symm.trans hx)).elim
  · have := h_inj (hx.symm.trans hx')
    subst this
    have := lc_unique hes hl u hu hu'
    subst this
    exact (hl _ _ 0 0 _ _ _ he he' hlu hlu').1

end DNP3AsymmProven
