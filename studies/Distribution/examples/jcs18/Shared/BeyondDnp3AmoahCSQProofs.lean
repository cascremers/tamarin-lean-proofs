/-
  Beyond Tamarin (improvement item 20, D267): `CSQ_Uniqueness` of
  `examples/jcs18/ESORICS-symmetric-only/dnp3-amoah-attack.spthy` (and of the identical
  `examples/jcs18/dnp3-amoah-attack.spthy`), on which Tamarin times out within the corpus's limits
  (`results/replay.tsv` status `tamarin-timeout`). The counter-value part of
  `Distribution/examples/jcs18/ESORICS_symmetric_only/dnp3/Dnp3SymmUniqueProofs.lean` (up to `csq_unique`), unchanged except for the import and
  the namespace: a step that logs `CSQ(id, v)` consumes the linear counter value
  `L_CounterValue(id, v)`, which one `CountUp` step stores, so two such steps are one. Without
  hypotheses (D70); listed in the historical `beyond.tsv` inventory.
-/
import Distribution.examples.jcs18.Shared.Dnp3Amoah
import Distribution.examples.jcs18.Shared.Dnp3AmoahProofs

open DY Tamarin
open Tamarin.Notation

namespace DNP3_incorrect

section

variable {es : List (Entry Fact Action)}

/-- The consumer of a linear handle is unique. -/
theorem same_consumer (hl : LinearE es) {e1 e2 u : Nat} {r1 r2 : RuleInstance Action}
    (he1 : es[e1]? = some (.ev r1)) (he2 : es[e2]? = some (.ev r2)) (h1 : u ∈ r1.linear) (h2 : u ∈ r2.linear) :
    e1 = e2 := by
  obtain ⟨k1, hk1⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.1 h2
  exact (hl _ _ _ _ _ _ _ he1 he2 hk1 hk2).1

/-- The second premise of a step, when the first two are linear. -/
theorem prem_second {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hst : StepAt rules es pre r σ hs) {p0 p1 : Prem Fact} {rest : List (Prem Fact)}
    (hp : r.prems σ (freshVec pre.length r.nFresh) = p0 :: p1 :: rest) (h0 : p0.isLinear = true)
    (h1 : p1.isLinear = true) :
    ∃ u, u ∈ (r.instAt σ hs pre.length).linear ∧ u < pre.length ∧ es[u]? = some (.st p1.fact) := by
  have hln : hs.length = (r.prems σ (freshVec pre.length r.nFresh)).length := hst.checks.1
  rw [hp] at hln
  match hs, hln with
  | u0 :: u1 :: hs', _ =>
    obtain ⟨hlt, hf⟩ := hst.prem (p1, u1) (by rw [hp]; simp)
    refine ⟨u1, ?_, hlt, hf⟩
    simp [Rule.instAt, mkInstance, hp, h0, h1]

/-- An action of a step is at its event. -/
theorem act_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hst : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hst.event, by simp [Rule.instAt, mkInstance, ha]⟩

/-- A stored counter value: from the `CountUp` step that consumes `L_Counter(id, val)`. -/
theorem lcv_prod (hes : ReachableE rules es) {t : Nat} {id v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.L_CounterValue id v)))) :
    ∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (val : Bytes), es[e]? = some (.ev ri) ∧
      ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.L_Counter id val))) ∧ v = h(val) ∧
      t = e + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_key_reveal, Authority_Key, CountUp, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key, S5_receive_SKS_confirmation, Initial_key_pre_distribution, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation] at hm; done)
  obtain ⟨u, hu, hlu, -⟩ := cnt_prem hstep
  simp only [CountUp, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.L_CounterValue.injEq] at hf
    have h0 : CountUp.nFresh = 0 := rfl
    exact ⟨pre.length + CountUp.nFresh, _, u, σ.val, hstep.event, hlu, by rw [← hf.1]; exact hu, hf.2.symm, by omega⟩
  | 0, _ => simp at hf

/-- **Stored counter values of one `id` with the same value are one fact.** -/
theorem lcv_unique (hes : ReachableE rules es) (hl : LinearE es) {t t' : Nat} {id v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.L_CounterValue id v))))
    (ht' : es[t']? = some (.st (.user (Fact.L_CounterValue id v)))) : t = t' := by
  obtain ⟨e, ri, u, val, he, hlu, hu, hv, rfl⟩ := lcv_prod hes ht
  obtain ⟨e', ri', u', val', he', hlu', hu', hv', rfl⟩ := lcv_prod hes ht'
  have := h_inj (hv.symm.trans hv')
  subst this
  have := lc_unique hes hl u hu hu'
  subst this
  have := (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
  omega

/-- A step logging `CSQ(id, v)` consumes the counter value `L_CounterValue(id, v)`. -/
theorem csq_src (hes : ReachableE rules es) {p : Nat} {id v : Bytes}
    (h : ActionAt (build es) p (LAction.user (Action.CSQ id v))) :
    ∃ ri u, es[p]? = some (.ev ri) ∧ u ∈ ri.linear ∧ es[u]? = some (.st (.user (Fact.L_CounterValue id v))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_key_reveal, Authority_Key, CountUp, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key, S5_receive_SKS_confirmation, Initial_key_pre_distribution, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation] at hm; done)
  all_goals
    obtain ⟨u, hu, -, hf⟩ := prem_second hst rfl rfl rfl
    refine ⟨_, u, hst.event, hu, ?_⟩
    simp only [A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S4_SKS_session_key_status, S5_receive_SKS_confirmation, A4_idle_receive_C_AC_aggressive, A4_idle_receive_M_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false, Action.CSQ.injEq, reduceCtorEq, false_or,
      or_false] at hm
    first
      | (obtain ⟨rfl, rfl⟩ := hm; exact hf)
      | (rcases hm with ⟨rfl, rfl⟩ | hm <;> first | exact hf | simp at hm)

/-- **`CSQ(id, v)` is logged once.** -/
theorem csq_unique (hes : ReachableE rules es) (hl : LinearE es) {p p' : Nat} {id v : Bytes}
    (h : ActionAt (build es) p (LAction.user (Action.CSQ id v)))
    (h' : ActionAt (build es) p' (LAction.user (Action.CSQ id v))) : p = p' := by
  obtain ⟨ri, u, he, hu, hf⟩ := csq_src hes h
  obtain ⟨ri', u', he', hu', hf'⟩ := csq_src hes h'
  have := lcv_unique hes hl hf hf'
  subst this
  exact same_consumer hl he he' hu hu'

end

/-- **`CSQ_Uniqueness`**: `csq_unique` above, for the lemma itself. -/
theorem CSQ_Uniqueness_proof : CSQ_Uniqueness := by
  rintro tr h hlin - id csq i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  exact csq_unique hes ((linear_build trace_disjoint es).1 hlin) hi hj

end DNP3_incorrect
