/-
  Beyond Tamarin (improvement item 20, D267): `sessions_unique` and `asdu_injective_agreement` (and, at the end, `CSQ_Uniqueness`, from its `csq_unique`) of `examples/jcs18/dnp3-proven.spthy`, the copy of `examples/jcs18/dnp3.spthy` that
  Tamarin printed with its proofs (functions instead of builtins, `let`s expanded, conjunctions
  nested to the left), on which Tamarin times out within the corpus's limits (`results/replay.tsv`
  status `tamarin-timeout`; it verifies the first two for the original, not `CSQ_Uniqueness`). The proof of `Distribution/examples/jcs18/dnp3/Dnp3UniqueProofs.lean`,
  unchanged except for the import, the namespace and the left-nested premise. Without hypotheses
  (D70); listed in the historical `beyond.tsv` inventory. The original's description follows.
-/
/-
  Design document §16 (D70): `sessions_unique` and `asdu_injective_agreement` of
  `examples/jcs18/dnp3.spthy`, from the origin lemmas and `Linear`, without
  hypotheses and without labels.

  A counter value `L_XCounterValue(id, v)` is stored once (by the `CountUp` step that consumes the
  single stored `L_Counter(id, val)` with `v = h(val)`), so each `CSQ(id, v)`, whose step consumes it,
  is logged once. An `AuthASDU(linkid, AR, mode, 'control')` is logged by the outstation of `linkid`
  (one per link: `~linkid` and `~oid` are fresh values of the same initial step); its reply `AR`
  starts with a counter `v`, and either the step logs `CSQ(oid, v)` itself (idle aggressive mode) or
  it consumes the pending `F_OutWaitForReply` of the `A2` step that logged `CSQ(oid, v)` (normal and
  waiting aggressive modes). Two such steps with the same `AR` therefore share the `CSQ` step, so
  they are the same idle step, or they consume the same linear fact. The monitoring direction is the
  same with the user. `asdu_injective_agreement` follows.
-/
import Distribution.examples.jcs18.dnp3_proven.Theory
import Distribution.examples.jcs18.dnp3_proven.BeyondDnp3ProvenProofs

open DY Tamarin
open Tamarin.Notation

namespace DNP3AsymmProven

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
    (ht : es[t]? = some (.st (.user (Fact.L_XCounterValue id v)))) :
    ∃ (e : Nat) (ri : RuleInstance Action) (u : Nat) (val : Bytes), es[e]? = some (.ev ri) ∧
      ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.L_Counter id val))) ∧ v = h(val) ∧
      t = e + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
  obtain ⟨u, hu, hlu, -⟩ := cnt_prem hstep
  simp only [CountUp, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.L_XCounterValue.injEq] at hf
    have h0 : CountUp.nFresh = 0 := rfl
    exact ⟨pre.length + CountUp.nFresh, _, u, σ.val, hstep.event, hlu, by rw [← hf.1]; exact hu, hf.2.symm, by omega⟩
  | 0, _ => simp at hf

/-- **Stored counter values of one `id` with the same value are one fact.** -/
theorem lcv_unique (hes : ReachableE rules es) (hl : LinearE es) {t t' : Nat} {id v : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.L_XCounterValue id v))))
    (ht' : es[t']? = some (.st (.user (Fact.L_XCounterValue id v)))) : t = t' := by
  obtain ⟨e, ri, u, val, he, hlu, hu, hv, rfl⟩ := lcv_prod hes ht
  obtain ⟨e', ri', u', val', he', hlu', hu', hv', rfl⟩ := lcv_prod hes ht'
  have := h_inj (hv.symm.trans hv')
  subst this
  have := lc_unique hes hl u hu hu'
  subst this
  have := (hl _ _ 0 0 _ _ _ he he' hlu hlu').1
  omega

/-- A step logging `CSQ(id, v)` consumes the counter value `L_XCounterValue(id, v)`. -/
theorem csq_src (hes : ReachableE rules es) {p : Nat} {id v : Bytes}
    (h : ActionAt (build es) p (LAction.user (Action.CSQ id v))) :
    ∃ ri u, es[p]? = some (.ev ri) ∧ u ∈ ri.linear ∧ es[u]? = some (.st (.user (Fact.L_XCounterValue id v))) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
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

/-- A stored pending reply `F_OutWaitForReply`: from an `A2_C_AC_Authentication_Challenge` step, which logs `CSQ(id, h(CSQ))` for the
    counter `h(CSQ)` at the head of the reply. -/
theorem owfr_prod (hes : ReachableE rules es) {t : Nat} {a b c d cCS mCS ch : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.F_OutWaitForReply a b c d cCS mCS ch)))) :
    ∃ (pre : List (Entry Fact Action)) (σ : A2_C_AC_Authentication_Challenge.Vars) (hs : List Nat),
      StepAt rules es pre A2_C_AC_Authentication_Challenge σ hs ∧ t = pre.length + A2_C_AC_Authentication_Challenge.nFresh + 2 ∧ a = σ.oid ∧
      (∃ x y, cCS = ⟪x, y⟫ ∧ (∃ AC, ch = ⟪h(x), AC⟫) ∧
        ActionAt (build es) (pre.length + A2_C_AC_Authentication_Challenge.nFresh) (LAction.user (Action.CSQ σ.oid h(x)))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
  simp only [A2_C_AC_Authentication_Challenge, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.F_OutWaitForReply.injEq] at hf
    obtain ⟨h1, -, -, -, h5, -, h7⟩ := hf
    refine ⟨pre, σ, hs, hstep, by first | (simp [A2_C_AC_Authentication_Challenge]; done) | (simp only [A2_C_AC_Authentication_Challenge]; omega), h1.symm, _, _, h5.symm, ⟨_, h7.symm⟩, ?_⟩
    exact act_step hstep (by simp [A2_C_AC_Authentication_Challenge])
  | 0, _ | 2, _ => simp at hf

/-- A stored pending reply `F_UserWaitForReply`: from an `A2_M_AC_Authentication_Challenge` step,
    which logs `CSQ(uid, h(mCSQ))` for the counter `h(mCSQ)` at the head of the reply. -/
theorem uwfr_prod (hes : ReachableE rules es) {t : Nat} {a b c cCS mCS ch : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.F_UserWaitForReply a b c cCS mCS ch)))) :
    ∃ (pre : List (Entry Fact Action)) (σ : A2_M_AC_Authentication_Challenge.Vars) (hs : List Nat),
      StepAt rules es pre A2_M_AC_Authentication_Challenge σ hs ∧ t = pre.length + A2_M_AC_Authentication_Challenge.nFresh + 2 ∧
      a = σ.uid ∧
      (∃ x y, mCS = ⟪x, y⟫ ∧ (∃ AC, ch = ⟪h(x), AC⟫) ∧
        ActionAt (build es) (pre.length + A2_M_AC_Authentication_Challenge.nFresh)
          (LAction.user (Action.CSQ σ.uid h(x)))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
  simp only [A2_M_AC_Authentication_Challenge, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.F_UserWaitForReply.injEq] at hf
    obtain ⟨h1, -, -, -, h5, h6⟩ := hf
    refine ⟨pre, σ, hs, hstep, by first | (simp [A2_M_AC_Authentication_Challenge]; done) | (simp only [A2_M_AC_Authentication_Challenge]; omega),
      h1.symm, _, _, h5.symm, ⟨_, h6.symm⟩, ?_⟩
    exact act_step hstep (by simp [A2_M_AC_Authentication_Challenge])
  | 0, _ | 2, _ => simp at hf

/-- A stored `F_OutstationInvariants`: from the initial distribution, whose fresh identifier (index 2) and link
    identifier (index 7) are the fact's. -/
theorem oinv_prod (hes : ReachableE rules es) {t : Nat} {x a b c l d e f : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.F_OutstationInvariants x a b c l d e f)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Initial_key_pre_distribution.Vars) (hs : List Nat),
      StepAt rules es p Initial_key_pre_distribution σ hs ∧ x = freshValue (p.length + 2) 32 ∧
      l = freshValue (p.length + 7) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
  simp only [Initial_key_pre_distribution, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 3, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.F_OutstationInvariants.injEq] at hf
    refine ⟨pre, σ, hs, hstep, ?_, ?_⟩
    · (rw [← hf.1]; try dsimp only [Initial_key_pre_distribution.UK_i_USR_O, Initial_key_pre_distribution.linkid, Initial_key_pre_distribution.oid, Initial_key_pre_distribution.os, Initial_key_pre_distribution.ou, Initial_key_pre_distribution.outstation_priv_key, Initial_key_pre_distribution.uid, Initial_key_pre_distribution.us, Initial_key_pre_distribution.user_priv_key, Initial_key_pre_distribution.uu]; rw [freshVec_get _ _ 2 (by decide)])
    · (rw [← hf.2.2.2.2.1]; try dsimp only [Initial_key_pre_distribution.UK_i_USR_O, Initial_key_pre_distribution.linkid, Initial_key_pre_distribution.oid, Initial_key_pre_distribution.os, Initial_key_pre_distribution.ou, Initial_key_pre_distribution.outstation_priv_key, Initial_key_pre_distribution.uid, Initial_key_pre_distribution.us, Initial_key_pre_distribution.user_priv_key, Initial_key_pre_distribution.uu]; rw [freshVec_get _ _ 7 (by decide)])
  | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => simp at hf

/-- A stored `F_UserInvariants`: from the initial distribution, whose fresh identifier (index 1) and link
    identifier (index 7) are the fact's. -/
theorem uinv_prod (hes : ReachableE rules es) {t : Nat} {x a b c l d e f : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.F_UserInvariants x a b c l d e f)))) :
    ∃ (p : List (Entry Fact Action)) (σ : Initial_key_pre_distribution.Vars) (hs : List Nat),
      StepAt rules es p Initial_key_pre_distribution σ hs ∧ x = freshValue (p.length + 1) 32 ∧
      l = freshValue (p.length + 7) 32 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
  simp only [Initial_key_pre_distribution, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 2, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.F_UserInvariants.injEq] at hf
    refine ⟨pre, σ, hs, hstep, ?_, ?_⟩
    · (rw [← hf.1]; try dsimp only [Initial_key_pre_distribution.UK_i_USR_O, Initial_key_pre_distribution.linkid, Initial_key_pre_distribution.oid, Initial_key_pre_distribution.os, Initial_key_pre_distribution.ou, Initial_key_pre_distribution.outstation_priv_key, Initial_key_pre_distribution.uid, Initial_key_pre_distribution.us, Initial_key_pre_distribution.user_priv_key, Initial_key_pre_distribution.uu]; rw [freshVec_get _ _ 1 (by decide)])
    · (rw [← hf.2.2.2.2.1]; try dsimp only [Initial_key_pre_distribution.UK_i_USR_O, Initial_key_pre_distribution.linkid, Initial_key_pre_distribution.oid, Initial_key_pre_distribution.os, Initial_key_pre_distribution.ou, Initial_key_pre_distribution.outstation_priv_key, Initial_key_pre_distribution.uid, Initial_key_pre_distribution.us, Initial_key_pre_distribution.user_priv_key, Initial_key_pre_distribution.uu]; rw [freshVec_get _ _ 7 (by decide)])
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => simp at hf

/-- One outstation (user) per link. -/
theorem inv_unique (hes : ReachableE rules es) {t t' : Nat} {x x' a b c a' b' c' l d e f d' e' f' : Bytes}
    (h : (es[t]? = some (.st (.user (Fact.F_OutstationInvariants x a b c l d e f))) ∧
          es[t']? = some (.st (.user (Fact.F_OutstationInvariants x' a' b' c' l d' e' f')))) ∨
         (es[t]? = some (.st (.user (Fact.F_UserInvariants x a b c l d e f))) ∧
          es[t']? = some (.st (.user (Fact.F_UserInvariants x' a' b' c' l d' e' f'))))) : x = x' := by
  rcases h with ⟨ht, ht'⟩ | ⟨ht, ht'⟩
  · obtain ⟨p, σ, hs, hst, rfl, hl⟩ := oinv_prod hes ht
    obtain ⟨p', σ', hs', hst', rfl, hl'⟩ := oinv_prod hes ht'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hl.symm.trans hl')
    rw [hp]
  · obtain ⟨p, σ, hs, hst, rfl, hl⟩ := uinv_prod hes ht
    obtain ⟨p', σ', hs', hst', rfl, hl'⟩ := uinv_prod hes ht'
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hl.symm.trans hl')
    rw [hp]

/-- Two steps with events at the same index have the same name. -/
theorem same_event_name {r r' : Rule Fact Action} {pre pre' : List (Entry Fact Action)} {σ : r.Vars} {σ' : r'.Vars}
    {hs hs' : List Nat} (hst : StepAt rules es pre r σ hs) (hst' : StepAt rules es pre' r' σ' hs')
    (he : pre.length + r.nFresh = pre'.length + r'.nFresh) : r.name = r'.name := by
  have e1 := hst.event
  have e2 := hst'.event
  rw [he, e2] at e1
  simp only [Option.some.injEq, Entry.ev.injEq] at e1
  have := congrArg RuleInstance.rule e1
  simpa [Rule.instAt, mkInstance] using this.symm

/-- The fact of a step's `n`-th premise is stored. -/
theorem prem_nth {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hst : StepAt rules es pre r σ hs) {n : Nat} {p : Prem Fact}
    (hp : (r.prems σ (freshVec pre.length r.nFresh))[n]? = some p) : ∃ u : Nat, es[u]? = some (Entry.st p.fact) := by
  have hln : hs.length = (r.prems σ (freshVec pre.length r.nFresh)).length := hst.checks.1
  obtain ⟨hn1, hpn⟩ := List.getElem?_eq_some_iff.1 hp
  have hn2 : n < ((r.prems σ (freshVec pre.length r.nFresh)).zip hs).length := by
    simp [List.length_zip, hln, hn1]
  obtain ⟨-, hf⟩ := hst.prem _ (List.getElem_mem hn2)
  simp only [List.getElem_zip, hpn] at hf
  exact ⟨_, hf⟩

theorem pair_inj' {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have e : ∀ x y, ⟪x, y⟫ = node "pair" [x, y] := fun x y => TamarinDyLean.app_of_freeSym sig (f := "pair") (by decide) _
  rw [e, e] at h
  simpa using (node_inj h).2

/-- The source of an outstation's `AuthASDU(linkid, AR, _, 'control')`: its outstation `x` (the
    link's), the counter `v` at the head of `AR`, and the step that logged `CSQ(x, v)`: the step
    itself (idle aggressive mode), or the `A2` step whose pending reply it consumes. -/
def ctrlSrc (es : List (Entry Fact Action)) (e : Nat) (lid ar : Bytes) : Prop :=
  ∃ x v U m, ar = ⟪v, U, m⟫ ∧
    (∃ (t : Nat) (a b c d e f : Bytes), es[t]? = some (.st (.user (Fact.F_OutstationInvariants x a b c lid d e f)))) ∧
    ((ActionAt (build es) e (LAction.user (Action.CSQ x v)) ∧ ∃ pre σ hs,
        StepAt rules es pre A4_idle_receive_C_AC_aggressive σ hs ∧ e = pre.length + A4_idle_receive_C_AC_aggressive.nFresh) ∨
     (∃ q ri, es[e]? = some (.ev ri) ∧ q + 2 ∈ ri.linear ∧ ActionAt (build es) q (LAction.user (Action.CSQ x v)) ∧
        ∃ pre σ hs, StepAt rules es pre A2_C_AC_Authentication_Challenge σ hs ∧
          q = pre.length + A2_C_AC_Authentication_Challenge.nFresh))

/-- The same for a user's `AuthASDU(linkid, AR, _, 'monitor')`. -/
def monSrc (es : List (Entry Fact Action)) (e : Nat) (lid ar : Bytes) : Prop :=
  ∃ x v U m, ar = ⟪v, U, m⟫ ∧
    (∃ (t : Nat) (a b c d e f : Bytes), es[t]? = some (.st (.user (Fact.F_UserInvariants x a b c lid d e f)))) ∧
    ((ActionAt (build es) e (LAction.user (Action.CSQ x v)) ∧ ∃ pre σ hs,
        StepAt rules es pre A4_idle_receive_M_AC_aggressive σ hs ∧ e = pre.length + A4_idle_receive_M_AC_aggressive.nFresh) ∨
     (∃ q ri, es[e]? = some (.ev ri) ∧ q + 2 ∈ ri.linear ∧ ActionAt (build es) q (LAction.user (Action.CSQ x v)) ∧
        ∃ pre σ hs, StepAt rules es pre A2_M_AC_Authentication_Challenge σ hs ∧
          q = pre.length + A2_M_AC_Authentication_Challenge.nFresh))

theorem src_A4_receive_C_AC_of_ASDU (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A4_receive_C_AC_of_ASDU.Vars}
    {hs : List Nat} (hst : StepAt rules es pre A4_receive_C_AC_of_ASDU σ hs) {lid ar mode dir : Bytes}
    (hm : Action.AuthASDU lid ar mode dir ∈ A4_receive_C_AC_of_ASDU.actions σ (freshVec pre.length A4_receive_C_AC_of_ASDU.nFresh)) :
    (dir = pub "control" ∧ ctrlSrc es (pre.length + A4_receive_C_AC_of_ASDU.nFresh) lid ar) ∨
      (dir = pub "monitor" ∧ monSrc es (pre.length + A4_receive_C_AC_of_ASDU.nFresh) lid ar) := by
  simp only [A4_receive_C_AC_of_ASDU, List.mem_cons, List.not_mem_nil, or_false, Action.AuthASDU.injEq,
    reduceCtorEq] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  refine .inl ⟨rfl, ?_⟩
  obtain ⟨u, hu, -, hf⟩ := prem_second hst rfl rfl rfl
  simp only [Prem.fact] at hf
  obtain ⟨preA, σA, hsA, hstA, rfl, hoid, x, y, -, ⟨AC', hch⟩, hcsq⟩ := owfr_prod hes hf
  obtain ⟨tI, hI⟩ := prem_nth hst (n := 2) rfl
  simp only [Prem.fact] at hI
  refine ⟨_, _, _, _, rfl, ⟨tI, _, _, _, _, _, _, hI⟩, .inr ⟨_, _, hst.event, hu, ?_, preA, σA, hsA, hstA, rfl⟩⟩
  rw [(pair_inj' hch).1, hoid]
  exact hcsq

theorem src_A4_idle_receive_C_AC_aggressive (_hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A4_idle_receive_C_AC_aggressive.Vars}
    {hs : List Nat} (hst : StepAt rules es pre A4_idle_receive_C_AC_aggressive σ hs) {lid ar mode dir : Bytes}
    (hm : Action.AuthASDU lid ar mode dir ∈ A4_idle_receive_C_AC_aggressive.actions σ (freshVec pre.length A4_idle_receive_C_AC_aggressive.nFresh)) :
    (dir = pub "control" ∧ ctrlSrc es (pre.length + A4_idle_receive_C_AC_aggressive.nFresh) lid ar) ∨
      (dir = pub "monitor" ∧ monSrc es (pre.length + A4_idle_receive_C_AC_aggressive.nFresh) lid ar) := by
  simp only [A4_idle_receive_C_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false, Action.AuthASDU.injEq,
    reduceCtorEq] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  refine .inl ⟨rfl, ?_⟩
  obtain ⟨tI, hI⟩ := prem_nth hst (n := 3) rfl
  simp only [Prem.fact] at hI
  exact ⟨_, _, _, _, rfl, ⟨tI, _, _, _, _, _, _, hI⟩, .inl ⟨act_step hst (by simp [A4_idle_receive_C_AC_aggressive]),
    pre, σ, hs, hst, rfl⟩⟩

theorem src_A4_waiting_receive_C_AC_aggressive (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A4_waiting_receive_C_AC_aggressive.Vars}
    {hs : List Nat} (hst : StepAt rules es pre A4_waiting_receive_C_AC_aggressive σ hs) {lid ar mode dir : Bytes}
    (hm : Action.AuthASDU lid ar mode dir ∈ A4_waiting_receive_C_AC_aggressive.actions σ (freshVec pre.length A4_waiting_receive_C_AC_aggressive.nFresh)) :
    (dir = pub "control" ∧ ctrlSrc es (pre.length + A4_waiting_receive_C_AC_aggressive.nFresh) lid ar) ∨
      (dir = pub "monitor" ∧ monSrc es (pre.length + A4_waiting_receive_C_AC_aggressive.nFresh) lid ar) := by
  simp only [A4_waiting_receive_C_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false, Action.AuthASDU.injEq,
    reduceCtorEq] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  refine .inl ⟨rfl, ?_⟩
  obtain ⟨u, hu, -, hf⟩ := prem_second hst rfl rfl rfl
  simp only [Prem.fact] at hf
  obtain ⟨preA, σA, hsA, hstA, rfl, hoid, x, y, hcc, -, hcsq⟩ := owfr_prod hes hf
  obtain ⟨tI, hI⟩ := prem_nth hst (n := 2) rfl
  simp only [Prem.fact] at hI
  refine ⟨_, _, _, _, rfl, ⟨tI, _, _, _, _, _, _, hI⟩, .inr ⟨_, _, hst.event, hu, ?_, preA, σA, hsA, hstA, rfl⟩⟩
  rw [(pair_inj' hcc).1, hoid]
  exact hcsq

theorem src_A4_receive_M_AC_of_ASDU (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A4_receive_M_AC_of_ASDU.Vars}
    {hs : List Nat} (hst : StepAt rules es pre A4_receive_M_AC_of_ASDU σ hs) {lid ar mode dir : Bytes}
    (hm : Action.AuthASDU lid ar mode dir ∈ A4_receive_M_AC_of_ASDU.actions σ (freshVec pre.length A4_receive_M_AC_of_ASDU.nFresh)) :
    (dir = pub "control" ∧ ctrlSrc es (pre.length + A4_receive_M_AC_of_ASDU.nFresh) lid ar) ∨
      (dir = pub "monitor" ∧ monSrc es (pre.length + A4_receive_M_AC_of_ASDU.nFresh) lid ar) := by
  simp only [A4_receive_M_AC_of_ASDU, List.mem_cons, List.not_mem_nil, or_false, Action.AuthASDU.injEq,
    reduceCtorEq] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  refine .inr ⟨rfl, ?_⟩
  obtain ⟨u, hu, -, hf⟩ := prem_second hst rfl rfl rfl
  simp only [Prem.fact] at hf
  obtain ⟨preA, σA, hsA, hstA, rfl, hoid, x, y, -, ⟨AC', hch⟩, hcsq⟩ := uwfr_prod hes hf
  obtain ⟨tI, hI⟩ := prem_nth hst (n := 2) rfl
  simp only [Prem.fact] at hI
  refine ⟨_, _, _, _, rfl, ⟨tI, _, _, _, _, _, _, hI⟩, .inr ⟨_, _, hst.event, hu, ?_, preA, σA, hsA, hstA, rfl⟩⟩
  rw [(pair_inj' hch).1, hoid]
  exact hcsq

theorem src_A4_idle_receive_M_AC_aggressive (_hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A4_idle_receive_M_AC_aggressive.Vars}
    {hs : List Nat} (hst : StepAt rules es pre A4_idle_receive_M_AC_aggressive σ hs) {lid ar mode dir : Bytes}
    (hm : Action.AuthASDU lid ar mode dir ∈ A4_idle_receive_M_AC_aggressive.actions σ (freshVec pre.length A4_idle_receive_M_AC_aggressive.nFresh)) :
    (dir = pub "control" ∧ ctrlSrc es (pre.length + A4_idle_receive_M_AC_aggressive.nFresh) lid ar) ∨
      (dir = pub "monitor" ∧ monSrc es (pre.length + A4_idle_receive_M_AC_aggressive.nFresh) lid ar) := by
  simp only [A4_idle_receive_M_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false, Action.AuthASDU.injEq,
    reduceCtorEq] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  refine .inr ⟨rfl, ?_⟩
  obtain ⟨tI, hI⟩ := prem_nth hst (n := 2) rfl
  simp only [Prem.fact] at hI
  exact ⟨_, _, _, _, rfl, ⟨tI, _, _, _, _, _, _, hI⟩, .inl ⟨act_step hst (by simp [A4_idle_receive_M_AC_aggressive]),
    pre, σ, hs, hst, rfl⟩⟩

theorem src_A4_waiting_receive_M_AC_aggressive (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : A4_waiting_receive_M_AC_aggressive.Vars}
    {hs : List Nat} (hst : StepAt rules es pre A4_waiting_receive_M_AC_aggressive σ hs) {lid ar mode dir : Bytes}
    (hm : Action.AuthASDU lid ar mode dir ∈ A4_waiting_receive_M_AC_aggressive.actions σ (freshVec pre.length A4_waiting_receive_M_AC_aggressive.nFresh)) :
    (dir = pub "control" ∧ ctrlSrc es (pre.length + A4_waiting_receive_M_AC_aggressive.nFresh) lid ar) ∨
      (dir = pub "monitor" ∧ monSrc es (pre.length + A4_waiting_receive_M_AC_aggressive.nFresh) lid ar) := by
  simp only [A4_waiting_receive_M_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false, Action.AuthASDU.injEq,
    reduceCtorEq] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  refine .inr ⟨rfl, ?_⟩
  obtain ⟨u, hu, -, hf⟩ := prem_second hst rfl rfl rfl
  simp only [Prem.fact] at hf
  obtain ⟨preA, σA, hsA, hstA, rfl, hoid, x, y, hcc, -, hcsq⟩ := uwfr_prod hes hf
  obtain ⟨tI, hI⟩ := prem_nth hst (n := 2) rfl
  simp only [Prem.fact] at hI
  refine ⟨_, _, _, _, rfl, ⟨tI, _, _, _, _, _, _, hI⟩, .inr ⟨_, _, hst.event, hu, ?_, preA, σA, hsA, hstA, rfl⟩⟩
  rw [(pair_inj' hcc).1, hoid]
  exact hcsq

theorem auth_src (hes : ReachableE rules es) {e : Nat} {lid ar mode dir : Bytes}
    (h : ActionAt (build es) e (LAction.user (Action.AuthASDU lid ar mode dir))) :
    (dir = pub "control" ∧ ctrlSrc es e lid ar) ∨ (dir = pub "monitor" ∧ monSrc es e lid ar) := by
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [A_UserWaitForReply_Timeout, U6_UKCC_Update_Key_Change_Confirmation, U7_receive_UKCC_from_Outstation, U6_UKCS_Update_Key_Change_Signature, U7_receive_UKCC_from_Outstation_asymm, A3_M_AR_Authentication_Aggressive, A4_receive_M_AC_of_ASDU, A4_idle_receive_M_AC_aggressive, A4_waiting_receive_M_AC_aggressive, A4_receive_C_AC_of_ASDU, A4_idle_receive_C_AC_aggressive, A4_waiting_receive_C_AC_aggressive, A_OutstationWaitForReply_TimeoutorError, A3_M_AR_Authentication_Reply, S1_SKSR_session_key_status_request, S2_SKS_session_key_status, A3_C_AR_Authentication_Reply, A3_C_AR_Authentication_Aggressive, U2_UKCRp_Key_Change_Reply, U3_U4_U5_new_update_key_symmetric_mode, U3_U4_U5_new_update_key_asymmetric_mode, S5_receive_SKS_confirmation, Initial_key_pre_distribution, A2_C_AC_Authentication_Challenge, A2_M_AC_Authentication_Challenge, S3_SKC_session_key_change, S4_SKS_session_key_status, user_asymm_priv_key_reveal, outstation_asymm_priv_key_reveal, Authority_Symm_Key, CountUp, Update_key_reveal, cdsk_reveal, mdsk_reveal, authority_symm_key_reveal] at hm; done)
  all_goals first
    | exact src_A4_receive_C_AC_of_ASDU hes hst hm
    | exact src_A4_idle_receive_C_AC_aggressive hes hst hm
    | exact src_A4_waiting_receive_C_AC_aggressive hes hst hm
    | exact src_A4_receive_M_AC_of_ASDU hes hst hm
    | exact src_A4_idle_receive_M_AC_aggressive hes hst hm
    | exact src_A4_waiting_receive_M_AC_aggressive hes hst hm

/-- The uniqueness argument, given the sources of two steps with the same counter and identifier. -/
theorem src_unique (hes : ReachableE rules es) (hl : LinearE es) {e1 e2 : Nat} {x v : Bytes}
    {ri : Rule Fact Action} {ra : Rule Fact Action} (hna : ri.name ≠ ra.name)
    (s1 : (ActionAt (build es) e1 (LAction.user (Action.CSQ x v)) ∧ ∃ pre σ hs,
        StepAt rules es pre ri σ hs ∧ e1 = pre.length + ri.nFresh) ∨
      (∃ q r0, es[e1]? = some (.ev r0) ∧ q + 2 ∈ r0.linear ∧ ActionAt (build es) q (LAction.user (Action.CSQ x v)) ∧
        ∃ pre σ hs, StepAt rules es pre ra σ hs ∧ q = pre.length + ra.nFresh))
    (s2 : (ActionAt (build es) e2 (LAction.user (Action.CSQ x v)) ∧ ∃ pre σ hs,
        StepAt rules es pre ri σ hs ∧ e2 = pre.length + ri.nFresh) ∨
      (∃ q r0, es[e2]? = some (.ev r0) ∧ q + 2 ∈ r0.linear ∧ ActionAt (build es) q (LAction.user (Action.CSQ x v)) ∧
        ∃ pre σ hs, StepAt rules es pre ra σ hs ∧ q = pre.length + ra.nFresh)) : e1 = e2 := by
  rcases s1 with ⟨c1, pre1, σ1, hs1, hst1, rfl⟩ | ⟨q1, r1, he1, hq1, c1, pre1, σ1, hs1, hst1, rfl⟩ <;>
    rcases s2 with ⟨c2, pre2, σ2, hs2, hst2, rfl⟩ | ⟨q2, r2, he2, hq2, c2, pre2, σ2, hs2, hst2, rfl⟩
  · exact csq_unique hes hl c1 c2
  · exact absurd (same_event_name hst1 hst2 (csq_unique hes hl c1 c2)) hna
  · exact absurd (same_event_name hst2 hst1 (csq_unique hes hl c2 c1)) hna
  · have := csq_unique hes hl c1 c2
    rw [this] at hq1
    exact same_consumer hl he1 he2 hq1 hq2

/-- **Two `AuthASDU` with the same link, reply and direction are one step.** -/
theorem auth_unique (hes : ReachableE rules es) (hl : LinearE es) {e1 e2 : Nat} {lid ar m1 m2 dir : Bytes}
    (h1 : ActionAt (build es) e1 (LAction.user (Action.AuthASDU lid ar m1 dir)))
    (h2 : ActionAt (build es) e2 (LAction.user (Action.AuthASDU lid ar m2 dir))) : e1 = e2 := by
  rcases auth_src hes h1 with ⟨rfl, x, v, U, m, rfl, ⟨t, a, b, c, d, e, f, ht⟩, s1⟩ |
      ⟨rfl, x, v, U, m, rfl, ⟨t, a, b, c, d, e, f, ht⟩, s1⟩ <;>
    rcases auth_src hes h2 with ⟨hd, x', v', U', m', har, ⟨t', a', b', c', d', e', f', ht'⟩, s2⟩ |
      ⟨hd, x', v', U', m', har, ⟨t', a', b', c', d', e', f', ht'⟩, s2⟩
  · obtain ⟨rfl, -⟩ := pair_inj' (b := ⟪U, m⟫) (d := ⟪U', m'⟫) har
    obtain rfl := inv_unique hes (.inl ⟨ht, ht'⟩)
    exact src_unique hes hl (by decide) s1 s2
  · exact absurd (pub_eq_pub.1 hd) (by decide)
  · exact absurd (pub_eq_pub.1 hd) (by decide)
  · obtain ⟨rfl, -⟩ := pair_inj' (b := ⟪U, m⟫) (d := ⟪U', m'⟫) har
    obtain rfl := inv_unique hes (.inr ⟨ht, ht'⟩)
    exact src_unique hes hl (by decide) s1 s2

end

theorem sessions_unique_proof : sessions_unique := by
  rintro tr h hlin - id ar mode mode2 dir i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  exact auth_unique hes ((linear_build trace_disjoint es).1 hlin) hi hj

theorem asdu_injective_agreement_proof : asdu_injective_agreement := by
  intro tr h hlin _ _ linkid ar mode dir i j ⟨⟨⟨_, hi⟩, _⟩, _⟩ ⟨k, hk, hne⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  exact hne (auth_unique hes ((linear_build trace_disjoint es).1 hlin) hk hi)

/-- **`CSQ_Uniqueness`** (beyond Tamarin, D267): `csq_unique` above, for the lemma itself. -/
theorem CSQ_Uniqueness_proof : CSQ_Uniqueness := by
  rintro tr h hlin - id csq i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  exact csq_unique hes ((linear_build trace_disjoint es).1 hlin) hi hj

end DNP3AsymmProven
