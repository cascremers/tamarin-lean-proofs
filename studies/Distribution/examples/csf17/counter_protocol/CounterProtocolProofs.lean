/-
  Proof support: the helper lemma `invariant_sources` of `examples/csf17/counter-protocol.spthy`
  (a counter-based protocol from the CSF'17 paper), proven end to end on the generated theory
  with the invariants on stored facts (`TamarinDyLean/Traces/Origin.lean`).

  Tamarin proves it as a sources lemma. Here it is an induction along the chain of state
  facts: every `St_I(id, ltk, pk, …)` is stored by `BindState_Init`, which logs
  `F_InvariantSource_I(id, ltk, pk)`, or by a step that consumed an earlier
  `St_I(id, ltk, pk, …)`; likewise for the responder.

  The proof assumes that DyLean's trace entries are disjoint (`TraceDisjoint`).
-/
import Distribution.examples.csf17.counter_protocol.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace counter_example.Proofs

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

open counter_example

/-- The handle of a step's first premise holds that premise's fact, before the step. -/
theorem first_prem {es pre : List (Entry Fact Action)} {r : Rule Fact Action} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {p : Prem Fact} {rest : List (Prem Fact)}
    (hps : r.prems σ (freshVec pre.length r.nFresh) = p :: rest) :
    ∃ h, h < pre.length ∧ es[h]? = some (.st p.fact) := by
  have hl : 0 < hs.length := by
    have := hstep.checks.1; rw [hps] at this; simp at this; omega
  match hs, hl with
  | h₀ :: _, _ => exact ⟨h₀, hstep.prem (p, h₀) (by rw [hps]; simp)⟩

section

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- Every stored `St_I(id, ltk, pk, …)` comes after an event `F_InvariantSource_I(id, ltk, pk)`. -/
theorem stI_origin : ∀ (h : Nat) (a b c d e : Bytes), es[h]? = some (.st (.user (Fact.St_I a b c d e))) →
    ∃ j < h, ∃ ri, es[j]? = some (.ev ri) ∧ LAction.user (Action.F_InvariantSource_I a b c) ∈ ri.actions := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro a b c d e hh
    obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes hh
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- `RegisterKey`, `CompromiseKey`: no `St_I` conclusion
    · obtain rfl : k = 0 := by simp [RegisterKey] at hk; omega
      simp [RegisterKey] at hf
    · simp [CompromiseKey] at hk
    -- `BindState_Init` logs the source action at its own event
    · obtain rfl : k = 0 := by simp [BindState_Init] at hk; omega
      simp only [BindState_Init, List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨rfl, rfl, rfl, -, -⟩ := hf
      exact ⟨pre.length + 1, by simp [BindState_Init], _, hstep.event, by
        simp [Rule.instAt, mkInstance, BindState_Init]⟩
    · obtain rfl : k = 0 := by simp [BindState_Resp] at hk; omega
      simp [BindState_Resp] at hf
    -- `I_m0` and `I_m2` consumed an earlier `St_I` with the same first three arguments
    · obtain rfl : k = 0 := by simp [I_m0] at hk; omega
      simp only [I_m0, List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨rfl, rfl, rfl, -, -⟩ := hf
      obtain ⟨h₀, hlt, hp⟩ := first_prem hstep (p := .linear (.user (Fact.St_I σ.id σ.ltkI σ.pkR _ _))) rfl
      obtain ⟨j', hj', hrest⟩ := ih h₀ (by simp [I_m0]; omega) _ _ _ _ _ hp
      exact ⟨j', by simp [I_m0]; omega, hrest⟩
    · obtain rfl : k = 0 := by simp [R_m1] at hk; omega
      simp [R_m1] at hf
    · obtain rfl : k = 0 := by simp [I_m2] at hk; omega
      simp only [I_m2, List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨rfl, rfl, rfl, -, -⟩ := hf
      obtain ⟨h₀, hlt, hp⟩ := first_prem hstep (p := .linear (.user (Fact.St_I σ.id σ.ltkI σ.pkR _ _))) rfl
      obtain ⟨j', hj', hrest⟩ := ih h₀ (by simp [I_m2]; omega) _ _ _ _ _ hp
      exact ⟨j', by simp [I_m2]; omega, hrest⟩
    · obtain rfl : k = 0 := by simp [I_detect] at hk; omega
      simp [I_detect] at hf
    · obtain rfl : k = 0 := by simp [R_m2] at hk; omega
      simp [R_m2] at hf

/-- Every stored `St_R(id, ltk, pk, …)` comes after an event `F_InvariantSource_R(id, ltk, pk)`. -/
theorem stR_origin : ∀ (h : Nat) (a b c d e : Bytes), es[h]? = some (.st (.user (Fact.St_R a b c d e))) →
    ∃ j < h, ∃ ri, es[j]? = some (.ev ri) ∧ LAction.user (Action.F_InvariantSource_R a b c) ∈ ri.actions := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro a b c d e hh
    obtain ⟨pre, r, σ, hs, k, hk, hstep, hf, rfl⟩ := fact_origin hes hh
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : k = 0 := by simp [RegisterKey] at hk; omega
      simp [RegisterKey] at hf
    · simp [CompromiseKey] at hk
    · obtain rfl : k = 0 := by simp [BindState_Init] at hk; omega
      simp [BindState_Init] at hf
    -- `BindState_Resp` logs the source action at its own event
    · obtain rfl : k = 0 := by simp [BindState_Resp] at hk; omega
      simp only [BindState_Resp, List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨rfl, rfl, rfl, -, -⟩ := hf
      exact ⟨pre.length + 1, by simp [BindState_Resp], _, hstep.event, by
        simp [Rule.instAt, mkInstance, BindState_Resp]⟩
    · obtain rfl : k = 0 := by simp [I_m0] at hk; omega
      simp [I_m0] at hf
    -- `R_m1` and `R_m2` consumed an earlier `St_R` with the same first three arguments
    · obtain rfl : k = 0 := by simp [R_m1] at hk; omega
      simp only [R_m1, List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨rfl, rfl, rfl, -, -⟩ := hf
      obtain ⟨h₀, hlt, hp⟩ := first_prem hstep (p := .linear (.user (Fact.St_R σ.id σ.ltkR σ.pkI _ _))) rfl
      obtain ⟨j', hj', hrest⟩ := ih h₀ (by simp [R_m1]; omega) _ _ _ _ _ hp
      exact ⟨j', by simp [R_m1]; omega, hrest⟩
    · obtain rfl : k = 0 := by simp [I_m2] at hk; omega
      simp [I_m2] at hf
    · obtain rfl : k = 0 := by simp [I_detect] at hk; omega
      simp [I_detect] at hf
    · obtain rfl : k = 0 := by simp [R_m2] at hk; omega
      simp only [R_m2, List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨rfl, rfl, rfl, -, -⟩ := hf
      obtain ⟨h₀, hlt, hp⟩ := first_prem hstep (p := .linear (.user (Fact.St_R σ.id σ.ltkR σ.pkI _ _))) rfl
      obtain ⟨j', hj', hrest⟩ := ih h₀ (by simp [R_m2]; omega) _ _ _ _ _ hp
      exact ⟨j', by simp [R_m2]; omega, hrest⟩

end

/-- `invariant_sources`, proven: an `Invariant_I(id, ka, kb)` is logged by a step that
    consumes an `St_I(id, ka, kb, …)`, which comes after `F_InvariantSource_I(id, ka, kb)`;
    likewise for the responder. -/
theorem invariantSources : invariant_sources := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  refine ⟨fun id ka kb i hi => ?_, fun id ka kb i hi => ?_⟩
  · obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    -- the first premise of the step is an `St_I(id, ka, kb, …)`
    have src : ∀ d e, es.length ≥ 0 → (∃ h, h < pre.length ∧ es[h]? = some (.st (.user (Fact.St_I id ka kb d e)))) →
        ∃ j, ActionAt (build es) j (.user (Action.F_InvariantSource_I id ka kb)) ∧ j < pre.length + r.nFresh := by
      rintro d e - ⟨h₀, hlt, hp⟩
      obtain ⟨j', hj', ri', hri', hm'⟩ := stI_origin hes h₀ id ka kb d e hp
      exact ⟨j', (actionAt_build hd es _ _).2 ⟨ri', hri', hm'⟩, by omega⟩
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [RegisterKey] at hact
    · simp [CompromiseKey] at hact
    · simp [BindState_Init] at hact
    · simp [BindState_Resp] at hact
    · simp only [I_m0, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Invariant_I.injEq] at hact
      obtain ⟨rfl, rfl, rfl⟩ := hact
      exact src _ _ (Nat.zero_le _) (first_prem hstep (p := .linear (.user (Fact.St_I σ.id σ.ltkI σ.pkR _ _))) rfl)
    · simp [R_m1] at hact
    · simp only [I_m2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Invariant_I.injEq] at hact
      obtain ⟨rfl, rfl, rfl⟩ := hact
      exact src _ _ (Nat.zero_le _) (first_prem hstep (p := .linear (.user (Fact.St_I σ.id σ.ltkI σ.pkR _ _))) rfl)
    · simp only [I_detect, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Invariant_I.injEq] at hact
      obtain ⟨rfl, rfl, rfl⟩ := hact
      exact src _ _ (Nat.zero_le _) (first_prem hstep (p := .linear (.user (Fact.St_I σ.id σ.ltkI σ.pkR _ _))) rfl)
    · simp [R_m2] at hact
  · obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    have src : ∀ d e, es.length ≥ 0 → (∃ h, h < pre.length ∧ es[h]? = some (.st (.user (Fact.St_R id ka kb d e)))) →
        ∃ j, ActionAt (build es) j (.user (Action.F_InvariantSource_R id ka kb)) ∧ j < pre.length + r.nFresh := by
      rintro d e - ⟨h₀, hlt, hp⟩
      obtain ⟨j', hj', ri', hri', hm'⟩ := stR_origin hes h₀ id ka kb d e hp
      exact ⟨j', (actionAt_build hd es _ _).2 ⟨ri', hri', hm'⟩, by omega⟩
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [RegisterKey] at hact
    · simp [CompromiseKey] at hact
    · simp [BindState_Init] at hact
    · simp [BindState_Resp] at hact
    · simp [I_m0] at hact
    · simp only [R_m1, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Invariant_R.injEq] at hact
      obtain ⟨rfl, rfl, rfl⟩ := hact
      exact src _ _ (Nat.zero_le _) (first_prem hstep (p := .linear (.user (Fact.St_R σ.id σ.ltkR σ.pkI _ _))) rfl)
    · simp [I_m2] at hact
    · simp [I_detect] at hact
    · simp only [R_m2, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Action.Invariant_R.injEq] at hact
      obtain ⟨rfl, rfl, rfl⟩ := hact
      exact src _ _ (Nat.zero_le _) (first_prem hstep (p := .linear (.user (Fact.St_R σ.id σ.ltkR σ.pkI _ _))) rfl)

/-! ### `nonces_unique` (design document §16, D70)

`Nonces(id, ni, nr)` is logged by `R_m1` (with `nr` its fresh value), `I_m2` and `I_detect`. Two `R_m1`
steps with the same fresh value are one step; an `R_m1` and an initiator step have different `id`s
(fresh values of `BindState_Resp` and `BindState_Init`); two initiator steps with the same `ni` consume
the same fact `St_I(id, …, <'m2', ni>, …)`, which only the `I_m0` step with the fresh value `ni` stores
(`Linear`). -/

#tamarin_proof_traces

theorem sig_known : Tamarin.KnownEqs sig := Tamarin.KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

section Nonces

variable {es : List (Entry Fact Action)}

/-- The handle of a step's first premise, a linear fact: its first linear handle. -/
theorem first_linear {pre : List (Entry Fact Action)} {r : Rule Fact Action} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {f : Fact} {rest : List (Prem Fact)}
    (hps : r.prems σ (freshVec pre.length r.nFresh) = Prem.linear (LFact.user f) :: rest) :
    ∃ t, es[t]? = some (.st (.user f)) ∧ (r.instAt σ hs pre.length).linear[0]? = some t := by
  have hl : 0 < hs.length := by have := hstep.checks.1; rw [hps] at this; simp at this; omega
  match hs, hl with
  | h₀ :: hs', _ =>
    refine ⟨h₀, (hstep.prem (Prem.linear (LFact.user f), h₀) (by rw [hps]; simp)).2, ?_⟩
    simp [Rule.instAt, mkInstance, hps, Prem.isLinear]

theorem stI_id (hes : ReachableE rules es) {h : Nat} {a b c d e : Bytes}
    (hh : es[h]? = some (.st (.user (Fact.St_I a b c d e)))) :
    ∃ p σ hs, StepAt rules es p BindState_Init σ hs ∧ a = freshValue (p.length + 0) 32 := by
  obtain ⟨j, -, ri, hri, hm⟩ := stI_origin hes h a b c d e hh
  obtain ⟨p, r, σ, hs, hst, -, -, ha⟩ := user_action_origin hes hri hm
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at ha; done)
  simp only [BindState_Init, List.mem_cons, List.not_mem_nil, or_false, Action.F_InvariantSource_I.injEq,
    reduceCtorEq, false_or] at ha
  exact ⟨p, σ, hs, hst, by (rw [ha.1]; try dsimp only [BindState_Init.id]; rw [freshVec_get _ _ 0 (by decide)])⟩

theorem stR_id (hes : ReachableE rules es) {h : Nat} {a b c d e : Bytes}
    (hh : es[h]? = some (.st (.user (Fact.St_R a b c d e)))) :
    ∃ p σ hs, StepAt rules es p BindState_Resp σ hs ∧ a = freshValue (p.length + 0) 32 := by
  obtain ⟨j, -, ri, hri, hm⟩ := stR_origin hes h a b c d e hh
  obtain ⟨p, r, σ, hs, hst, -, -, ha⟩ := user_action_origin hes hri hm
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at ha; done)
  simp only [BindState_Resp, List.mem_cons, List.not_mem_nil, or_false, Action.F_InvariantSource_R.injEq,
    reduceCtorEq, false_or] at ha
  exact ⟨p, σ, hs, hst, by (rw [ha.1]; try dsimp only [BindState_Resp.id]; rw [freshVec_get _ _ 0 (by decide)])⟩

theorem pub_ne_pair {s : String} {a b : Bytes} (h : pub s = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

/-- A stored `St_I(…, <'m2', ni>, …)`: from the `I_m0` step with the fresh value `ni`. -/
theorem stI_m2 (hes : ReachableE rules es) {t : Nat} {id ka kb ni ic : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_I id ka kb ⟪pub "m2", ni⟫ ic)))) :
    ∃ p σ hs, StepAt rules es p I_m0 σ hs ∧ ni = freshValue (p.length + 0) 32 ∧ t = p.length + I_m0.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hm; done)
  · simp only [BindState_Init, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      exact (pub_ne_pair hf.2.2.2.1).elim
  · simp only [I_m0, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      have := tuple_inj sig_known rfl (by simp) hf.2.2.2.1
      simp only [List.cons.injEq, and_true, true_and] at this
      exact ⟨pre, σ, hs, hstep, by (rw [← this]; try dsimp only [I_m0.ni]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
  · simp only [I_m2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      exact (pub_ne_pair hf.2.2.2.1).elim

/-- Two steps whose first linear premises are states `St_I(…, <'m2', ni>, …)` with the same `ni`
    are one step. -/
theorem same_state (hes : ReachableE rules es) (hl : LinearE es) {e1 e2 t1 t2 : Nat} {r1 r2 : RuleInstance Action}
    {id1 a1 b1 c1 id2 a2 b2 c2 n1 n2 : Bytes} (hn : n1 = n2)
    (h1 : es[e1]? = some (.ev r1)) (h2 : es[e2]? = some (.ev r2))
    (hl1 : r1.linear[0]? = some t1) (hl2 : r2.linear[0]? = some t2)
    (ht1 : es[t1]? = some (.st (.user (Fact.St_I id1 a1 b1 ⟪pub "m2", n1⟫ c1))))
    (ht2 : es[t2]? = some (.st (.user (Fact.St_I id2 a2 b2 ⟪pub "m2", n2⟫ c2)))) : e1 = e2 := by
  obtain ⟨p1, σ1, hs1, hst1, he1, rfl⟩ := stI_m2 hes ht1
  obtain ⟨p2, σ2, hs2, hst2, he2, rfl⟩ := stI_m2 hes ht2
  obtain ⟨hp, -, -⟩ := hst1.fresh_unique rule_names_nodup hst2 (by decide) (by decide)
    (he1.symm.trans (hn.trans he2))
  rw [hp] at hl1
  exact (hl _ _ 0 0 _ _ _ h1 h2 hl1 hl2).1

/-- A responder state and an initiator state have different `id`s. -/
theorem r_ne_i (hes : ReachableE rules es) {t1 t2 : Nat} {id a b c d a' b' c' d' : Bytes}
    (h1 : es[t1]? = some (.st (.user (Fact.St_R id a b c d))))
    (h2 : es[t2]? = some (.st (.user (Fact.St_I id a' b' c' d')))) : False := by
  obtain ⟨p1, σ1, hs1, hst1, he1⟩ := stR_id hes h1
  obtain ⟨p2, σ2, hs2, hst2, he2⟩ := stI_id hes h2
  exact hst1.fresh_ne rule_names_nodup hst2 (by decide) (by decide) (by decide) (he1.symm.trans he2)

end Nonces

theorem noncesUnique : nonces_unique := by
  rintro tr h hlin - id ni nr i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨ri, hri, hmi⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨rj, hrj, hmj⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pi, r, σ, hs, hst, rfl, rfl, hai⟩ := user_action_origin hes hri hmi
  obtain ⟨pj, r', σ', hs', hst', rfl, rfl, haj⟩ := user_action_origin hes hrj hmj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at hai; done)
  all_goals rcases mem_rules hst'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_Init, BindState_Resp, I_m0, R_m1, I_m2, I_detect, R_m2] at haj; done)
  all_goals simp only [R_m1, I_m2, I_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Nonces.injEq,
    reduceCtorEq, false_or] at hai haj
  · (try dsimp only [R_m1.m1, R_m1.nr] at hai haj; rw [freshVec_get _ _ 0 (by decide)] at hai haj)
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hai.2.2.symm.trans haj.2.2)
    rw [hp]
  all_goals obtain ⟨t1, ht1, hl1⟩ := first_linear hst rfl
  all_goals obtain ⟨t2, ht2, hl2⟩ := first_linear hst' rfl
  all_goals rw [← hai.1] at ht1
  all_goals rw [← haj.1] at ht2
  · exact (r_ne_i hes ht1 ht2).elim
  · exact (r_ne_i hes ht1 ht2).elim
  · exact (r_ne_i hes ht2 ht1).elim
  · exact same_state hes hl (hai.2.1.symm.trans haj.2.1) hst.event hst'.event hl1 hl2 ht1 ht2
  · exact same_state hes hl (hai.2.1.symm.trans haj.2.1) hst.event hst'.event hl1 hl2 ht1 ht2
  · exact (r_ne_i hes ht2 ht1).elim
  · exact same_state hes hl (hai.2.1.symm.trans haj.2.1) hst.event hst'.event hl1 hl2 ht1 ht2
  · exact same_state hes hl (hai.2.1.symm.trans haj.2.1) hst.event hst'.event hl1 hl2 ht1 ht2

end counter_example.Proofs
