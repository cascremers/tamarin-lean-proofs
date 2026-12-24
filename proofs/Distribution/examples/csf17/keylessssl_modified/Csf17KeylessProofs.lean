/-
  Design document §16 (D70): `invariant_sources` and `nonces_unique` of
  `examples/csf17/keylessssl-modified.spthy`, without hypotheses.

  `St_C(id, ltkA, pkB, …)` is stored by `BindState_C` (logging `F_InvariantSource_C(id, ltkA, pkB)`, with
  `id` its fresh value) or again by `C_0`, `C_1` and `C_2`, which consume one with the same `id`, `ltkA`
  and `pkB`; likewise `St_W(id, ltkB, pkA, …)` with `BindState_W`, `W_0` and `W_session`. The
  `Invariant_*` actions are logged by steps that consume such a state (induction on positions).

  `Nonces(id, nc, nw)` is logged by `W_0` (with `nw` its fresh value) and by `C_1`. Two `W_0` steps with
  the same fresh value are one step; a `W_0` and a `C_1` step have different `id`s (fresh values of
  `BindState_W` and `BindState_C`); two `C_1` steps with the same `nc` consume the same fact
  `St_C(id, …, <'m2', nc>, …)`, which only the `C_0` step with the fresh value `nc` stores (`Linear`).
-/
import Distribution.examples.csf17.keylessssl_modified.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Keyless_SSL_Modified

#tamarin_proof_traces

#tamarin_disjointness

theorem sig_known : Tamarin.KnownEqs sig := Tamarin.KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

section Sources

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

/-- A stored `St_C(id, ka, kb, …)` comes after `F_InvariantSource_C(id, ka, kb)`. -/
theorem st_c_source (hes : ReachableE rules es) {id ka kb : Bytes} :
    ∀ (t : Nat) x y, es[t]? = some (.st (.user (Fact.St_C id ka kb x y))) →
      ∃ j, ActionAt (build es) j (LAction.user (Action.F_InvariantSource_C id ka kb)) ∧ j < t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ x y, es[t]? = some (.st (.user (Fact.St_C id ka kb x y))) →
    ∃ j, ActionAt (build es) j (LAction.user (Action.F_InvariantSource_C id ka kb)) ∧ j < t) t ?_
  intro t ih x y ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_C, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      exact ⟨_, act_of_step hstep (by simp [BindState_C, ← h1, ← h2, ← h3]), by omega⟩
  all_goals
    simp only [C_0, C_1, C_2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      obtain ⟨t', hlt, ht'⟩ := prem_get hstep 0 (by simp [C_0, C_1, C_2])
      simp only [C_0, C_1, C_2, List.getElem_cons_zero, Prem.fact] at ht'
      rw [h1, h2, h3] at ht'
      obtain ⟨j, hj, hjt⟩ := ih t' (by omega) _ _ ht'
      exact ⟨j, hj, by omega⟩

/-- A stored `St_W(id, kb, ka, …)` comes after `F_InvariantSource_W(id, kb, ka)`. -/
theorem st_w_source (hes : ReachableE rules es) {id kb ka : Bytes} :
    ∀ (t : Nat) x y, es[t]? = some (.st (.user (Fact.St_W id kb ka x y))) →
      ∃ j, ActionAt (build es) j (LAction.user (Action.F_InvariantSource_W id kb ka)) ∧ j < t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ x y, es[t]? = some (.st (.user (Fact.St_W id kb ka x y))) →
    ∃ j, ActionAt (build es) j (LAction.user (Action.F_InvariantSource_W id kb ka)) ∧ j < t) t ?_
  intro t ih x y ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_W, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      exact ⟨_, act_of_step hstep (by simp [BindState_W, ← h1, ← h2, ← h3]), by omega⟩
  all_goals
    simp only [W_0, W_session, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_W.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      obtain ⟨t', hlt, ht'⟩ := prem_get hstep 0 (by simp [W_0, W_session])
      simp only [W_0, W_session, List.getElem_cons_zero, Prem.fact] at ht'
      rw [h1, h2, h3] at ht'
      obtain ⟨j, hj, hjt⟩ := ih t' (by omega) _ _ ht'
      exact ⟨j, hj, by omega⟩

/-- The event logging `a` comes from a step of `r` at `pre`. -/
theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

/-- The `id` of a stored `St_C`: the fresh value of a `BindState_C` step. -/
theorem st_c_id (hes : ReachableE rules es) {t : Nat} {id ka kb x y : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_C id ka kb x y)))) :
    ∃ p σ hs, StepAt rules es p BindState_C σ hs ∧ id = freshValue (p.length + 0) 32 := by
  obtain ⟨j, hj, -⟩ := st_c_source hes t x y ht
  obtain ⟨p, r, σ, hs, hst, -, ha⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at ha; done)
  simp only [BindState_C, List.mem_cons, List.not_mem_nil, or_false, Action.F_InvariantSource_C.injEq,
    reduceCtorEq, false_or] at ha
  exact ⟨p, σ, hs, hst, by (rw [ha.1]; try dsimp only [BindState_C.id]; rw [freshVec_get _ _ 0 (by decide)])⟩

/-- The `id` of a stored `St_W`: the fresh value of a `BindState_W` step. -/
theorem st_w_id (hes : ReachableE rules es) {t : Nat} {id kb ka x y : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_W id kb ka x y)))) :
    ∃ p σ hs, StepAt rules es p BindState_W σ hs ∧ id = freshValue (p.length + 0) 32 := by
  obtain ⟨j, hj, -⟩ := st_w_source hes t x y ht
  obtain ⟨p, r, σ, hs, hst, -, ha⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at ha; done)
  simp only [BindState_W, List.mem_cons, List.not_mem_nil, or_false, Action.F_InvariantSource_W.injEq,
    reduceCtorEq, false_or] at ha
  exact ⟨p, σ, hs, hst, by (rw [ha.1]; try dsimp only [BindState_W.id]; rw [freshVec_get _ _ 0 (by decide)])⟩

theorem pub_ne_pair {s : String} {a b : Bytes} (h : pub s = ⟪a, b⟫) : False := by
  rw [tuple_cons sig_known rfl] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

/-- A stored `St_C(…, <'m2', nc>, …)`: from the `C_0` step with the fresh value `nc`. -/
theorem st_c_m2 (hes : ReachableE rules es) {t : Nat} {id ka kb nc cc : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.St_C id ka kb ⟪pub "m2", nc⟫ cc)))) :
    ∃ p σ hs, StepAt rules es p C_0 σ hs ∧ nc = freshValue (p.length + 0) 32 ∧ t = p.length + C_0.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hm; done)
  · simp only [BindState_C, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      exact (pub_ne_pair hf.2.2.2.1).elim
  · simp only [C_0, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      have := tuple_inj sig_known rfl (by simp) hf.2.2.2.1
      simp only [List.cons.injEq, and_true, true_and] at this
      exact ⟨pre, σ, hs, hstep, by (rw [← this]; try dsimp only [C_0.m1, C_0.nc]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
  · simp only [C_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      have h4 := hf.2.2.2.1
      rw [tuple_cons sig_known rfl, tuple_cons sig_known rfl] at h4
      have := (node_inj h4).2
      simp only [List.cons.injEq, pub_eq_pub] at this
      exact absurd this.1 (by decide)
  · simp only [C_2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_C.injEq] at hf
      exact (pub_ne_pair hf.2.2.2.1).elim

/-- The state that a `C_1` step consumes, as its first linear premise. -/
theorem c1_step {pre : List (Entry Fact Action)} {σ : C_1.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre C_1 σ hs) :
    ∃ t, es[t]? = some (.st (.user (Fact.St_C σ.id σ.ltkA σ.pkB ⟪pub "m2", σ.nc⟫ σ.cc))) ∧
      (C_1.instAt σ hs pre.length).linear[0]? = some t := by
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [C_1] using this
  match hs, hln with
  | [t, ti], _ =>
    obtain ⟨-, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [C_1]))
    simp only [C_1, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf
    exact ⟨t, hf, by simp [Rule.instAt, mkInstance, C_1, Prem.isLinear]⟩

end Sources

theorem invariant_sources_proof : invariant_sources := by
  intro tr h _ _
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  refine ⟨fun id ka kb i hi => ?_, fun id kb ka i hi => ?_⟩
  · obtain ⟨pre, r, σ, hs, hst, rfl, hai⟩ := step_of hes hi
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hai; done)
    all_goals
      simp only [C_0, C_1, C_2, List.mem_cons, List.not_mem_nil, or_false, Action.Invariant_C.injEq, reduceCtorEq,
        false_or] at hai
      obtain ⟨rfl, rfl, rfl⟩ := hai
      obtain ⟨t', hlt, ht'⟩ := prem_get hst 0 (by simp [C_0, C_1, C_2])
      simp only [C_0, C_1, C_2, List.getElem_cons_zero, Prem.fact] at ht'
      obtain ⟨j, hj, hjt⟩ := st_c_source hes t' _ _ ht'
      exact ⟨j, hj, by omega⟩
  · obtain ⟨pre, r, σ, hs, hst, rfl, hai⟩ := step_of hes hi
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hai; done)
    all_goals
      simp only [W_0, W_detect, W_session, List.mem_cons, List.not_mem_nil, or_false, Action.Invariant_W.injEq,
        reduceCtorEq, false_or] at hai
      obtain ⟨rfl, rfl, rfl⟩ := hai
      obtain ⟨t', hlt, ht'⟩ := prem_get hst 0 (by simp [W_0, W_detect, W_session])
      simp only [W_0, W_detect, W_session, List.getElem_cons_zero, Prem.fact] at ht'
      obtain ⟨j, hj, hjt⟩ := st_w_source hes t' _ _ ht'
      exact ⟨j, hj, by omega⟩

theorem nonces_unique_proof : nonces_unique := by
  rintro tr h hlin - id ni nr i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pi, r, σ, hs, hst, rfl, hai⟩ := step_of hes hi
  obtain ⟨pj, r', σ', hs', hst', rfl, haj⟩ := step_of hes hj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at hai; done)
  all_goals rcases mem_rules hst'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, BindState_C, BindState_W, C_0, W_0, C_1, W_detect, W_session, C_2] at haj; done)
  all_goals simp only [W_0, C_1, List.mem_cons, List.not_mem_nil, or_false, Action.Nonces.injEq, reduceCtorEq,
    false_or] at hai haj
  · -- two `W_0` steps with the same fresh value
    (try dsimp only [W_0.m1, W_0.m2, W_0.nw, W_0.pkB] at hai haj; rw [freshVec_get _ _ 0 (by decide)] at hai haj)
    obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide)
      (hai.2.2.symm.trans haj.2.2)
    rw [hp]
  · -- `W_0` and `C_1`: different `id`s
    obtain ⟨t1, -, ht1⟩ := prem_get hst 0 (by simp [W_0])
    obtain ⟨t2, -, ht2⟩ := prem_get hst' 0 (by simp [C_1])
    simp only [W_0, C_1, List.getElem_cons_zero, Prem.fact] at ht1 ht2
    obtain ⟨p1, σ1, hs1, hst1, he1⟩ := st_w_id hes ht1
    obtain ⟨p2, σ2, hs2, hst2, he2⟩ := st_c_id hes ht2
    exact (hst1.fresh_ne rule_names_nodup hst2 (by decide) (by decide) (by decide)
      (he1.symm.trans (hai.1.symm.trans (haj.1.trans he2)))).elim
  · -- `C_1` and `W_0`: different `id`s
    obtain ⟨t1, -, ht1⟩ := prem_get hst 0 (by simp [C_1])
    obtain ⟨t2, -, ht2⟩ := prem_get hst' 0 (by simp [W_0])
    simp only [W_0, C_1, List.getElem_cons_zero, Prem.fact] at ht1 ht2
    obtain ⟨p1, σ1, hs1, hst1, he1⟩ := st_c_id hes ht1
    obtain ⟨p2, σ2, hs2, hst2, he2⟩ := st_w_id hes ht2
    exact (hst1.fresh_ne rule_names_nodup hst2 (by decide) (by decide) (by decide)
      (he1.symm.trans (hai.1.symm.trans (haj.1.trans he2)))).elim
  · -- two `C_1` steps with the same `nc` consume the same state
    obtain ⟨t1, ht1, hl1⟩ := c1_step hst
    obtain ⟨t2, ht2, hl2⟩ := c1_step hst'
    obtain ⟨p1, σ1, hs1, hst1, he1, rfl⟩ := st_c_m2 hes ht1
    obtain ⟨p2, σ2, hs2, hst2, he2, rfl⟩ := st_c_m2 hes ht2
    obtain ⟨hp, -, -⟩ := hst1.fresh_unique rule_names_nodup hst2 (by decide) (by decide)
      (he1.symm.trans (hai.2.1.symm.trans (haj.2.1.trans he2)))
    rw [hp] at hl1
    exact (hl _ _ 0 0 _ _ _ hst.event hst'.event hl1 hl2).1

end Keyless_SSL_Modified
