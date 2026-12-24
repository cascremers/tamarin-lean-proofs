/-
  Design document §16 (D70): `commit_unique` and `token_compromise_source` of `examples/csf17/commitment-protocol.spthy`,
  without hypotheses (from the origin lemmas, no invariant).

  `commit_unique`: a commitment `sign(<'commit', pkB, pkA, ni>, ~newtok)` contains the fresh value
  of the `R_2` step that logs it, so two `Commit` actions with it come from one step. `token_compromise_source`:
  `State_Compromise` reads the persistent `!F_TokenState(…, tok)`, which only `R_2` stores, after logging
  `Token(tok)`.
-/
import Distribution.examples.csf17.commitment_protocol.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace commitment_example

#tamarin_proof_traces

#tamarin_disjointness

theorem sig_known : Tamarin.KnownEqs sig := Tamarin.KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

theorem esign (xs : List Bytes) : app sig "sign" xs = node "sign" xs :=
  app_reserved sig_known rfl (by decide) (by decide)

theorem commit_unique_proof : commit_unique := by
  rintro tr h - - id1 id2 com i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmi⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨rj, hrj, hmj⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pi, r, σ, hs, hst, rfl, rfl, hai⟩ := user_action_origin hes hri hmi
  obtain ⟨pj, r', σ', hs', hst', rfl, rfl, haj⟩ := user_action_origin hes hrj hmj
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2, I_completed, I_detect] at hai; done)
  rcases mem_rules hst'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2, I_completed, I_detect] at haj; done)
  simp only [R_2, List.mem_cons, List.not_mem_nil, or_false, Action.Commit.injEq, reduceCtorEq, false_or] at hai haj
  obtain ⟨rfl, hc⟩ := hai
  obtain ⟨rfl, hc'⟩ := haj
  (rw [hc] at hc'; try dsimp only [R_2.m1, R_2.m2, R_2.ncc, R_2.newcommit, R_2.newtok, R_2.pkB] at hc'; rw [esign, esign] at hc')
  have h2 := (node_inj hc').2
  simp only [List.cons.injEq, and_true] at h2
  obtain ⟨ht, hf⟩ := h2
  have ht' := tuple_inj sig_known rfl (by simp) ht
  simp only [List.cons.injEq, and_true, true_and] at ht'
  rw [freshVec_get _ _ 0 (by decide), freshVec_get _ _ 0 (by decide)] at hf
  obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) hf
  refine ⟨by rw [hp], ?_⟩
  (try dsimp only [R_2.m1, R_2.m2, R_2.ncc, R_2.newcommit, R_2.newtok, R_2.pkB]; rw [ht'.1, ht'.2.1])

theorem token_compromise_source_proof : token_compromise_source := by
  intro tr h _ _ pks tok i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmi⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hst, rfl, rfl, hai⟩ := user_action_origin hes hri hmi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2, I_completed, I_detect] at hai; done)
  simp only [State_Compromise, List.mem_singleton, Action.CompromiseToken.injEq] at hai
  obtain ⟨-, rfl⟩ := hai
  have hln : hs.length = 1 := by have := hst.checks.1; simpa [State_Compromise] using this
  match hs, hln with
  | [t], _ =>
    obtain ⟨hlt, hf⟩ := hst.prem _ (List.getElem_mem (n := 0) (by simp [State_Compromise]))
    simp only [State_Compromise, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hlt hf
    obtain ⟨p, r0, σ0, hs0, c, hc, hst0, hf0, rfl⟩ := fact_origin hes hf
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf0] at hm
    rcases mem_rules hst0.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2, I_completed, I_detect] at hm; done)
    simp only [R_2, List.length_cons, List.length_nil] at hc hf0
    match c, hc with
    | 0, _ => simp at hf0
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.F_TokenState.injEq] at hf0
      obtain ⟨-, -, hcur⟩ := hf0
      refine ⟨p.length + R_2.nFresh, by simp [State_Compromise] at hlt ⊢; omega,
        (actionAt_build trace_disjoint es _ _).2 ⟨_, hst0.event, by simp [Rule.instAt, mkInstance, R_2, ← hcur]⟩⟩

/-! ### `invariant_sources` and `sent_commit_implies_generated`

`St_I(id, ltkA, pkB, …)` is stored by `BindState_Init` (logging `InvariantSource_I(id, ltkA, pkB)`) or
again by `I_1` and `I_completed`, which consume one with the same `id`, `ltkA` and `pkB`; likewise
`St_R(id, ltkB, pkA, …)` with `BindState_Resp` and `R_2`. `Invariant_I` and `Invariant_R` are logged by
steps that consume such a state (induction on positions).

`Session('R', pks, <n, c, data>)` is logged by `R_2`, whose `Eq(icommit, commit)` (restriction
`Eq_testing`) makes `c` the commitment of its state `St_R`: the initial `sign('uninitialized',
'notoken')`, which no `Commit` carries, or the commitment of the `R_2` step that stored the state,
which logged `Commit(pks, c)` before; `commit_unique` makes it the given one. -/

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

/-- A stored `St_I(id, ka, kb, …)` comes after `InvariantSource_I(id, ka, kb)`. -/
theorem st_i_source (hes : ReachableE rules es) {id ka kb : Bytes} :
    ∀ (t : Nat) x y z, es[t]? = some (.st (.user (Fact.St_I id ka kb x y z))) →
      ∃ j, ActionAt (build es) j (LAction.user (Action.InvariantSource_I id ka kb)) ∧ j < t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ x y z, es[t]? = some (.st (.user (Fact.St_I id ka kb x y z))) →
    ∃ j, ActionAt (build es) j (LAction.user (Action.InvariantSource_I id ka kb)) ∧ j < t) t ?_
  intro t ih x y z ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2,
    I_completed, I_detect] at hm; done)
  · simp only [BindState_Init, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      exact ⟨_, act_of_step hstep (by simp [BindState_Init, ← h1, ← h2, ← h3]), by omega⟩
  · simp only [I_1, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      obtain ⟨t', hlt, ht'⟩ := prem_get hstep 0 (by simp [I_1])
      simp only [I_1, List.getElem_cons_zero, Prem.fact] at ht'
      rw [h1, h2, h3] at ht'
      obtain ⟨j, hj, hjt⟩ := ih t' (by omega) _ _ _ ht'
      exact ⟨j, hj, by omega⟩
  · simp only [I_completed, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_I.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      obtain ⟨t', hlt, ht'⟩ := prem_get hstep 0 (by simp [I_completed])
      simp only [I_completed, List.getElem_cons_zero, Prem.fact] at ht'
      rw [h1, h2, h3] at ht'
      obtain ⟨j, hj, hjt⟩ := ih t' (by omega) _ _ _ ht'
      exact ⟨j, hj, by omega⟩

/-- A stored `St_R(id, kb, ka, …)` comes after `InvariantSource_R(id, kb, ka)`. -/
theorem st_r_source (hes : ReachableE rules es) {id kb ka : Bytes} :
    ∀ (t : Nat) x y, es[t]? = some (.st (.user (Fact.St_R id kb ka x y))) →
      ∃ j, ActionAt (build es) j (LAction.user (Action.InvariantSource_R id kb ka)) ∧ j < t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ x y, es[t]? = some (.st (.user (Fact.St_R id kb ka x y))) →
    ∃ j, ActionAt (build es) j (LAction.user (Action.InvariantSource_R id kb ka)) ∧ j < t) t ?_
  intro t ih x y ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2,
    I_completed, I_detect] at hm; done)
  · simp only [BindState_Resp, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      exact ⟨_, act_of_step hstep (by simp [BindState_Resp, ← h1, ← h2, ← h3]), by omega⟩
  · simp only [R_2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨h1, h2, h3, -⟩ := hf
      obtain ⟨t', hlt, ht'⟩ := prem_get hstep 0 (by simp [R_2])
      simp only [R_2, List.getElem_cons_zero, Prem.fact] at ht'
      rw [h1, h2, h3] at ht'
      obtain ⟨j, hj, hjt⟩ := ih t' (by omega) _ _ ht'
      exact ⟨j, hj, by omega⟩
    | 1, _ => simp at hf

end Sources

theorem invariant_sources_proof : invariant_sources := by
  intro tr h _ _
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  refine ⟨fun id ka kb i hi => ?_, fun id kb ka i hi => ?_⟩
  · obtain ⟨ri, hri, hmi⟩ := (actionAt_build trace_disjoint es i _).1 hi
    obtain ⟨pre, r, σ, hs, hst, rfl, rfl, hai⟩ := user_action_origin hes hri hmi
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2,
      I_completed, I_detect] at hai; done)
    · simp only [I_1, List.mem_cons, List.not_mem_nil, or_false, Action.Invariant_I.injEq, reduceCtorEq,
        false_or] at hai
      obtain ⟨rfl, rfl, rfl⟩ := hai
      obtain ⟨t', hlt, ht'⟩ := prem_get hst 0 (by simp [I_1])
      simp only [I_1, List.getElem_cons_zero, Prem.fact] at ht'
      obtain ⟨j, hj, hjt⟩ := st_i_source hes t' _ _ _ ht'
      exact ⟨j, hj, by omega⟩
    · simp only [I_completed, List.mem_cons, List.not_mem_nil, or_false, Action.Invariant_I.injEq, reduceCtorEq,
        false_or] at hai
      obtain ⟨rfl, rfl, rfl⟩ := hai
      obtain ⟨t', hlt, ht'⟩ := prem_get hst 0 (by simp [I_completed])
      simp only [I_completed, List.getElem_cons_zero, Prem.fact] at ht'
      obtain ⟨j, hj, hjt⟩ := st_i_source hes t' _ _ _ ht'
      exact ⟨j, hj, by omega⟩
    · simp only [I_detect, List.mem_cons, List.not_mem_nil, or_false, Action.Invariant_I.injEq, reduceCtorEq,
        false_or] at hai
      obtain ⟨rfl, rfl, rfl⟩ := hai
      obtain ⟨t', hlt, ht'⟩ := prem_get hst 0 (by simp [I_detect])
      simp only [I_detect, List.getElem_cons_zero, Prem.fact] at ht'
      obtain ⟨j, hj, hjt⟩ := st_i_source hes t' _ _ _ ht'
      exact ⟨j, hj, by omega⟩
  · obtain ⟨ri, hri, hmi⟩ := (actionAt_build trace_disjoint es i _).1 hi
    obtain ⟨pre, r, σ, hs, hst, rfl, rfl, hai⟩ := user_action_origin hes hri hmi
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2,
      I_completed, I_detect] at hai; done)
    simp only [R_2, List.mem_cons, List.not_mem_nil, or_false, Action.Invariant_R.injEq, reduceCtorEq,
      false_or] at hai
    obtain ⟨rfl, rfl, rfl⟩ := hai
    obtain ⟨t', hlt, ht'⟩ := prem_get hst 0 (by simp [R_2])
    simp only [R_2, List.getElem_cons_zero, Prem.fact] at ht'
    obtain ⟨j, hj, hjt⟩ := st_r_source hes t' _ _ ht'
    exact ⟨j, hj, by omega⟩

theorem tuple_second {a b c a' b' : Bytes} {r' : List Bytes} (hr' : r' ≠ [])
    (h : ⟪a, b, c⟫ = tuple sig (a' :: b' :: r')) : b = b' := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hr'
  simp only [tuple_cons sig_known rfl] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := (node_inj h1.2).2
  simp only [List.cons.injEq] at h2
  exact h2.1

theorem pub_ne_fresh {s : String} {n : Nat} (h : pub s = freshValue n 32) : False := by
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_rnd] at this

theorem sent_commit_implies_generated_proof : sent_commit_implies_generated := by
  rintro tr h hlin hR pks pks2 n c data t0 t1 ⟨h1, h0⟩
  have hcu := commit_unique_proof tr h hlin hR
  obtain ⟨heq, -, -, -⟩ := hR
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmi⟩ := (actionAt_build trace_disjoint es t1 _).1 h1
  obtain ⟨pre, r, σ, hs, hst, rfl, rfl, hai⟩ := user_action_origin hes hri hmi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2,
    I_completed, I_detect, pub_eq_pub] at hai; done)
  simp only [R_2, List.mem_cons, List.not_mem_nil, or_false, Action.Session.injEq, reduceCtorEq, false_or,
    true_and] at hai
  obtain ⟨hpks, htup⟩ := hai
  have hc : c = σ.icommit := tuple_second (by simp) htup
  have hic : σ.icommit = σ.commit := heq _ _ _ (act_of_step hst (by simp [R_2]))
  obtain ⟨th, hlt, hth⟩ := prem_get hst 0 (by simp [R_2])
  simp only [R_2, List.getElem_cons_zero, Prem.fact] at hth
  obtain ⟨p, r', σ', hs', k, hk, hst', hf, hth_eq⟩ := fact_origin hes hth
  have hm : _ ∈ _ := List.getElem_mem hk
  rw [hf] at hm
  rcases mem_rules hst'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2,
    I_completed, I_detect] at hm; done)
  · -- the initial commitment: no `Commit` carries it
    simp only [BindState_Resp, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨-, -, -, hcm, -⟩ := hf
      exfalso
      obtain ⟨rj, hrj, hmj⟩ := (actionAt_build trace_disjoint es t0 _).1 h0
      obtain ⟨pj, r'', σ'', hs'', hst'', rfl, rfl, haj⟩ := user_action_origin hes hrj hmj
      rcases mem_rules hst''.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [RegisterKey, CompromiseKey, State_Compromise, BindState_Init, BindState_Resp, I_1, R_2,
        I_completed, I_detect] at haj; done)
      simp only [R_2, List.mem_cons, List.not_mem_nil, or_false, Action.Commit.injEq, reduceCtorEq, false_or] at haj
      have hc2 := haj.2
      (rw [hc, hic, ← hcm, esign] at hc2; try dsimp only [R_2.m1, R_2.m2, R_2.ncc, R_2.newcommit, R_2.newtok, R_2.pkB] at hc2; rw [esign] at hc2)
      have h2 := (node_inj hc2).2
      simp only [List.cons.injEq, and_true] at h2
      rw [freshVec_get _ _ 0 (by decide)] at h2
      exact pub_ne_fresh h2.2
  · -- the commitment of the `R_2` step that stored the state
    simp only [R_2, List.length_cons, List.length_nil] at hk hf
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.St_R.injEq] at hf
      obtain ⟨-, hlb, hpa, hcm, -⟩ := hf
      have hcom : ActionAt (build es) (p.length + R_2.nFresh) (LAction.user (Action.Commit pks c)) := by
        (rw [hpks, hc, hic, ← hcm]; try dsimp only [R_2.m1, R_2.m2, R_2.ncc, R_2.newcommit, R_2.newtok, R_2.pkB]; rw [← hlb, ← hpa])
        exact act_of_step hst' (by simp [R_2])
      obtain ⟨ht0, hid⟩ := hcu _ _ _ _ _ ⟨h0, hcom⟩
      exact ⟨hid.symm, by omega⟩
    | 1, _ => simp at hf

end commitment_example
