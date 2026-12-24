/-
  Design document §16 (D70): `impossible_default`, `impossible_second_first` and
  `impossible_third_first` of `examples/regression/trace/msr-source-premise-index.spthy`, without
  hypotheses; and the negations of the exists-trace lemmas `no_witness_default`,
  `no_witness_second_first` and `no_witness_third_first`, which Tamarin falsifies.

  `Twice` and `Three` consume two linear facts `S(x)`. Only `Create` produces `S(x)`, once for its
  fresh `x`, so both premises name the same stored fact, which linearity forbids within one step
  (the origin lemmas, `Linear`).
-/
import Distribution.examples.regression.trace.msr_source_premise_index.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace SourcePremiseIndex

#tamarin_disjointness

/-- A stored `S(x)`: the first conclusion of the `Create` instance whose fresh value is `x`. -/
theorem s_origin {es : List (Entry Fact Action)} (hes : ReachableE rules es) {h : Nat} {x : Bytes}
    (hh : es[h]? = some (.st (.user (Fact.S x)))) :
    ∃ pre σ hs, StepAt rules es pre Create σ hs ∧ x = freshValue (pre.length + 0) 32 ∧
      h = pre.length + Create.nFresh + 1 + 0 := by
  obtain ⟨pre0, r0, σ0, hs0, c, hc, hstep0, hf, rfl⟩ := fact_origin hes hh
  rcases mem_rules hstep0.mem with rfl | rfl | rfl | rfl | rfl
  · simp only [Create, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.S.injEq] at hf
      exact ⟨pre0, σ0, hs0, hstep0, by (rw [← hf]; try dsimp only [Create.x]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩
    | 1, _ => simp at hf
  · simp [Twice] at hc
  · simp [Three] at hc
  · simp only [CreateTwo, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ => simp at hf
    | 1, _ => simp at hf
  · simp [ConsumeTwo] at hc

/-- **`Twice(x)` is never logged.** -/
theorem no_twice {tr : ExecTrace} (hr : tr.Reachable transition) (hlin : Linear Action tr) {x : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.Twice x))) : False := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl
  · simp [Create] at hact
  · have hl2 : hs.length = 2 := by have := hstep.checks.1; simpa [Twice] using this
    match hs, hl2 with
    | [h1, h2], _ =>
      obtain ⟨-, hst1⟩ := hstep.prem (Prem.linear (.user (Fact.S σ.x)), h1) (by simp [Twice])
      obtain ⟨-, hst2⟩ := hstep.prem (Prem.linear (.user (Fact.S σ.x)), h2) (by simp [Twice])
      obtain ⟨p1, σ1, hs1, hc1, hx1, rfl⟩ := s_origin hes hst1
      obtain ⟨p2, σ2, hs2, hc2, hx2, rfl⟩ := s_origin hes hst2
      obtain ⟨hp, -, -⟩ := hc1.fresh_unique rule_names_nodup hc2 (by decide) (by decide) (hx1.symm.trans hx2)
      rw [hp] at hri
      exact absurd (hl _ _ 0 1 (p2.length + Create.nFresh + 1 + 0) _ _ hri hri (by simp [Rule.instAt, mkInstance, Twice, Prem.isLinear])
        (by simp [Rule.instAt, mkInstance, Twice, Prem.isLinear])).2 (by decide)
  · simp [Three] at hact
  · simp [CreateTwo] at hact
  · simp [ConsumeTwo] at hact

/-- **`Three(x)` is never logged.** -/
theorem no_three {tr : ExecTrace} (hr : tr.Reachable transition) (hlin : Linear Action tr) {x : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.Three x))) : False := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, -, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl
  · simp [Create] at hact
  · simp [Twice] at hact
  · have hl3 : hs.length = 3 := by have := hstep.checks.1; simpa [Three] using this
    match hs, hl3 with
    | [h1, h2, h3], _ =>
      obtain ⟨-, hst1⟩ := hstep.prem (Prem.linear (.user (Fact.S σ.x)), h1) (by simp [Three])
      obtain ⟨-, hst3⟩ := hstep.prem (Prem.linear (.user (Fact.S σ.x)), h3) (by simp [Three])
      obtain ⟨p1, σ1, hs1, hc1, hx1, rfl⟩ := s_origin hes hst1
      obtain ⟨p3, σ3, hs3, hc3, hx3, rfl⟩ := s_origin hes hst3
      obtain ⟨hp, -, -⟩ := hc1.fresh_unique rule_names_nodup hc3 (by decide) (by decide) (hx1.symm.trans hx3)
      rw [hp] at hri
      exact absurd (hl _ _ 0 1 (p3.length + Create.nFresh + 1 + 0) _ _ hri hri (by simp [Rule.instAt, mkInstance, Three, Prem.isLinear])
        (by simp [Rule.instAt, mkInstance, Three, Prem.isLinear])).2 (by decide)
  · simp [CreateTwo] at hact
  · simp [ConsumeTwo] at hact

theorem impossible_default_proof : impossible_default := fun _ h hlin _ _ _ hi => no_twice h hlin hi

theorem impossible_second_first_proof : impossible_second_first := fun _ h hlin _ _ _ hi => no_twice h hlin hi

theorem impossible_third_first_proof : impossible_third_first := fun _ h hlin _ _ _ hi => no_three h hlin hi

/-! Tamarin falsifies the exists-trace lemmas `no_witness_*` (no trace found): no trace logs
    `Twice` or `Three`. -/

theorem no_witness_default_proof : ¬ no_witness_default :=
  fun ⟨_, h, hlin, _, _, _, hi⟩ => no_twice h hlin hi

theorem no_witness_second_first_proof : ¬ no_witness_second_first :=
  fun ⟨_, h, hlin, _, _, _, hi⟩ => no_twice h hlin hi

theorem no_witness_third_first_proof : ¬ no_witness_third_first :=
  fun ⟨_, h, hlin, _, _, _, hi⟩ => no_three h hlin hi

end SourcePremiseIndex
