/-
  Design document §16 (D70): `Order` and `Order2` of `examples/csf23-subterms/FreshOrderingTest.spthy`,
  without hypotheses.

  `Start` stores `Starting(s)` for its fresh `s`; `Start2` consumes it and stores `State(s, h(s))`;
  `Step` consumes `State(s, x)` and stores `State(s, h(x))`. Every `State(s, ·)` comes after a
  `Start2(s)`, which comes after `Start(s)` (induction on positions). `Start(s)` is unique (its fresh
  value), and so is `Start2(s)`: it consumes the single `Starting(s)` (`Linear`).
-/
import Distribution.examples.csf23_subterms.FreshOrderingTest.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace FreshOrderingTest

#tamarin_disjointness

section

variable {es : List (Entry Fact Action)}

/-- A stored `Starting(s)`: from `Start`, with `s` its fresh value. -/
theorem starting_origin (hes : ReachableE rules es) {t : Nat} {s : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Starting s)))) :
    ∃ pre σ hs, StepAt rules es pre Start σ hs ∧ s = freshValue (pre.length + 0) 32 ∧
      t = pre.length + Start.nFresh + 1 + 0 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  all_goals try (simp [Start, Start2, Step] at hm; done)
  simp only [Start, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.Starting.injEq] at hf
    exact ⟨pre, σ, hs, hstep, by (rw [← hf]; try dsimp only [Start.s]; rw [freshVec_get _ _ 0 (by decide)]), rfl⟩

/-- The premise of a one-premise step. -/
theorem prem1 {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) (hlen : (r.prems σ (freshVec pre.length r.nFresh)).length = 1) :
    ∃ t, hs = [t] ∧ t < pre.length ∧
      es[t]? = some (.st ((r.prems σ (freshVec pre.length r.nFresh))[0]'(by omega)).fact) := by
  have hln : hs.length = 1 := by have := hstep.checks.1; omega
  match hs, hln with
  | [t], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [hlen]))
    simp only [List.getElem_zip] at hlt hf
    exact ⟨t, rfl, hlt, hf⟩

/-- A stored `State(s, x)`: from `Start2(s)` or a `Step(s)`, which consumed an earlier fact. -/
theorem state_origin (hes : ReachableE rules es) {t : Nat} {s x : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.State s x)))) :
    (∃ pre σ hs, StepAt rules es pre Start2 σ hs ∧ σ.s = s ∧ t = pre.length + Start2.nFresh + 1 + 0) ∨
    (∃ pre σ hs, StepAt rules es pre Step σ hs ∧ σ.s = s ∧ t = pre.length + Step.nFresh + 1 + 0) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  all_goals try (simp [Start, Start2, Step] at hm; done)
  · simp only [Start2, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.State.injEq] at hf
      exact .inl ⟨pre, σ, hs, hstep, hf.1, rfl⟩
  · simp only [Step, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.State.injEq] at hf
      exact .inr ⟨pre, σ, hs, hstep, hf.1, rfl⟩

/-- **Every `State(s, ·)` comes after a `Start2(s)` step, and after `Start(s)`.** -/
theorem state_after (hes : ReachableE rules es) {s : Bytes} :
    ∀ t x, es[t]? = some (.st (.user (Fact.State s x))) →
      ∃ pre σ hs, StepAt rules es pre Start2 σ hs ∧ σ.s = s ∧ pre.length + Start2.nFresh < t := by
  intro t
  refine Nat.strongRecOn (motive := fun t => ∀ x, es[t]? = some (.st (.user (Fact.State s x))) →
    ∃ pre σ hs, StepAt rules es pre Start2 σ hs ∧ σ.s = s ∧ pre.length + Start2.nFresh < t) t ?_
  intro t ih x ht
  rcases state_origin hes ht with ⟨pre, σ, hs, hstep, hx, rfl⟩ | ⟨pre, σ, hs, hstep, hx, rfl⟩
  · exact ⟨pre, σ, hs, hstep, hx, by omega⟩
  · obtain ⟨t', rfl, hlt, ht'⟩ := prem1 hstep (by simp [Step])
    simp only [Step, List.getElem_cons_zero, Prem.fact] at ht'
    rw [hx] at ht'
    obtain ⟨p, σ', hs', hst, hx', hle⟩ := ih t' (by simp [Step]; omega) _ ht'
    exact ⟨p, σ', hs', hst, hx', by simp [Step] at hle ⊢; omega⟩

/-- A `Start2(s)` step consumes `Starting(s)`, from the `Start` step of `s`. -/
theorem start2_step (hes : ReachableE rules es) {pre : List (Entry Fact Action)} {σ : Start2.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Start2 σ hs) :
    ∃ t p σ0 hs0, hs = [t] ∧ t < pre.length ∧ StepAt rules es p Start σ0 hs0 ∧
      σ.s = freshValue (p.length + 0) 32 ∧ t = p.length + Start.nFresh + 1 + 0 := by
  obtain ⟨t, rfl, hlt, ht⟩ := prem1 hstep (by simp [Start2])
  simp only [Start2, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨p, σ0, hs0, hst, hx, rfl⟩ := starting_origin hes ht
  exact ⟨_, p, σ0, hs0, rfl, hlt, hst, hx, rfl⟩

/-- The event logging `a` comes from a step of `r` at `pre`. -/
theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

end

theorem Order_proof : Order := by
  rintro tr h - - s i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pi, ri, σi, hsi, hsti, rfl, hai⟩ := step_of hes hi
  obtain ⟨pj, rj, σj, hsj, hstj, rfl, haj⟩ := step_of hes hj
  rcases mem_rules hsti.mem with rfl | rfl | rfl
  all_goals try (simp [Start, Start2, Step] at hai; done)
  rcases mem_rules hstj.mem with rfl | rfl | rfl
  all_goals try (simp [Start, Start2, Step] at haj; done)
  simp only [Start, List.mem_singleton, Action.Start.injEq] at hai
  simp only [Step, List.mem_singleton, Action.Step.injEq] at haj
  obtain ⟨t, rfl, hlt, ht⟩ := prem1 hstj (by simp [Step])
  simp only [Step, List.getElem_cons_zero, Prem.fact] at ht
  rw [← haj] at ht
  obtain ⟨p2, σ2, hs2, hst2, hx2, hle2⟩ := state_after hes t _ ht
  obtain ⟨t0, p, σ0, hs0, rfl, hlt0, hst0, hx0, rfl⟩ := start2_step hes hst2
  (rw [hx2, hai] at hx0; try dsimp only [Start.s] at hx0; rw [freshVec_get _ _ 0 (by decide)] at hx0)
  obtain ⟨hp, -, -⟩ := hsti.fresh_unique rule_names_nodup hst0 (by decide) (by decide) hx0
  simp [Start, Start2, Step] at hle2 hlt hlt0 ⊢
  omega

theorem Order2_proof : Order2 := by
  rintro tr h hlin - s i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pi, ri, σi, hsi, hsti, rfl, hai⟩ := step_of hes hi
  obtain ⟨pj, rj, σj, hsj, hstj, rfl, haj⟩ := step_of hes hj
  rcases mem_rules hsti.mem with rfl | rfl | rfl
  all_goals try (simp [Start, Start2, Step] at hai; done)
  rcases mem_rules hstj.mem with rfl | rfl | rfl
  all_goals try (simp [Start, Start2, Step] at haj; done)
  simp only [Start2, List.mem_singleton, Action.Start2.injEq] at hai
  simp only [Step, List.mem_singleton, Action.Step.injEq] at haj
  obtain ⟨t, rfl, hlt, ht⟩ := prem1 hstj (by simp [Step])
  simp only [Step, List.getElem_cons_zero, Prem.fact] at ht
  rw [← haj] at ht
  obtain ⟨p2, σ2, hs2, hst2, hx2, hle2⟩ := state_after hes t _ ht
  -- the two `Start2(s)` steps consume the same `Starting(s)`
  obtain ⟨t1, p, σ0, hs0, rfl, -, hst0, hx0, rfl⟩ := start2_step hes hsti
  obtain ⟨t2, p', σ0', hs0', rfl, -, hst0', hx0', rfl⟩ := start2_step hes hst2
  have he : freshValue (p.length + 0) 32 = freshValue (p'.length + 0) 32 := by
    rw [← hx0, ← hai, ← hx2]; exact hx0'
  obtain ⟨hp, -, -⟩ := hst0.fresh_unique rule_names_nodup hst0' (by decide) (by decide) he
  have ev := hsti.event
  rw [hp] at ev
  have := (hl _ _ 0 0 (p'.length + Start.nFresh + 1 + 0) _ _ ev hst2.event (by simp [Rule.instAt, mkInstance, Start2, Prem.isLinear])
    (by simp [Rule.instAt, mkInstance, Start2, Prem.isLinear])).1
  simp [Start, Start2, Step] at this hle2 hlt ⊢
  omega

end FreshOrderingTest
