/-
  Design document §16 (D70): `AlwaysStarts` and `AlwaysStartsWhenEnds` of
  `manual/code/InductionExample.spthy`, without hypotheses.

  `start` stores `A(x)` for its fresh `x`; `repeat` consumes `A(x)` and stores it again. Every stored
  `A(x)` comes from a `start` step that logs `Start(x)` (induction on positions), and both `repeat` and
  `finish` consume a stored `A(x)`.
-/
import Distribution.manual.code.InductionExample.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace InductionExample

#tamarin_disjointness

section

variable {es : List (Entry Fact Action)}

/-- **Every stored `A(x)` comes from a `start` step that logs `Start(x)`.** -/
theorem a_started (hes : ReachableE rules es) {x : Bytes} :
    ∀ t : Nat, es[t]? = some (.st (.user (Fact.A x))) → ∃ j, ActionAt (build es) j (LAction.user (Action.Start x)) := by
  intro t
  refine Nat.strongRecOn (motive := fun t => es[t]? = some (.st (.user (Fact.A x))) →
    ∃ j, ActionAt (build es) j (LAction.user (Action.Start x))) t ?_
  intro t ih ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  all_goals try (simp [start, «repeat», finish] at hm; done)
  · simp only [start, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.A.injEq] at hf
      refine ⟨_, (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, ?_⟩⟩
      simp [Rule.instAt, mkInstance, start, hf]
  · simp only [«repeat», List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.A.injEq] at hf
      have hln : hs.length = 1 := by have := hstep.checks.1; simpa [«repeat»] using this
      match hs, hln with
      | [t'], _ =>
        obtain ⟨hlt, hf'⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [«repeat»]))
        simp only [«repeat», List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hlt hf'
        rw [hf] at hf'
        exact ih t' (by omega) hf'

/-- An action of a step with the single premise `A(σ.x)` (`repeat` or `finish`): `Start(σ.x)` is logged. -/
theorem consumer_started (hes : ReachableE rules es) {r : Rule Fact Action} {pre : List (Entry Fact Action)}
    {σ : r.Vars} {hs : List Nat} {x : Bytes} (hstep : StepAt rules es pre r σ hs)
    (hp : r.prems σ (freshVec pre.length r.nFresh) = [Prem.linear (LFact.user (Fact.A x))]) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.Start x)) := by
  have hln : hs.length = 1 := by have := hstep.checks.1; simpa [hp] using this
  match hs, hln with
  | [t'], _ =>
    obtain ⟨-, hf'⟩ := hstep.prem _ (List.getElem_mem (n := 0) (by simp [hp]))
    simp only [hp, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hf'
    exact a_started hes t' hf'

end

theorem AlwaysStarts_proof : AlwaysStarts := by
  rintro tr h - - x i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, -, -, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  all_goals try (simp [start, «repeat», finish] at hact; done)
  simp only [«repeat», List.mem_singleton, Action.Loop.injEq] at hact
  exact consumer_started hes hstep (by simp [«repeat», hact])

theorem AlwaysStartsWhenEnds_proof : AlwaysStartsWhenEnds := by
  rintro tr h - - x i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, -, -, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl
  all_goals try (simp [start, «repeat», finish] at hact; done)
  simp only [finish, List.mem_singleton, Action.End.injEq] at hact
  exact consumer_started hes hstep (by simp [finish, hact])

end InductionExample
