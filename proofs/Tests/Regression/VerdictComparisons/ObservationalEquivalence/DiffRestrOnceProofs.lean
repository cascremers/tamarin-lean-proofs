/-
  Scan 2, diff track: `Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffRestrOnce.spthy` (diff mode). Tamarin
  (`--diff --prove`, default options) reports `Observational_equivalence : verified (40 steps)`;
  Lean refutes the generated statement.

  The rule `A` outputs `'a'` and logs `EvA()`. The restriction `once [right]` lets the right
  side log `EvA()` at most once, the left side as often as it likes. The left side runs `A`
  twice (silent steps), the environment receives both outputs (its first two visible steps)
  and tests `out 0 = out 1`, which succeeds on the left. On the right, the network holds at
  most one message `'a'` (a second `A` violates `once`), so the second `recv` is impossible.

  Cause (Tamarin): restrictions in diff mode are evaluated on the mirror of each dependency
  graph that the backward search explores for one rule instance. The graph of `A` contains one
  instance of `A`, its mirror satisfies `once`, and Tamarin finds a mirror for every graph.
  A restriction that relates two rule instances never applies to such a graph (Tamarin issue
  #324, "Restrictions incorrectly handled in diff mode", open since 2019).
-/
import Regression.VerdictComparisons.ObservationalEquivalence.DiffRestrOnce
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace DiffRestrOnce

#tamarin_disjointness

abbrev Ent := Entry Fact Action

/-- After one step of `A` on the left. -/
def es1 : List Ent := [] ++ left.A.okAt ⟨⟩ [] 0

/-- After two steps of `A` on the left. -/
def es2 : List Ent := es1 ++ left.A.okAt ⟨⟩ [] es1.length

theorem linear_es1 : LinearE es1 := linearE_okAt_nil linearE_nil _ _ _

theorem linear_es2 : LinearE es2 := linearE_okAt_nil linear_es1 _ _ _

theorem frame_es2 : frameE es2 = [pub "a", pub "a"] := by
  unfold es2 es1
  rw [frameE_append, frameE_append]
  erw [frameE_okAt]
  rfl

theorem snoc_eq_pair {α : Type} {w : List α} {o a b : α} (h : w ++ [o] = [a, b]) : w = [a] ∧ o = b := by
  cases w with
  | nil => simp at h
  | cons x w =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := snoc_eq_single h
    exact ⟨rfl, rfl⟩

/-- The left side's run: `A` twice (silent), it receives both outputs, then the test
    `out 0 = out 1`. -/
theorem left_run : WTraceE sig left.rules left.Restrictions
    ([] ++ [.recv] ++ [.recv] ++ [.test (.out 0) (.out 1)]) es2 [.net 0, .net 1] := by
  have h1 : StepE sig left.rules left.Restrictions [] [] (.rule (⟨0, by decide⟩ : Fin left.rules.length) []) es1 [] :=
    StepE.rule (rules := left.rules) [] [] ⟨0, by decide⟩ (⟨⟩ : left.A.Vars) [] trivial
      (by simp [Rule.checksAt, left.A, checkOK]) linear_es1 trivial
  have h2 : StepE sig left.rules left.Restrictions es1 [] (.rule (⟨0, by decide⟩ : Fin left.rules.length) []) es2 [] :=
    StepE.rule (rules := left.rules) es1 [] ⟨0, by decide⟩ (⟨⟩ : left.A.Vars) [] trivial
      (by simp [Rule.checksAt, left.A, checkOK]) linear_es2 trivial
  have hl : (frameE es2).length = 2 := by rw [frame_es2]; rfl
  have r1 : StepE sig left.rules left.Restrictions es2 [] .recv es2 [.net 0] :=
    .recv es2 [] 0 (by omega) List.not_mem_nil
  have r2 : StepE sig left.rules left.Restrictions es2 [.net 0] .recv es2 [.net 0, .net 1] :=
    .recv es2 [.net 0] 1 (by omega) (by simp)
  have h3 : StepE sig left.rules left.Restrictions es2 [.net 0, .net 1] (.test (.out 0) (.out 1)) es2
      [.net 0, .net 1] := by
    refine .test es2 _ _ _ ?_ ?_ linear_es2 trivial
    · simp [viewE, viewOf, Seen.value, Recipe.eval, frame_es2]
    · simp [viewE, viewOf, Seen.value, Recipe.eval, frame_es2]
  exact .test (.recv (.recv (.rule (.rule .nil h1) h2) r1) r2) h3

/-- A rule step of the right side has no premise handles. -/
theorem right_hs {σ : right.A.Vars} {hs : List Nat} {es : List Ent}
    (h : right.A.checksAt σ hs es) : hs = [] := by
  unfold Rule.checksAt at h
  match hs, h.1 with
  | [], _ => rfl

/-- The right side's entries after one `A`. -/
abbrev A0 : List Ent := [] ++ right.A.okAt ⟨⟩ [] 0

theorem frame_A0 : frameE A0 = [pub "a"] := by
  unfold A0
  rw [List.nil_append]
  erw [frameE_okAt]; rfl

/-- The right side's first `A`. -/
theorem right_first {vs : List Seen} {i : Nat} {hs : List Nat} {es' : List Ent}
    (hE : StepE sig right.rules right.Restrictions [] vs (.rule i hs) es' vs) : es' = A0 := by
  cases hE with
  | rule j σ hs hwf hc hl hres =>
    obtain ⟨jv, hj⟩ := j
    match jv, hj, σ, hc with
    | 0, hj, σ, hc =>
      change right.A.checksAt σ hs [] at hc
      have hs0 := right_hs hc
      subst hs0
      rfl
    | n + 1, hj, _, _ => exact absurd hj (by simp [right.rules])

/-- The right side cannot run `A` a second time (`once`). -/
theorem right_second {vs : List Seen} {i : Nat} {hs : List Nat} {es' : List Ent}
    (hE : StepE sig right.rules right.Restrictions A0 vs (.rule i hs) es' vs) : False := by
  cases hE with
  | rule j σ hs hwf hc hl hres =>
    obtain ⟨jv, hj⟩ := j
    match jv, hj, σ, hc, hres with
    | 0, hj, σ, hc, hres =>
      change right.A.checksAt σ hs A0 at hc
      change right.once (build (A0 ++ right.A.okAt σ hs A0.length)) ∧ True at hres
      have hs0 := right_hs hc
      subst hs0
      -- The second `EvA()`, and the first one, still in the trace.
      have h2 := actionAt_okAt trace_disjoint ([] ++ right.A.okAt ⟨⟩ [] 0) right.A σ []
        (a := Action.EvA) (by simp [right.A])
      have h1 : ActionAt (build (([] ++ right.A.okAt ⟨⟩ [] 0) ++ right.A.okAt σ []
          ([] ++ right.A.okAt ⟨⟩ [] 0).length)) 0 (LAction.user Action.EvA) := by
        refine actionAt_build trace_disjoint (ri := right.A.instAt ⟨⟩ [] 0) ?_ ?_
        · rw [List.getElem?_append_left (by simp [Rule.okAt, okEntries, right.A]), List.nil_append]
          exact okAt_event right.A ⟨⟩ [] 0
        · simp [Rule.instAt, mkInstance, right.A]
      have := hres.1 _ _ ⟨h1, h2⟩
      simp [Rule.okAt, okEntries, right.A] at this
    | n + 1, hj, _, _, _ => exact absurd hj (by simp [right.rules])

/-- **Tamarin's verdict refuted**: the two sides are not observationally equivalent. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := by
  refine not_obs_of_test trace_disjoint left_run
    (fun w (es : List Ent) vs => (w = [] → (es = [] ∨ es = A0) ∧ vs = []) ∧
      (w = [.recv] → es = A0 ∧ vs = [.net 0]) ∧ (w = [.recv, .recv] → False))
    ⟨fun _ => ⟨.inl rfl, rfl⟩, fun h => by simp at h, fun h => by simp at h⟩ ?_ ?_ ?_
  · -- Before the second `recv`, the right side runs `A` at most once.
    intro w es vs i hs es' ⟨h1, h2, h3⟩ hE
    refine ⟨fun hw => ?_, fun hw => ?_, h3⟩
    · obtain ⟨hes, hvs⟩ := h1 hw
      rcases hes with rfl | rfl
      · exact ⟨.inr (right_first hE), hvs⟩
      · exact (right_second hE).elim
    · obtain ⟨rfl, -⟩ := h2 hw
      exact (right_second hE).elim
  · intro w es vs l o es' vs' ⟨h1, h2, _⟩ hE hv
    have hl := visible_eq hv
    subst hl
    refine ⟨fun hw => by simp at hw, fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨rfl, rfl⟩ := snoc_eq_single hw
      obtain ⟨hes, rfl⟩ := h1 rfl
      cases hE with
      | recv i hi hn =>
        rcases hes with rfl | rfl
        · simp [frameE] at hi
        · rw [frame_A0] at hi
          have : i = 0 := by simp at hi; omega
          subst this
          exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := snoc_eq_pair hw
      obtain ⟨rfl, rfl⟩ := h2 rfl
      cases hE with
      | recv i hi hn =>
        rw [frame_A0] at hi
        have : i = 0 := by simp at hi; omega
        subst this
        simp at hn
  · intro es vs ⟨_, _, h3⟩ _
    exact (h3 rfl).elim

end DiffRestrOnce
