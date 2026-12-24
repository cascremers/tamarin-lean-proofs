/-
  Scan 2, diff track: `Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffEqShape.spthy` (diff mode), a second mechanism
  behind the equation fuzzer's candidates (`efuzz.py`). Tamarin (`--diff --prove`, default
  options) reports `Observational_equivalence : verified (44 steps)`; Lean refutes the generated
  statement.

  The rule `out` outputs `diff(~x, g(~x))`; the equation is `f(g(g(x))) = g(x)`. On the right, the
  environment builds `g(out 0) = g(g(~x))` and applies `f`: the result rewrites to `g(~x)`, i.e.
  `out 0`; on the left, `f(g(~x))` is a normal form other than `~x`. The right side runs `out`
  (silent), receives its output and tests `f(g(out 0)) = out 0`; on the left, the received output
  is the fresh value of some `out` step (fresh values are indistinguishable: `not_test_fresh`),
  and the test fails.

  Cause (Tamarin): the equation's deconstruction rule `!KD(g(g(x))) --> !KD(g(x))` needs a
  received (`!KD`) `g(g(x))`; here the environment constructed it itself (`!KU`), and normal
  dependency graphs neither deconstruct constructed terms nor construct non-normal ones
  (`f(g(g(~x)))`). For deduction this loses nothing (the result is a subterm of what the
  environment built); in diff mode whether the equation applies is observable, and the right's
  dependency graph of the test is never explored. Related to issue #849. The concrete values
  are compared with `native_decide`, as the replay evaluates traces.
-/
import Regression.VerdictComparisons.ObservationalEquivalence.DiffEqShape
import TamarinDyLean.Diff.Rename

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace DiffEqShape

#tamarin_disjointness

abbrev Ent := Entry Fact Action

/-- `f(g(out 0))` and `out 0`. -/
def ρ₁ : Recipe := .app "f" [.app "g" [.out 0]]
def ρ₂ : Recipe := .out 0

/-- After one step of `out` on the right. -/
def es1 : List Ent := [] ++ right.out.okAt ⟨⟩ [] 0

theorem linear_es1 : LinearE es1 := linearE_okAt_nil linearE_nil _ _ _

theorem frame_es1 : frameE es1 = right.out.outs ⟨⟩ (freshVec 0 1) := by
  unfold es1
  rw [List.nil_append]
  erw [frameE_okAt]
  rfl

/-- The concrete values (evaluated): the test succeeds on the right's frame ... -/
theorem right_eq : (Recipe.eval sig (right.out.outs ⟨⟩ (freshVec 0 1)) ρ₁ ==
    Recipe.eval sig (right.out.outs ⟨⟩ (freshVec 0 1)) ρ₂) = true := by
  native_decide

theorem right_isSome : (Recipe.eval sig (right.out.outs ⟨⟩ (freshVec 0 1)) ρ₁).isSome = true := by
  native_decide

/-- ... and fails on the left's, whose `out 0` is a fresh value. -/
theorem left_ne : (Recipe.eval sig [freshValue 0 32] ρ₁ == Recipe.eval sig [freshValue 0 32] ρ₂) = false := by
  native_decide

theorem noAC : NoAC sig := ⟨rfl, rfl, rfl, rfl⟩

/-- The right side's run: `out` (silent), then it receives the output and tests `ρ₁ = ρ₂`. -/
theorem right_run : WTraceE sig right.rules right.Restrictions ([] ++ [.recv] ++ [.test ρ₁ ρ₂]) es1 [.net 0] := by
  have h1 : StepE sig right.rules right.Restrictions [] [] (.rule (⟨0, by decide⟩ : Fin right.rules.length) []) es1 [] :=
    StepE.rule (rules := right.rules) [] [] ⟨0, by decide⟩ (⟨⟩ : right.out.Vars) [] trivial
      (by simp [Rule.checksAt, right.out, checkOK]) linear_es1 trivial
  refine wtraceE_rule_recv_test h1 (by rw [frame_es1]; simp [right.out]) ?_ ?_ linear_es1 trivial
  · simp only [frame_es1]; exact right_isSome
  · simp only [frame_es1]; exact beq_iff_eq.1 right_eq

/-- **Tamarin's verdict refuted**: the two sides are not observationally equivalent. On the
    left, every output is a fresh value (of some `out` step), and the test fails on every such value
    (a renaming of fresh values: the environment cannot tell fresh values apart). -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := fun h => by
  refine not_obs_of_recv_test trace_disjoint right_run (fun v => ∃ t, v = freshValue t 32) ?_ ?_ (ObservationalEquivalence.symm h)
  · intro es vs i hs es' hP hE m hm
    cases hE with
    | rule j σ hs hwf hc hl hres =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ with
      | 0, hj, σ =>
        change m ∈ frameE (es ++ left.out.okAt σ hs es.length) at hm
        rw [frameE_append] at hm
        erw [frameE_okAt] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hP m hm
        · simp [left.out, freshVec_get] at hm
          exact ⟨_, hm⟩
      | n + 1, hj, _ => exact absurd hj (by simp [left.rules])
  · rintro v ⟨t, rfl⟩
    refine not_test_fresh bytes_disjoint noAC (t := 0) (s := 32) ?_ t 32
    rintro ⟨-, he⟩
    have := left_ne
    rw [he] at this
    simp at this

end DiffEqShape
