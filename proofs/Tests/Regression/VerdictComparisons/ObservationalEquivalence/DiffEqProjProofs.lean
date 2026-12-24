/-
  Scan 2, diff track: `Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffEqProj.spthy` (diff mode), the smallest of 22
  accepted theories that the equation fuzzer `efuzz.py` found
  (Tamarin verifies, the frames are not statically equivalent). Tamarin (`--diff --prove`,
  default options) reports `Observational_equivalence : verified (37 steps)`; Lean refutes the generated
  statement.

  The rule `out` outputs `diff(g(~x), ~x)`; the equation is `f(g(y), x) = x`. On the left, the
  environment computes `f(out 0, out 0) = f(g(~x), g(~x))`, which rewrites to `g(~x)`, i.e.
  `out 0`; on the right, `f(~x, ~x)` is a normal form other than `~x`. The left side runs `out`
  (silent), receives its output and tests `f(out 0, out 0) = out 0`; on the right, the received
  output is the fresh value of some `out` step, and the test fails.

  Cause (Tamarin): `destructionRules` in `lib/theory/src/Theory/Tools/IntruderRules.hs` derives
  an equation's deconstruction rules along the path to the right-hand side's position, with a
  `!KD` premise on that path. Here the right-hand side `x` is itself an argument of `f`, so the
  only rule would conclude its own premise (`!KD(x), !KU(g(y)) --> !KD(x)`), and `irule` drops it
  ("term already in premises": `t' as i /= rhs`, `rhs `notElem` uprems`); no rule takes `g(y)`
  as a `!KD` premise. For deduction this loses nothing; in diff mode whether `f(g(y), x)`
  rewrites is observable (the environment's equality test), and the left's dependency graph of
  the test, which needs a normal-form derivation of `f(g(~x), g(~x))`, is never explored.
  Related to issue #849 (open: missing deconstruction rules
  in equivalence mode). The concrete values are compared with `native_decide`, as the replay
  evaluates traces.
-/
import Regression.VerdictComparisons.ObservationalEquivalence.DiffEqProj
import TamarinDyLean.Diff.Rename

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace DiffEqProj

#tamarin_disjointness

abbrev Ent := Entry Fact Action

/-- `f(out 0, out 0)` and `out 0`. -/
def ρ₁ : Recipe := .app "f" [.out 0, .out 0]
def ρ₂ : Recipe := .out 0

/-- After one step of `out` on the left. -/
def es1 : List Ent := [] ++ left.out.okAt ⟨⟩ [] 0

theorem linear_es1 : LinearE es1 := linearE_okAt_nil linearE_nil _ _ _

theorem frame_es1 : frameE es1 = left.out.outs ⟨⟩ (freshVec 0 1) := by
  unfold es1
  rw [List.nil_append]
  erw [frameE_okAt]
  rfl

/-- The concrete values (evaluated): the test succeeds on the left's frame ... -/
theorem left_eq : (Recipe.eval sig (left.out.outs ⟨⟩ (freshVec 0 1)) ρ₁ ==
    Recipe.eval sig (left.out.outs ⟨⟩ (freshVec 0 1)) ρ₂) = true := by
  native_decide

theorem left_isSome : (Recipe.eval sig (left.out.outs ⟨⟩ (freshVec 0 1)) ρ₁).isSome = true := by
  native_decide

/-- ... and fails on the right's, whose `out 0` is a fresh value. -/
theorem right_ne : (Recipe.eval sig [freshValue 0 32] ρ₁ == Recipe.eval sig [freshValue 0 32] ρ₂) = false := by
  native_decide

theorem noAC : NoAC sig := ⟨rfl, rfl, rfl, rfl⟩

/-- The left side's run: `out` (silent), then it receives the output and tests `ρ₁ = ρ₂`. -/
theorem left_run : WTraceE sig left.rules left.Restrictions ([] ++ [.recv] ++ [.test ρ₁ ρ₂]) es1 [.net 0] := by
  have h1 : StepE sig left.rules left.Restrictions [] [] (.rule (⟨0, by decide⟩ : Fin left.rules.length) []) es1 [] :=
    StepE.rule (rules := left.rules) [] [] ⟨0, by decide⟩ (⟨⟩ : left.out.Vars) [] trivial
      (by simp [Rule.checksAt, left.out, checkOK]) linear_es1 trivial
  refine wtraceE_rule_recv_test h1 (by rw [frame_es1]; simp [left.out]) ?_ ?_ linear_es1 trivial
  · simp only [frame_es1]; exact left_isSome
  · simp only [frame_es1]; exact beq_iff_eq.1 left_eq

/-- **Tamarin's verdict refuted**: the two sides are not observationally equivalent. On the
    right, every output is a fresh value (of some `out` step), and the test fails on every
    fresh value (`not_test_fresh`: the environment cannot tell fresh values apart). -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := by
  refine not_obs_of_recv_test trace_disjoint left_run (fun v => ∃ t, v = freshValue t 32) ?_ ?_
  · intro es vs i hs es' hP hE m hm
    cases hE with
    | rule j σ hs hwf hc hl hres =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ with
      | 0, hj, σ =>
        change m ∈ frameE (es ++ right.out.okAt σ hs es.length) at hm
        rw [frameE_append] at hm
        erw [frameE_okAt] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hP m hm
        · simp [right.out, freshVec_get] at hm
          exact ⟨_, hm⟩
      | n + 1, hj, _ => exact absurd hj (by simp [right.rules])
  · rintro v ⟨t, rfl⟩
    refine not_test_fresh bytes_disjoint noAC (t := 0) (s := 32) ?_ t 32
    rintro ⟨-, he⟩
    have := right_ne
    rw [he] at this
    simp at this

end DiffEqProj
