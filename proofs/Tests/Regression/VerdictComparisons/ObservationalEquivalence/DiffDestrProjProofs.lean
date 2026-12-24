/-
  Scan 2, diff track: `Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffDestrProj.spthy` (diff mode, a destructor),
  minimised from a candidate of the equation fuzzer (`efuzz.py` with `DESTR=1`: 21 of 200 theories
  Tamarin verifies although the frames are not statically equivalent, 19 accepted). Tamarin
  (`--diff --prove`, default options) reports `Observational_equivalence : verified (37 steps)`;
  Lean refutes the generated statement.

  The rule `out` outputs `diff(~x, g(~x))`; `f` is a destructor with `f(y, g(x)) = y`. On the
  right, the environment's deconstruction `f(out 0, out 0) = f(g(~x), g(~x))` applies and yields
  `g(~x)`, i.e. `out 0`; on the left, `f(~x, ~x)` does not apply (`Recipe.destr` evaluates to
  nothing, D105). The right side runs `out` (silent), receives its output and tests `f(out 0, out
  0) = out 0`; on the left, the received output is the fresh value of some `out` step (fresh
  values are indistinguishable: `not_test_fresh`), and the deconstruction does not apply.

  Cause (Tamarin): as for `DiffEqProj`: the right-hand side `y` is an argument of `f`, so
  `destructionRules` (`IntruderRules.hs`) makes no deconstruction rule for the equation (the only
  candidate concludes its own premise), and the right's dependency graph that applies `f` is
  never explored, although whether `f` applies is
  observable. Related to issue #849. The concrete values are compared with `native_decide`, as
  the replay evaluates traces.
-/
import Regression.VerdictComparisons.ObservationalEquivalence.DiffDestrProj
import TamarinDyLean.Diff.Rename

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace DiffDestrProj

#tamarin_disjointness

abbrev Ent := Entry Fact Action

/-- `f(out 0, out 0)` (a deconstruction) and `out 0`. -/
def ρ₁ : Recipe := .destr "f" [.out 0, .out 0]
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

end DiffDestrProj
