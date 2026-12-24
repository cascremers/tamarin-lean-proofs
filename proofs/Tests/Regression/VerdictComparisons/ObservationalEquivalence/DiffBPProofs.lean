/-
  The review of 1 December 2026, finding 4 (`Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffBP.spthy`, diff mode, bilinear
  pairing). Tamarin (`--diff --prove`) reports an attack on `Observational_equivalence` through
  its deconstruction rule `Destrd_em`; Lean refutes the generated statement (D103), now that the
  environment has Tamarin's bilinear-pairing deconstructions (D294, `Diff.destrApplies`).
  The rule `Gen` outputs `diff(pmult(~s, 'P'), ~r)`. On the left, the deconstruction
  `em(out 0, out 0)` applies (its arguments are `pmult`s: `Destrd_em`); on the right, `out 0`
  is the fresh value `~r` and it does not apply. The left side runs `Gen` (silent), receives its
  output and tests `em(out 0, out 0) = em(out 0, out 0)`, which succeeds; on the right, the
  received output is the fresh value `~r` of some `Gen` step, so the test's recipe does not
  apply. The left's value is evaluated with `native_decide`, as the replay evaluates traces.
-/
import Regression.VerdictComparisons.ObservationalEquivalence.DiffBP
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace DiffBP

#tamarin_disjointness

abbrev Ent := Entry Fact Action

/-- The deconstruction `em(out 0, out 0)` (Tamarin's `Destrd_em`). -/
def ρ₁ : Recipe := .destr "em" [.out 0, .out 0]

/-- After one step of `Gen` on the left. -/
def es1 : List Ent := [] ++ left.Gen.okAt ⟨⟩ [] 0

theorem linear_es1 : LinearE es1 := linearE_okAt_nil linearE_nil _ _ _

theorem frame_es1 : frameE es1 = left.Gen.outs ⟨⟩ (freshVec 0 2) := by
  unfold es1
  rw [List.nil_append]
  erw [frameE_okAt]
  rfl

/-- The concrete values (evaluated): the deconstruction applies on the left's frame ... -/
theorem left_isSome : (Recipe.eval sig (left.Gen.outs ⟨⟩ (freshVec 0 2)) ρ₁).isSome = true := by
  native_decide

/-- ... and not on a fresh value (the right's outputs): its root is not `pmult`. -/
theorem eval_fresh (t : Nat) : Recipe.eval sig [freshValue t 32] ρ₁ = none := by
  have hv : (freshValue t 32 : Bytes).view? AppF = none := bytes_disjoint.app_rnd t 32
  have hdh : sig.dh = true := rfl
  have hbp : sig.bp = true := rfl
  have hpub : sig.isPublic "em" 2 = true := by decide
  simp [ρ₁, Recipe.eval, Recipe.evalList, destrApplies, rootSym, hv, hdh, hbp, hpub]

/-- The left side's run: `Gen` (silent), then it receives the output and tests `ρ₁ = ρ₁`. -/
theorem left_run : WTraceE sig left.rules left.Restrictions ([] ++ [.recv] ++ [.test ρ₁ ρ₁]) es1 [.net 0] := by
  have h1 : StepE sig left.rules left.Restrictions [] [] (.rule (⟨0, by decide⟩ : Fin left.rules.length) []) es1 [] :=
    StepE.rule (rules := left.rules) [] [] ⟨0, by decide⟩ (⟨⟩ : left.Gen.Vars) [] trivial
      (by simp [Rule.checksAt, left.Gen, checkOK]) linear_es1 trivial
  refine wtraceE_rule_recv_test h1 (by rw [frame_es1]; simp [left.Gen]) ?_ rfl linear_es1 trivial
  simp only [frame_es1]; exact left_isSome

/-- **Tamarin's attack, in Lean**: the two sides are not observationally equivalent. On the
    right, every output is a fresh value (`~r` of some `Gen` step), on which the deconstruction
    does not apply. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := by
  refine not_obs_of_recv_test trace_disjoint left_run (fun v => ∃ t, v = freshValue t 32) ?_ ?_
  · intro es vs i hs es' hP hE m hm
    cases hE with
    | rule j σ hs hwf hc hl hres =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ with
      | 0, hj, σ =>
        change m ∈ frameE (es ++ right.Gen.okAt σ hs es.length) at hm
        rw [frameE_append] at hm
        erw [frameE_okAt] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hP m hm
        · simp [right.Gen, freshVec_get] at hm
          exact ⟨_, hm⟩
      | n + 1, hj, _ => exact absurd hj (by simp [right.rules])
  · rintro v ⟨t, rfl⟩ h1
    rw [eval_fresh] at h1
    cases h1

end DiffBP
