/-
  `features/equivalence/AxiomDiffTest1` (diff mode): Tamarin finds an attack on observational equivalence (found trace, 4 steps);
  Lean refutes the equivalence (decision D103).

  The rule `Test` outputs a fresh value. On the left its action `Never()` is forbidden by the
  restriction `blockLeft [left]`, so the left never outputs anything; the right can. The
  environment tells them apart by receiving an output as its first visible step, which the
  left cannot match (`Tamarin.Diff.not_obs_of_blocked_left`).
-/
import Distribution.examples.features.equivalence.AxiomDiffTest1.Theory
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace AxiomDiffTest1

#tamarin_disjointness

/-- The left side takes no protocol step: the action of `Test` violates `blockLeft`. -/
theorem left_blocked (es : List (Entry Fact Action)) (vs : List Seen) (i : Nat) (hs : List Nat)
    (es' : List (Entry Fact Action))
    (h : StepE sig left.rules left.Restrictions es vs (.rule i hs) es' vs) : False := by
  cases h with
  | rule j σ hs hwf hc hl hres =>
    obtain ⟨jv, hj⟩ := j
    match jv, hj, σ, hres with
    | 0, hj, σ, hres =>
      change left.blockLeft (build (es ++ left.Test.okAt σ hs es.length)) ∧ True at hres
      exact hres.1 _ (actionAt_okAt trace_disjoint es _ σ hs List.mem_cons_self)
    | n + 1, hj, _, _ => exact absurd hj (by simp [left.rules])

/-- **Tamarin's attack, in Lean**: the two sides are not observationally equivalent. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence :=
  not_obs_of_blocked_left trace_disjoint
    (.rule .nil (StepE.rule (rules := right.rules) [] [] ⟨0, by decide⟩ (⟨⟩ : right.Test.Vars) [] trivial
      (by simp [Rule.checksAt, right.Test, checkOK]) (linearE_okAt_nil linearE_nil _ _ _) trivial))
    (by
      change 0 < (frameE (([] : List (Entry Fact Action)) ++ right.Test.okAt (⟨⟩ : right.Test.Vars) [] 0)).length
      rw [List.nil_append]; erw [frameE_okAt]; simp [right.Test])
    (linearE_okAt_nil linearE_nil _ _ _) trivial left_blocked

end AxiomDiffTest1
