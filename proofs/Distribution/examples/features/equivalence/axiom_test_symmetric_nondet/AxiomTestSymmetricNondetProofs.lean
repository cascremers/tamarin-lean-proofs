/-
  `features/equivalence/axiom_test_symmetric_nondet` (diff mode): Tamarin finds an attack on observational equivalence (found trace, 4 steps);
  Lean refutes the equivalence (decision D103).

  The mirror image of `axiom_test_symmetric`: `crazy [right]` forbids the only rule on the
  right, and the left outputs `enc(~k, ~k, ~n1)` and `enc(~k, ~k, ~n2)`.
-/
import Distribution.examples.features.equivalence.axiom_test_symmetric_nondet.Theory
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace restriction_test_symmetric_nondet

#tamarin_disjointness

/-- The right side takes no protocol step: the action of `Out_enc_twice` violates `crazy`. -/
theorem right_blocked (es : List (Entry Fact Action)) (vs : List Seen) (i : Nat) (hs : List Nat)
    (es' : List (Entry Fact Action))
    (h : StepE sig right.rules right.Restrictions es vs (.rule i hs) es' vs) : False := by
  cases h with
  | rule j σ hs hwf hc hl hres =>
    obtain ⟨jv, hj⟩ := j
    match jv, hj, σ, hres with
    | 0, hj, σ, hres =>
      change right.crazy (build (es ++ right.Out_enc_twice.okAt σ hs es.length)) ∧ True at hres
      exact hres.1 ⟨_, actionAt_okAt trace_disjoint es _ σ hs List.mem_cons_self⟩
    | n + 1, hj, _, _ => exact absurd hj (by simp [right.rules])

/-- **Tamarin's attack, in Lean**: the two sides are not observationally equivalent. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence :=
  not_obs_of_blocked trace_disjoint
    (.rule .nil (StepE.rule (rules := left.rules) [] [] ⟨0, by decide⟩ (⟨⟩ : left.Out_enc_twice.Vars) [] trivial
      (by simp [Rule.checksAt, left.Out_enc_twice, checkOK]) (linearE_okAt_nil linearE_nil _ _ _) trivial))
    (by
      change 0 < (frameE (([] : List (Entry Fact Action)) ++ left.Out_enc_twice.okAt (⟨⟩ : left.Out_enc_twice.Vars) [] 0)).length
      rw [List.nil_append]; erw [frameE_okAt]; simp [left.Out_enc_twice])
    (linearE_okAt_nil linearE_nil _ _ _) trivial right_blocked

end restriction_test_symmetric_nondet
