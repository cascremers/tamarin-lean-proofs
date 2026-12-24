/-
  `features/equivalence/PubTest` (diff mode): Tamarin reports an attack on observational
  equivalence (found trace, 7 steps), but the two sides *are* observationally equivalent; Lean
  proves it (decision D103).

  The bi-rule `[] --> [Out(diff($A, $B))]` has the left projection `[] --> [Out($A)]` and the
  right projection `[] --> [Out($B)]`: both sides output any public name, the same system up to
  the name of a variable. Tamarin's diff-equivalence (BDS15, Definition 4) is stronger than
  observational equivalence: it requires the *mirror* of each dependency graph, the same
  instances of the bi-system's rules (here with the same `$A` and `$B`), on the other side. The
  left instance with `$A = 'a', $B = 'b'` outputs `'a'`, its mirror `'b'`, hence Tamarin's
  "attack"; observational equivalence matches the left's output `'a'` by the right instance
  with `$B = 'a'`. The theory's comment ("this must lead to attacks") describes
  diff-equivalence.

  The proof: lockstep equivalence (notion (c)) with the identity on lists of entries and views.
-/
import Distribution.examples.features.equivalence.PubTest.Theory
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace PubTest

#tamarin_disjointness

abbrev Ent := Entry Fact Action

theorem okAt_same (σ : left.Out_pub.Vars) (hs : List Nat) (L : Nat) :
    left.Out_pub.okAt σ hs L = right.Out_pub.okAt ⟨σ.A⟩ hs L := rfl

theorem okAt_same' (σ : right.Out_pub.Vars) (hs : List Nat) (L : Nat) :
    right.Out_pub.okAt σ hs L = left.Out_pub.okAt ⟨σ.B⟩ hs L := rfl

theorem checks_same (σ : left.Out_pub.Vars) (hs : List Nat) (es : List Ent) :
    left.Out_pub.checksAt σ hs es ↔ right.Out_pub.checksAt ⟨σ.A⟩ hs es := Iff.rfl

theorem checks_same' (σ : right.Out_pub.Vars) (hs : List Nat) (es : List Ent) :
    right.Out_pub.checksAt σ hs es ↔ left.Out_pub.checksAt ⟨σ.B⟩ hs es := Iff.rfl

/-- **Lockstep equivalence** (notion (c)): the sides take the same steps on the same entries,
    with the same view. -/
theorem lockstep :
    Tamarin.Diff.LockstepEquivalence sig left.rules left.Restrictions right.rules right.Restrictions := by
  refine lockstep_of_entries trace_disjoint (fun esL vsL esR vsR => esL = esR ∧ vsL = vsR) ⟨rfl, rfl⟩ ?_ ?_
  · rintro esL vsL _ _ ⟨rfl, rfl⟩ l esL' vsL' hL
    refine ⟨esL', vsL', ?_, rfl, rfl⟩
    cases hL with
    | fresh s hl hr => exact .fresh _ _ s hl trivial
    | send ρ m hm hl hr => exact .send _ _ ρ m hm hl trivial
    | test ρ₁ ρ₂ h1 h2 hl hr => exact .test _ _ ρ₁ ρ₂ h1 h2 hl trivial
    | recv i hi hn => exact .recv _ _ i hi hn
    | elem ρ x m hx hm => exact .elem _ _ ρ x m hx hm
    | rule j σ hs hwf hc hl hr =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hwf, hc, hl with
      | 0, hj, σ, hwf, hc, hl =>
        have e : (left.rules.get ⟨0, hj⟩).okAt σ hs esL.length =
            right.Out_pub.okAt ⟨(σ : left.Out_pub.Vars).A⟩ hs esL.length := okAt_same σ hs _
        rw [e] at hl ⊢
        exact StepE.rule (rules := right.rules) esL vsL ⟨0, by decide⟩ (⟨(σ : left.Out_pub.Vars).A⟩ : right.Out_pub.Vars)
          hs hwf ((checks_same σ hs esL).1 hc) hl trivial
      | n + 1, hj, _, _, _, _ => exact absurd hj (by simp [left.rules])
  · rintro esL vsL _ _ ⟨rfl, rfl⟩ l esR' vsR' hR
    refine ⟨esR', vsR', ?_, rfl, rfl⟩
    cases hR with
    | fresh s hl hr => exact .fresh _ _ s hl trivial
    | send ρ m hm hl hr => exact .send _ _ ρ m hm hl trivial
    | test ρ₁ ρ₂ h1 h2 hl hr => exact .test _ _ ρ₁ ρ₂ h1 h2 hl trivial
    | recv i hi hn => exact .recv _ _ i hi hn
    | elem ρ x m hx hm => exact .elem _ _ ρ x m hx hm
    | rule j σ hs hwf hc hl hr =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hwf, hc, hl with
      | 0, hj, σ, hwf, hc, hl =>
        have e : (right.rules.get ⟨0, hj⟩).okAt σ hs esL.length =
            left.Out_pub.okAt ⟨(σ : right.Out_pub.Vars).B⟩ hs esL.length := okAt_same' σ hs _
        rw [e] at hl ⊢
        exact StepE.rule (rules := left.rules) esL vsL ⟨0, by decide⟩ (⟨(σ : right.Out_pub.Vars).B⟩ : left.Out_pub.Vars)
          hs hwf ((checks_same' σ hs esL).1 hc) hl trivial
      | n + 1, hj, _, _, _, _ => exact absurd hj (by simp [right.rules])

/-- **Observational equivalence of `PubTest`**, although Tamarin reports an attack on
    diff-equivalence. -/
theorem Observational_equivalence_proof : Observational_equivalence :=
  lockstep.observational

end PubTest
