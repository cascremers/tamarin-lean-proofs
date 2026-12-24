/-
  `features/equivalence/N5N6DiffTest` (diff mode): Tamarin finds an attack on observational
  equivalence (found trace, 8 steps); Lean refutes the equivalence (decision D103).

  The rule `Test` outputs `h($A)` on the left, for a public name `$A` of the rule's choice, and a
  fresh value on the right. The environment receives an output and tests `out 0 = h('A')`: the
  left can output `h('A')`, while every message the right outputs (and every random value of
  the environment) is a fresh value, never a hash.
-/
import Distribution.examples.features.equivalence.N5N6DiffTest.Theory
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace N5N6DiffTest

#tamarin_disjointness

abbrev Ent := Entry Fact Action

def litA : ByteArray := "A".toUTF8

theorem fresh_isFresh (t s : Nat) : isFresh (freshValue t s) = true := by
  simp [isFresh, freshValue, BytesView.view?_pack]

/-- No equation has `h` at its root. -/
theorem app_h (xs : List Bytes) : Tamarin.app sig "h" xs = Tamarin.node "h" xs := by
  unfold Tamarin.app
  simp [sig, Semantics.Signature.merge, Semantics.Signature.pairing, Semantics.Signature.hashing, Semantics.RRule.rewrite?]
  rfl

theorem fresh_ne_h {x : Bytes} (hx : isFresh x = true) (xs : List Bytes) : x ≠ Tamarin.app sig "h" xs := by
  rw [app_h]; rintro rfl; simp [isFresh, bytes_disjoint.rnd_node] at hx

theorem test_checks_left {σ : left.Test.Vars} {hs : List Nat} {es : List Ent} :
    left.Test.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, -⟩
    simpa [left.Test] using hl
  · rintro rfl
    simp [left.Test, checkOK]

/-- After `Test` with `$A = 'A'`, on the left. -/
def es1 : List Ent := [] ++ left.Test.okAt ⟨pub "A"⟩ [] 0

theorem frame_es1 : frameE es1 = [Tamarin.app sig "h" [pub "A"]] := by
  unfold es1
  rw [List.nil_append]
  erw [frameE_okAt]
  rfl

theorem eval_hA (fr : List Bytes) :
    Recipe.eval sig fr (.app "h" [.lit litA]) = some (Tamarin.app sig "h" [pub "A"]) := by
  simp only [Recipe.eval, Recipe.evalList]
  rfl

/-- The left side's run: `Test` (silent), then it receives the output, then the test
    `out 0 = h('A')`. -/
theorem left_run : WTraceE sig left.rules left.Restrictions
    ([] ++ [.recv] ++ [.test (.out 0) (.app "h" [.lit litA])]) es1 [.net 0] := by
  have h1 : StepE sig left.rules left.Restrictions [] [] (.rule (⟨0, by decide⟩ : Fin left.rules.length) []) es1 [] :=
    StepE.rule (rules := left.rules) [] [] ⟨0, by decide⟩ ⟨pub "A"⟩ [] (isPub_pub "A") (test_checks_left.2 rfl)
      (linearE_okAt_nil linearE_nil _ _ _) trivial
  refine wtraceE_rule_recv_test h1 (by simp [frame_es1]) ?_ ?_ (linearE_okAt_nil linearE_nil _ _ _) trivial
  · simp [Recipe.eval, frame_es1]
  · rw [eval_hA]; simp [Recipe.eval, frame_es1]

/-- **Tamarin's attack, in Lean**: the two sides are not observationally equivalent. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := by
  refine not_obs_of_entries_inv trace_disjoint left_run
    (fun es vs => (∀ m ∈ frameE es, isFresh m = true) ∧ NetOnly vs) ⟨by simp [frameE], NetOnly.nil⟩
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro es vs i hs es' ⟨hI, hn⟩ hE
    refine ⟨?_, hn⟩
    cases hE with
    | rule j σ hs hwf hc hl hres =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ with
      | 0, hj, σ =>
        intro m hm
        change m ∈ frameE (es ++ right.Test.okAt σ hs es.length) at hm
        rw [frameE_append] at hm
        erw [frameE_okAt] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact hI m hm
        · simp [right.Test, right.Test.f, freshVec_get] at hm
          subst hm
          exact fresh_isFresh _ _
      | n + 1, hj, _ => exact absurd hj (by simp [right.rules])
  · intro es vs s ⟨hI, hn⟩
    refine ⟨fun m hm => ?_, hn.append_net _⟩
    rw [frameE_append] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hI m hm
    · simp [frameE, Entry.net?] at hm
      subst hm
      exact fresh_isFresh _ _
  · intro es vs m ⟨hI, hn⟩
    refine ⟨fun m' hm => ?_, hn⟩
    rw [frameE_append] at hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hI m' hm
    · simp [frameE, Entry.net?] at hm
  · intro es vs i ⟨hI, hn⟩ _
    exact ⟨hI, hn.append_net _⟩
  · intro es vs ρ x m _ _ hm
    exact absurd hm (not_mem_elems rfl)
  · intro es vs ⟨hI, hn⟩ h1 e
    rw [eval_hA] at e
    simp only [Recipe.eval] at e h1
    cases h0 : (viewE es vs)[0]? with
    | none => rw [h0] at h1; cases h1
    | some m =>
      rw [h0] at e
      cases e
      exact fresh_ne_h (hI _ (viewOf_mem hn (List.mem_of_getElem? h0))) _ rfl
end N5N6DiffTest
