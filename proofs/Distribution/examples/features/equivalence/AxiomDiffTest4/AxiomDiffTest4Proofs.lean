/-
  `features/equivalence/AxiomDiffTest4` (diff mode): Tamarin finds an attack on observational
  equivalence (found trace, 4 steps); Lean refutes the equivalence (decision D103).

  The rule `not_match` answers any input `x` with `'a'` and logs `RNeq(x, 'B')`. On the right,
  the restriction `BlockSometimes [right]` forbids `RNeq(t, t)`, so the right does not answer
  the input `'B'`. The environment sends `'B'`, receives an output and tests whether
  `out 0 = 'a'`: on the left, `not_match` answers (a silent step), the environment receives
  `'a'` and the test succeeds; on the right, after sending only `'B'`, nothing has been
  output, so there is nothing to receive.
-/
import Distribution.examples.features.equivalence.AxiomDiffTest4.Theory
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace AxiomDiffTest4

#tamarin_disjointness

abbrev Ent := Entry Fact Action

/-- The public name `'B'`, as a recipe's literal. -/
def litB : ByteArray := "B".toUTF8
def lita : ByteArray := "a".toUTF8

theorem nm_checks_left {σ : left.not_match.Vars} {hs : List Nat} {es : List Ent} :
    left.not_match.checksAt σ hs es ↔ ∃ h, hs = [h] ∧ es[h]? = some (.st (.In σ.x)) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h], _ =>
      simp only [left.not_match, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h, rfl, st_of_bind hc⟩
  · rintro ⟨h, rfl, ha⟩
    refine ⟨rfl, ?_⟩
    simp [left.not_match, checkOK, ha, Entry.st?, Prem.fact]

theorem nm_checks_right {σ : right.not_match.Vars} {hs : List Nat} {es : List Ent} :
    right.not_match.checksAt σ hs es ↔ ∃ h, hs = [h] ∧ es[h]? = some (.st (.In σ.x)) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h], _ =>
      simp only [right.not_match, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h, rfl, st_of_bind hc⟩
  · rintro ⟨h, rfl, ha⟩
    refine ⟨rfl, ?_⟩
    simp [right.not_match, checkOK, ha, Entry.st?, Prem.fact]

/-- After the input `'B'`. -/
def es1 : List Ent := [] ++ [.ev (isendInst (pub "B")), .st (.In (pub "B"))]

theorem linear_es1 : LinearE es1 :=
  linearE_of_nolin fun j ri h => by
    match j, h with
    | 0, h => simp [es1] at h; subst h; rfl
    | 1, h => simp [es1] at h
    | n + 2, h => simp [es1] at h

/-- After `not_match` answers it, on the left. -/
def es2 : List Ent := es1 ++ left.not_match.okAt ⟨pub "B"⟩ [1] es1.length

theorem linear_es2 : LinearE es2 := by
  refine LinearE.event linear_es1 0 (left.not_match.instAt ⟨pub "B"⟩ [1] es1.length) ?_ ?_ ?_
  · intro j ri h
    obtain ⟨h1, h2⟩ := okAt_events' h
    exact ⟨h1, h2⟩
  · simp [Rule.instAt, mkInstance, left.not_match, Prem.isLinear]
  · intro hh hm ⟨i, ri, hi, hl⟩
    simp [Rule.instAt, mkInstance, left.not_match, Prem.isLinear] at hm
    subst hm
    match i, hi with
    | 0, hi => simp [es1] at hi; subst hi; simp [isendInst] at hl
    | 1, hi => simp [es1] at hi
    | n + 2, hi => simp [es1] at hi

theorem frame_es2 : frameE es2 = [pub "a"] := by
  unfold es2
  rw [frameE_append]
  erw [frameE_okAt]
  simp [es1, frameE, Entry.net?, left.not_match]

/-- The environment's view after receiving the answer. -/
theorem view_es2 : viewE es2 [.net 0] = [pub "a"] := by
  show viewOf (frameE es2) [.net 0] = _
  rw [frame_es2]; rfl

/-- The left side's run: the input `'B'`, `not_match` (silent), receiving its answer, and the
    test `out 0 = 'a'`. -/
theorem left_run : WTraceE sig left.rules left.Restrictions
    (([] ++ [.send (.lit litB)]) ++ [.recv] ++ [.test (.out 0) (.lit lita)]) es2 [.net 0] := by
  have h1 : StepE sig left.rules left.Restrictions [] [] (.send (.lit litB)) es1 [] :=
    .send [] [] (.lit litB) (pub "B") rfl linear_es1 trivial
  have h2 : StepE sig left.rules left.Restrictions es1 [] (.rule (⟨0, by decide⟩ : Fin left.rules.length) [1]) es2 [] :=
    StepE.rule (rules := left.rules) es1 [] ⟨0, by decide⟩ ⟨pub "B"⟩ [1] (IsNormal.pub _ (isPub_pub "B"))
      (nm_checks_left.2 ⟨1, rfl, rfl⟩) linear_es2 trivial
  have h3 : StepE sig left.rules left.Restrictions es2 [] .recv es2 [.net 0] :=
    .recv es2 [] 0 (by simp [frame_es2]) List.not_mem_nil
  have h4 : StepE sig left.rules left.Restrictions es2 [.net 0] (.test (.out 0) (.lit lita)) es2 [.net 0] := by
    refine .test es2 _ _ _ ?_ ?_ linear_es2 trivial
    · simp [Recipe.eval, view_es2]
    · simp [Recipe.eval, view_es2]; rfl
  exact .test (.recv (.rule (.send .nil h1) h2) h3) h4

/-- **Tamarin's attack, in Lean**: the two sides are not observationally equivalent. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := by
  refine not_obs_of_test trace_disjoint left_run
    (fun w (es : List Ent) _ => ((w = [] ∨ w = [] ++ [.send (.lit litB)]) →
      frameE es = [] ∧ ∀ (i : Nat) (m : Bytes), es[i]? = some (.st (.In m)) → m = pub "B") ∧
      (w = [] ++ [.send (.lit litB)] ++ [.recv] → False))
    ⟨fun _ => ⟨rfl, fun i m h => by simp at h⟩, fun h => by simp at h⟩ ?_ ?_ ?_
  · -- The right side takes no protocol step after these inputs: `RNeq('B', 'B')`.
    intro w es vs i hs es' hI hE
    refine ⟨fun hw => ?_, hI.2⟩
    obtain ⟨-, hin⟩ := hI.1 hw
    exfalso
    cases hE with
    | rule j σ hs hwf hc hl hres =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hc, hres with
      | 0, hj, σ, hc, hres =>
        change right.not_match.checksAt σ hs es at hc
        change right.BlockSometimes (build (es ++ right.not_match.okAt σ hs es.length)) ∧ True at hres
        obtain ⟨h, rfl, hh⟩ := nm_checks_right.1 hc
        have hx : σ.x = pub "B" := hin _ _ hh
        have ha := actionAt_okAt trace_disjoint es right.not_match σ [h]
          (a := .RNeq σ.x (pub "B")) (by simp [right.not_match])
        rw [hx] at ha
        exact hres.1 _ _ ha
      | n + 1, hj, _, _, _ => exact absurd hj (by simp [right.rules])
  · intro w es vs l o es' vs' hI hE hv
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · rcases hw with hw | hw
      · simp at hw
      · obtain ⟨rfl, rfl⟩ : w = [] ∧ o = .send (.lit litB) := by
          have := List.append_inj' hw rfl
          simpa using this
        obtain ⟨hf, hin⟩ := hI.1 (.inl rfl)
        have := visible_eq hv
        subst this
        cases hE with
        | send _ m hm _ _ =>
          have hm' : m = pub "B" := by simp only [Recipe.eval, Option.some.injEq] at hm; exact hm.symm
          subst hm'
          refine ⟨?_, ?_⟩
          · rw [frameE_append, hf]; rfl
          · intro i m hi
            rcases Nat.lt_or_ge i es.length with hlt | hge
            · rw [List.getElem?_append_left hlt] at hi; exact hin i m hi
            · rw [List.getElem?_append_right hge] at hi
              match h : i - es.length, hi with
              | 0, hi => simp at hi
              | 1, hi => simp at hi; exact hi.symm
              | n + 2, hi => simp at hi
    · -- Nothing has been output: the right cannot receive.
      obtain ⟨rfl, rfl⟩ : w = [] ++ [.send (.lit litB)] ∧ o = .recv := by
        have := List.append_inj' hw rfl
        simpa using this
      obtain ⟨hf, -⟩ := hI.1 (.inr rfl)
      have := visible_eq hv
      subst this
      cases hE with
      | recv i hi _ => rw [hf] at hi; simp at hi
  · intro es vs hI
    exact (hI.2 rfl).elim

end AxiomDiffTest4
