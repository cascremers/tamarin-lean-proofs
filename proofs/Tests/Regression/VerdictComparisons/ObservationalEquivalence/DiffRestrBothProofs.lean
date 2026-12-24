/-
  Scan 2, diff track: `Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffRestrBoth.spthy` (diff mode). Tamarin
  (`--diff --prove`, default options) reports `Observational_equivalence : verified (40 steps)`;
  Lean refutes the generated statement. The variant of `DiffRestrOnce` with a restriction for
  both sides (no side attribute).

  The rule `A` draws `~n`, outputs `'a'` and logs `Ev(diff('c', ~n))`; the restriction
  `onceEach` lets each value be logged at most once. On the left every `A` logs `Ev('c')`, so `A`
  runs at most once; on the right it logs a fresh value and runs any number of times. The right
  side runs `A` twice (silent), the environment receives both outputs (its first two visible
  steps) and tests `out 0 = out 1`; on the left, the network holds at most one message `'a'`,
  so the second `recv` is impossible.

  Cause (Tamarin): as for `DiffRestrOnce`, issue #324: the restriction relates two rule
  instances and is evaluated on the mirror of a dependency graph with one instance of `A`.
-/
import Regression.VerdictComparisons.ObservationalEquivalence.DiffRestrBoth
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace DiffRestrBoth

#tamarin_disjointness

abbrev Ent := Entry Fact Action

theorem loggedAt_build_inv {es : List Ent} {i : Nat} {ri : RuleInstance Action}
    (h : (build es).EventLoggedAt ri i) : es[i]? = some (.ev ri) := by
  simp only [Trace.EventLoggedAt] at h
  rw [at?_build_ev trace_disjoint] at h
  cases he : es[i]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    cases e <;> simp_all [Entry.ev?]

theorem get_prefix {es rest : List Ent} {i : Nat} {e : Ent} (h : es[i]? = some e) : (es ++ rest)[i]? = some e := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

/-! ## The right side's run -/

def es1 : List Ent := right.A.okAt ⟨⟩ [] 0
def es2 : List Ent := es1 ++ right.A.okAt ⟨⟩ [] 3

/-- The two fresh values logged on the right. -/
def n0 : Bytes := right.A.n (freshVec 0 1)
def n1 : Bytes := right.A.n (freshVec 3 1)

theorem n0_ne_n1 : (n0 == n1) = false := by native_decide

theorem lin_es1 : LinearE es1 := by
  have := linearE_okAt_nil (linearE_nil (F := Fact) (A := Action)) right.A ⟨⟩ 0
  rwa [List.nil_append] at this

theorem lin_es2 : LinearE es2 := linearE_okAt_nil lin_es1 _ _ _

/-- The events of the right's run and their actions. -/
theorem ev_es2 {i : Nat} {ri : RuleInstance Action} (h : es2[i]? = some (.ev ri)) {y : Bytes}
    (ha : LAction.user (Action.Ev y) ∈ ri.actions) : (i = 1 ∧ y = n0) ∨ (i = 4 ∧ y = n1) := by
  match i, h with
  | 0, h => simp [es2, es1, Rule.okAt, okEntries, right.A] at h
  | 1, h =>
    simp [es2, es1, Rule.okAt, okEntries, right.A] at h
    subst h
    simp [Rule.instAt, mkInstance, right.A] at ha
    exact .inl ⟨rfl, ha⟩
  | 2, h => simp [es2, es1, Rule.okAt, okEntries, right.A] at h
  | 3, h => simp [es2, es1, Rule.okAt, okEntries, right.A] at h
  | 4, h =>
    simp [es2, es1, Rule.okAt, okEntries, right.A] at h
    subst h
    simp [Rule.instAt, mkInstance, right.A] at ha
    exact .inr ⟨rfl, ha⟩
  | n + 5, h =>
    simp [es2, es1, Rule.okAt, okEntries, right.A] at h
    rcases n with _ | n <;> simp at h

theorem restr_of_prefix {es rest : List Ent} (he : es ++ rest = es2) : right.Restrictions (build es) := by
  refine ⟨?_, trivial⟩
  intro y i j ⟨h1, h2⟩
  have key : ∀ k, ActionAt (build es) k (LAction.user (Action.Ev y)) → (k = 1 ∧ y = n0) ∨ (k = 4 ∧ y = n1) := by
    intro k hk
    obtain ⟨ri, hl, ha⟩ := hk
    have := get_prefix (rest := rest) (loggedAt_build_inv hl)
    rw [he] at this
    exact ev_es2 this ha
  have hne : n0 ≠ n1 := fun e => by have := n0_ne_n1; rw [e] at this; simp at this
  rcases key _ h1 with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;> rcases key _ h2 with ⟨rfl, e2⟩ | ⟨rfl, e2⟩
  · rfl
  · exact absurd (e1.symm.trans e2) hne
  · exact absurd (e2.symm.trans e1) hne
  · rfl

theorem frame_es2 : frameE es2 = [pub "a", pub "a"] := by
  unfold es2 es1
  rw [frameE_append]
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

/-- The right side's run: `A` twice (silent), it receives both outputs, then the test
    `out 0 = out 1`. -/
theorem right_run : WTraceE sig right.rules right.Restrictions
    ([] ++ [.recv] ++ [.recv] ++ [.test (.out 0) (.out 1)]) es2 [.net 0, .net 1] := by
  have h1 : StepE sig right.rules right.Restrictions [] [] (.rule (⟨0, by decide⟩ : Fin right.rules.length) []) es1 [] :=
    StepE.rule (rules := right.rules) [] [] ⟨0, by decide⟩ (⟨⟩ : right.A.Vars) [] trivial
      (by simp [Rule.checksAt, right.A, checkOK]) lin_es1
      (restr_of_prefix (rest := right.A.okAt ⟨⟩ [] 3) rfl)
  have h2 : StepE sig right.rules right.Restrictions es1 [] (.rule (⟨0, by decide⟩ : Fin right.rules.length) []) es2 [] :=
    StepE.rule (rules := right.rules) es1 [] ⟨0, by decide⟩ (⟨⟩ : right.A.Vars) [] trivial
      (by simp [Rule.checksAt, right.A, checkOK]) lin_es2 (restr_of_prefix (rest := []) (List.append_nil _))
  have hl : (frameE es2).length = 2 := by rw [frame_es2]; rfl
  have r1 : StepE sig right.rules right.Restrictions es2 [] .recv es2 [.net 0] :=
    .recv es2 [] 0 (by omega) List.not_mem_nil
  have r2 : StepE sig right.rules right.Restrictions es2 [.net 0] .recv es2 [.net 0, .net 1] :=
    .recv es2 [.net 0] 1 (by omega) (by simp)
  have h3 : StepE sig right.rules right.Restrictions es2 [.net 0, .net 1] (.test (.out 0) (.out 1)) es2
      [.net 0, .net 1] := by
    refine .test es2 _ _ _ ?_ ?_ lin_es2 (restr_of_prefix (rest := []) (List.append_nil _))
    · simp [viewE, viewOf, Seen.value, Recipe.eval, frame_es2]
    · simp [viewE, viewOf, Seen.value, Recipe.eval, frame_es2]
  exact .test (.recv (.recv (.rule (.rule .nil h1) h2) r1) r2) h3

/-- A rule step of the left side has no premise handles. -/
theorem left_hs {σ : left.A.Vars} {hs : List Nat} {es : List Ent}
    (h : left.A.checksAt σ hs es) : hs = [] := by
  unfold Rule.checksAt at h
  match hs, h.1 with
  | [], _ => rfl

/-- The left side's entries after one `A`. -/
abbrev A0 : List Ent := left.A.okAt ⟨⟩ [] 0

theorem frame_A0 : frameE A0 = [pub "a"] := by
  unfold A0
  erw [frameE_okAt]; rfl

/-- The left side's first `A`. -/
theorem left_first {vs : List Seen} {i : Nat} {hs : List Nat} {es' : List Ent}
    (hE : StepE sig left.rules left.Restrictions [] vs (.rule i hs) es' vs) : es' = A0 := by
  cases hE with
  | rule j σ hs hwf hc hl hres =>
    obtain ⟨jv, hj⟩ := j
    match jv, hj, σ, hc with
    | 0, hj, σ, hc =>
      change left.A.checksAt σ hs [] at hc
      have hs0 := left_hs hc
      subst hs0
      rfl
    | n + 1, hj, _, _ => exact absurd hj (by simp [left.rules])

/-- The left side cannot run `A` a second time (`onceEach`: both log `Ev('c')`). -/
theorem left_second {vs : List Seen} {i : Nat} {hs : List Nat} {es' : List Ent}
    (hE : StepE sig left.rules left.Restrictions A0 vs (.rule i hs) es' vs) : False := by
  cases hE with
  | rule j σ hs hwf hc hl hres =>
    obtain ⟨jv, hj⟩ := j
    match jv, hj, σ, hc, hres with
    | 0, hj, σ, hc, hres =>
      change left.A.checksAt σ hs A0 at hc
      change left.Restrictions (build (A0 ++ left.A.okAt σ hs A0.length)) at hres
      have hs0 := left_hs hc
      subst hs0
      have h2 := actionAt_okAt trace_disjoint (left.A.okAt ⟨⟩ [] 0) left.A σ []
        (a := Action.Ev (pub "c")) (by simp [left.A])
      have h1 : ActionAt (build (left.A.okAt ⟨⟩ [] 0 ++ left.A.okAt σ [] (left.A.okAt ⟨⟩ [] 0).length)) 1
          (LAction.user (Action.Ev (pub "c"))) := by
        refine actionAt_build trace_disjoint (ri := left.A.instAt ⟨⟩ [] 0) ?_ ?_
        · exact get_prefix (okAt_event left.A ⟨⟩ [] 0)
        · simp [Rule.instAt, mkInstance, left.A]
      have := hres.1 _ _ _ ⟨h1, h2⟩
      simp [Rule.okAt, okEntries, left.A] at this
    | n + 1, hj, _, _, _ => exact absurd hj (by simp [left.rules])

/-- **Tamarin's verdict refuted**: the two sides are not observationally equivalent. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := fun hobs => by
  refine not_obs_of_test trace_disjoint right_run
    (fun w (es : List Ent) vs => (w = [] → (es = [] ∨ es = A0) ∧ vs = []) ∧
      (w = [.recv] → es = A0 ∧ vs = [.net 0]) ∧ (w = [.recv, .recv] → False))
    ⟨fun _ => ⟨.inl rfl, rfl⟩, fun h => by simp at h, fun h => by simp at h⟩ ?_ ?_ ?_
    (ObservationalEquivalence.symm hobs)
  · -- Before the second `recv`, the left side runs `A` at most once.
    intro w es vs i hs es' ⟨h1, h2, h3⟩ hE
    refine ⟨fun hw => ?_, fun hw => ?_, h3⟩
    · obtain ⟨hes, hvs⟩ := h1 hw
      rcases hes with rfl | rfl
      · exact ⟨.inr (left_first hE), hvs⟩
      · exact (left_second hE).elim
    · obtain ⟨rfl, -⟩ := h2 hw
      exact (left_second hE).elim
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

end DiffRestrBoth
