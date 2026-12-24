/-
  Scan 2, diff track: `Tests/Regression/VerdictComparisons/ObservationalEquivalence/DiffPrivDec.spthy` (diff mode; the theory of Tamarin
  issue #337, "Private functions in equivalence mode", open since 2019, unchanged but for its
  name). Tamarin (`--diff --prove`, default options) reports
  `Observational_equivalence : verified (103 steps)`; Lean refutes the generated statement.

  `Init` (at most once, restriction `once`) outputs `diff(~n, mysenc(~n))`; `Sdec` (at most once,
  `oncebis`) is a decryption oracle for the private `mysdec`, with `mysdec(mysenc(x)) = x`. On
  the right, the environment receives `Init`'s output `mysenc(~n)` as `out 0`, sends it to
  `Sdec`, receives `~n` as `out 1`, and tests `mysenc(out 1) = out 0`, which holds. On the left,
  `out 0` is `~n`, `Sdec` answers `mysdec(~n)`, a normal form, and `mysenc(mysdec(~n))` is not
  `~n`. The left invariant follows the left side through these visible steps: before the first
  `recv`, `Init` has run at most once and `Sdec` has nothing to decrypt; after it, the network
  holds only `~n` until the send; after the send, `Sdec` can only answer the value sent, and
  the second `recv` needs that answer.

  Cause (Tamarin): the issue's diagnosis is the handling of private function symbols in
  equivalence mode (the attack is found when a public encryption oracle is added). The theory
  also has two restrictions over two rule instances (`once`, `oncebis`), which Tamarin
  evaluates on single dependency graphs (issue #324, see `DiffRestrOnceProofs.lean`); with
  `oncebis` alone Tamarin still verifies (104 steps), without restrictions it exceeds 4 GB.
  The concrete values are compared with `native_decide`, as the replay evaluates traces.
-/
import Regression.VerdictComparisons.ObservationalEquivalence.DiffPrivDec
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace DiffPrivDec

#tamarin_disjointness

abbrev Ent := Entry Fact Action

/-! ## Reading events and actions -/

theorem loggedAt_build_inv {es : List Ent} {i : Nat} {ri : RuleInstance Action}
    (h : (build es).EventLoggedAt ri i) : es[i]? = some (.ev ri) := by
  simp only [Trace.EventLoggedAt] at h
  rw [at?_build_ev trace_disjoint] at h
  cases he : es[i]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    cases e <;> simp_all [Entry.ev?]

theorem actionAt_inv {es : List Ent} {i : Nat} {a : Action} (h : ActionAt (build es) i (LAction.user a)) :
    ∃ ri, es[i]? = some (.ev ri) ∧ LAction.user a ∈ ri.actions := by
  obtain ⟨ri, hl, ha⟩ := h
  exact ⟨ri, loggedAt_build_inv hl, ha⟩

theorem get_prefix {es rest : List Ent} {i : Nat} {e : Ent} (h : es[i]? = some e) : (es ++ rest)[i]? = some e := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

/-! ## Values -/

/-- The right's `out 0`, `mysenc(~n)`. -/
def m0 : Bytes := (right.Init.outs ⟨⟩ (freshVec 0 1)).getD 0 (pub "")
theorem outsR : right.Init.outs ⟨⟩ (freshVec 0 1) = [m0] := rfl

/-- The left's `out 0`, `~n`. -/
def n0 : Bytes := (left.Init.outs ⟨⟩ (freshVec 0 1)).getD 0 (pub "")
theorem outsL : left.Init.outs ⟨⟩ (freshVec 0 1) = [n0] := rfl

/-- The test: `mysenc(out 1) = out 0`. -/
def ρ₁ : Recipe := .app "mysenc" [.out 1]
def ρ₂ : Recipe := .out 0

theorem right_eq : (Recipe.eval sig ([m0] ++ right.Sdec.outs ⟨m0⟩ (freshVec 5 0)) ρ₁ ==
    Recipe.eval sig ([m0] ++ right.Sdec.outs ⟨m0⟩ (freshVec 5 0)) ρ₂) = true := by
  native_decide

theorem right_isSome : (Recipe.eval sig ([m0] ++ right.Sdec.outs ⟨m0⟩ (freshVec 5 0)) ρ₁).isSome = true := by
  native_decide

theorem left_ne : (Recipe.eval sig ([n0] ++ left.Sdec.outs ⟨n0⟩ (freshVec 5 0)) ρ₁ ==
    Recipe.eval sig ([n0] ++ left.Sdec.outs ⟨n0⟩ (freshVec 5 0)) ρ₂) = false := by
  native_decide

theorem m0_normal : IsNormal sig m0 := by
  refine IsNormal.app "mysenc" _ (by native_decide) ?_
  intro x hx
  simp at hx
  subst hx
  exact IsNormal.fresh _ (by native_decide)

/-! ## The right side's run -/

def es1R : List Ent := right.Init.okAt ⟨⟩ [] 0
def es2R : List Ent := es1R ++ [.ev (isendInst m0), .st (.In m0)]
def es3R : List Ent := es2R ++ right.Sdec.okAt ⟨m0⟩ [4] 5

theorem frame_es1R : frameE es1R = [m0] := by
  unfold es1R; erw [frameE_okAt]; rfl

theorem frame_es3R : frameE es3R = [m0] ++ right.Sdec.outs ⟨m0⟩ (freshVec 5 0) := by
  unfold es3R es2R
  rw [frameE_append, frameE_append, frame_es1R]
  erw [frameE_okAt]
  rfl

theorem lin_es1R : LinearE es1R := by
  have := linearE_okAt_nil (linearE_nil (F := Fact) (A := Action)) right.Init ⟨⟩ 0
  rwa [List.nil_append] at this

theorem lin_es2R : LinearE es2R :=
  LinearE.nolin lin_es1R fun j ri hj => by
    match j, hj with
    | 0, hj => simp at hj; subst hj; rfl
    | 1, hj => simp at hj
    | n + 2, hj => simp at hj

theorem lin_es3R : LinearE es3R := by
  refine LinearE.event lin_es2R 0 (right.Sdec.instAt ⟨m0⟩ [4] 5) ?_ ?_ ?_
  · intro j ri h
    exact okAt_events' h
  · simp [Rule.instAt, mkInstance, right.Sdec, Prem.isLinear]
  · intro hh hm ⟨i, ri, hi, hl⟩
    simp [Rule.instAt, mkInstance, right.Sdec, Prem.isLinear] at hm
    subst hm
    match i, hi with
    | 0, hi => simp [es2R, es1R, Rule.okAt, okEntries, right.Init] at hi
    | 1, hi =>
      simp [es2R, es1R, Rule.okAt, okEntries, right.Init] at hi
      subst hi
      simp [Rule.instAt, mkInstance, right.Init] at hl
    | 2, hi => simp [es2R, es1R, Rule.okAt, okEntries, right.Init] at hi
    | 3, hi =>
      simp [es2R, es1R, Rule.okAt, okEntries, right.Init] at hi
      subst hi
      simp [isendInst] at hl
    | 4, hi => simp [es2R, es1R, Rule.okAt, okEntries, right.Init] at hi
    | n + 5, hi => simp [es2R, es1R, Rule.okAt, okEntries, right.Init] at hi

/-- The events of the right's run and their actions. -/
theorem ev_es3R {i : Nat} {ri : RuleInstance Action} (h : es3R[i]? = some (.ev ri)) {a : Action}
    (ha : LAction.user a ∈ ri.actions) : (i = 1 ∧ a = Action.Once) ∨ (i = 5 ∧ a = Action.Oncebis) := by
  match i, h with
  | 0, h => simp [es3R, es2R, es1R, Rule.okAt, okEntries, right.Init] at h
  | 1, h =>
    simp [es3R, es2R, es1R, Rule.okAt, okEntries, right.Init] at h
    subst h
    simp [Rule.instAt, mkInstance, right.Init] at ha
    exact .inl ⟨rfl, ha⟩
  | 2, h => simp [es3R, es2R, es1R, Rule.okAt, okEntries, right.Init] at h
  | 3, h =>
    simp [es3R, es2R, es1R, Rule.okAt, okEntries, right.Init] at h
    subst h
    simp [isendInst] at ha
  | 4, h => simp [es3R, es2R, es1R, Rule.okAt, okEntries, right.Init] at h
  | 5, h =>
    simp [es3R, es2R, es1R, Rule.okAt, okEntries, right.Init, right.Sdec] at h
    subst h
    simp [Rule.instAt, mkInstance, right.Sdec] at ha
    exact .inr ⟨rfl, ha⟩
  | n + 6, h =>
    simp [es3R, es2R, es1R, Rule.okAt, okEntries, right.Init, right.Sdec] at h
    rcases n with _ | n <;> simp at h

/-- The right's restrictions hold on every prefix of its run. -/
theorem restr_of_prefix {es rest : List Ent} (he : es ++ rest = es3R) : right.Restrictions (build es) := by
  have key : ∀ i a, ActionAt (build es) i (LAction.user a) → (i = 1 ∧ a = Action.Once) ∨ (i = 5 ∧ a = Action.Oncebis) := by
    intro i a h
    obtain ⟨ri, hi, ha⟩ := actionAt_inv h
    have := get_prefix (rest := rest) hi
    rw [he] at this
    exact ev_es3R this ha
  refine ⟨?_, ?_, trivial⟩
  · intro i j ⟨h1, h2⟩
    rcases key _ _ h1 with ⟨rfl, -⟩ | ⟨-, h⟩ <;> rcases key _ _ h2 with ⟨rfl, -⟩ | ⟨-, h'⟩ <;> first | rfl | cases h | cases h'
  · intro i j ⟨h1, h2⟩
    rcases key _ _ h1 with ⟨-, h⟩ | ⟨rfl, -⟩ <;> rcases key _ _ h2 with ⟨-, h'⟩ | ⟨rfl, -⟩ <;> first | rfl | cases h | cases h'

theorem sdec_checks_right {σ : right.Sdec.Vars} {hs : List Nat} {es : List Ent} :
    right.Sdec.checksAt σ hs es ↔ ∃ h, hs = [h] ∧ es[h]? = some (.st (.In σ.x)) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h], _ =>
      simp only [right.Sdec, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h, rfl, st_of_bind hc⟩
  · rintro ⟨h, rfl, ha⟩
    refine ⟨rfl, ?_⟩
    simp [right.Sdec, checkOK, ha, Entry.st?, Prem.fact]

theorem sdec_checks_left {σ : left.Sdec.Vars} {hs : List Nat} {es : List Ent} :
    left.Sdec.checksAt σ hs es ↔ ∃ h, hs = [h] ∧ es[h]? = some (.st (.In σ.x)) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h], _ =>
      simp only [left.Sdec, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h, rfl, st_of_bind hc⟩
  · rintro ⟨h, rfl, ha⟩
    refine ⟨rfl, ?_⟩
    simp [left.Sdec, checkOK, ha, Entry.st?, Prem.fact]

/-- The right side's run: `Init` (silent), the environment receives its output, the input
    `out 0`, `Sdec` (silent), the environment receives its answer, and the test
    `mysenc(out 1) = out 0`. -/
theorem right_run : WTraceE sig right.rules right.Restrictions
    ([] ++ [.recv] ++ [.send (.out 0)] ++ [.recv] ++ [.test ρ₁ ρ₂]) es3R [.net 0, .net 1] := by
  have h1 : StepE sig right.rules right.Restrictions [] [] (.rule (⟨0, by decide⟩ : Fin right.rules.length) []) es1R [] :=
    StepE.rule (rules := right.rules) [] [] ⟨0, by decide⟩ (⟨⟩ : right.Init.Vars) [] trivial
      (by simp [Rule.checksAt, right.Init, checkOK]) lin_es1R
      (restr_of_prefix (rest := [.ev (isendInst m0), .st (.In m0)] ++ right.Sdec.okAt ⟨m0⟩ [4] 5) (by simp [es3R, es2R, es1R]))
  have r1 : StepE sig right.rules right.Restrictions es1R [] .recv es1R [.net 0] :=
    .recv es1R [] 0 (by rw [frame_es1R]; simp) List.not_mem_nil
  have h2 : StepE sig right.rules right.Restrictions es1R [.net 0] (.send (.out 0)) es2R [.net 0] :=
    .send es1R [.net 0] (.out 0) m0 (by simp [viewE, viewOf, Seen.value, Recipe.eval, frame_es1R]) lin_es2R
      (restr_of_prefix (rest := right.Sdec.okAt ⟨m0⟩ [4] 5) rfl)
  have h3 : StepE sig right.rules right.Restrictions es2R [.net 0] (.rule (⟨1, by decide⟩ : Fin right.rules.length) [4])
      es3R [.net 0] :=
    StepE.rule (rules := right.rules) es2R [.net 0] ⟨1, by decide⟩ (⟨m0⟩ : right.Sdec.Vars) [4] m0_normal
      (sdec_checks_right.2 ⟨4, rfl, rfl⟩) lin_es3R (restr_of_prefix (rest := []) (List.append_nil _))
  have hl : (frameE es3R).length = 2 := by rw [frame_es3R]; rfl
  have r2 : StepE sig right.rules right.Restrictions es3R [.net 0] .recv es3R [.net 0, .net 1] :=
    .recv es3R [.net 0] 1 (by omega) (by simp)
  have hv : viewE es3R [.net 0, .net 1] = frameE es3R := by
    rw [frame_es3R]; simp [viewE, viewOf, Seen.value, frame_es3R, right.Sdec, freshVec]
  have h4 : StepE sig right.rules right.Restrictions es3R [.net 0, .net 1] (.test ρ₁ ρ₂) es3R [.net 0, .net 1] := by
    refine .test es3R _ _ _ ?_ ?_ lin_es3R (restr_of_prefix (rest := []) (List.append_nil _))
    · rw [hv, frame_es3R]; exact right_isSome
    · rw [hv, frame_es3R]; exact beq_iff_eq.1 right_eq
  exact .test (.recv (.rule (.send (.recv (.rule .nil h1) r1) h2) h3) r2) h4

/-! ## The left side cannot pass the test -/

/-- The left after `Init` and the input of `out 0`. -/
def E1 : List Ent := left.Init.okAt ⟨⟩ [] 0 ++ [.ev (isendInst n0), .st (.In n0)]

theorem E1_len : E1.length = 5 := by simp [E1, Rule.okAt, okEntries, left.Init]

/-- `Init` runs at most once on the left: its event in `es`, a second one violates `once`. -/
theorem init_twice {es : List Ent} {σ : left.Init.Vars} {hs : List Nat}
    (hev : es[1]? = some (.ev (left.Init.instAt ⟨⟩ [] 0)))
    (hres : left.Restrictions (build (es ++ left.Init.okAt σ hs es.length))) : False := by
  have hlen : 1 < es.length := (List.getElem?_eq_some_iff.1 hev).1
  have a1 : ActionAt (build (es ++ left.Init.okAt σ hs es.length)) 1 (LAction.user Action.Once) :=
    actionAt_build trace_disjoint (get_prefix hev) (by simp [Rule.instAt, mkInstance, left.Init])
  have a2 := actionAt_okAt trace_disjoint es left.Init σ hs (a := Action.Once) (by simp [left.Init])
  have := hres.1 _ _ ⟨a1, a2⟩
  have h2 : left.Init.nFresh = 1 := rfl
  rw [h2] at this
  omega

theorem init_ev0 : (left.Init.okAt ⟨⟩ [] 0 : List Ent)[1]? = some (.ev (left.Init.instAt ⟨⟩ [] 0)) :=
  okAt_event left.Init ⟨⟩ [] 0

theorem init_noSt {h : Nat} {f : LFact Fact} (hh : (left.Init.okAt ⟨⟩ [] 0 : List Ent)[h]? = some (.st f)) : False := by
  match h, hh with
  | 0, hh => simp [Rule.okAt, okEntries, left.Init] at hh
  | 1, hh => simp [Rule.okAt, okEntries, left.Init] at hh
  | 2, hh => simp [Rule.okAt, okEntries, left.Init] at hh
  | n + 3, hh => simp [Rule.okAt, okEntries, left.Init] at hh

/-- The left's states after `Init` and the input of `n0`: `E1`, then at most one answer of
    `Sdec`, to `n0`. -/
def Answered (es : List Ent) : Prop :=
  ∃ (σ : left.Sdec.Vars) (h : Nat), es = E1 ++ left.Sdec.okAt σ [h] 5 ∧ σ.x = n0

/-- **The left's protocol steps** from the states of its invariant. -/
theorem left_rule {es es' : List Ent} {vs : List Seen} {i : Nat} {hs : List Nat}
    (hE : StepE sig left.rules left.Restrictions es vs (.rule i hs) es' vs) :
    (es = [] → es' = left.Init.okAt ⟨⟩ [] 0) ∧ (es = left.Init.okAt ⟨⟩ [] 0 → False) ∧
    (es = E1 → Answered es') ∧ (Answered es → False) := by
  cases hE with
  | rule j σ hs hwf hc hl hres =>
    obtain ⟨jv, hj⟩ := j
    match jv, hj, σ, hc, hres with
    | 0, hj, σ, hc, hres =>
      -- `Init`
      change left.Init.checksAt σ hs es at hc
      change left.Restrictions (build (es ++ left.Init.okAt σ hs es.length)) at hres
      have hs0 : hs = [] := by
        unfold Rule.checksAt at hc
        match hs, hc.1 with
        | [], _ => rfl
      subst hs0
      refine ⟨fun he => by subst he; rfl, fun he => ?_, fun he => ?_, fun ⟨σ', h', he, _⟩ => ?_⟩
      · subst he; exact init_twice init_ev0 hres
      · subst he; exact (init_twice (get_prefix init_ev0) hres).elim
      · subst he; exact init_twice (get_prefix (get_prefix init_ev0)) hres
    | 1, hj, σ, hc, hres =>
      -- `Sdec`
      change left.Sdec.checksAt σ hs es at hc
      change left.Restrictions (build (es ++ left.Sdec.okAt σ hs es.length)) at hres
      obtain ⟨h, rfl, hh⟩ := sdec_checks_left.1 hc
      refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun ⟨σ', h', he, _⟩ => ?_⟩
      · subst he; simp at hh
      · subst he; exact init_noSt hh
      · -- The only stored fact of `E1` is the input `n0`, at handle 4.
        subst he
        match h, hh with
        | 0, hh => simp [E1, Rule.okAt, okEntries, left.Init] at hh
        | 1, hh => simp [E1, Rule.okAt, okEntries, left.Init] at hh
        | 2, hh => simp [E1, Rule.okAt, okEntries, left.Init] at hh
        | 3, hh => simp [E1, Rule.okAt, okEntries, left.Init] at hh
        | 4, hh =>
          simp [E1, Rule.okAt, okEntries, left.Init] at hh
          refine ⟨σ, 4, by rw [E1_len]; rfl, ?_⟩
          exact hh.symm
        | n + 5, hh => simp [E1, Rule.okAt, okEntries, left.Init] at hh
      · -- A second `Sdec` violates `oncebis`.
        subst he
        have hlen : (E1 ++ left.Sdec.okAt σ' [h'] 5).length = 7 := by
          simp [E1, Rule.okAt, okEntries, left.Init, left.Sdec]
        have e1 : (E1 ++ left.Sdec.okAt σ' [h'] 5 : List Ent)[5]? = some (.ev (left.Sdec.instAt σ' [h'] 5)) := by
          rw [List.getElem?_append_right (by simp [E1_len]), E1_len]
          exact okAt_event left.Sdec σ' [h'] 5
        have a1 := actionAt_build trace_disjoint (get_prefix (rest := left.Sdec.okAt σ [h] (E1 ++ left.Sdec.okAt σ' [h'] 5).length) e1)
          (a := LAction.user Action.Oncebis) (by simp [Rule.instAt, mkInstance, left.Sdec])
        have a2 := actionAt_okAt trace_disjoint (E1 ++ left.Sdec.okAt σ' [h'] 5) left.Sdec σ [h]
          (a := Action.Oncebis) (by simp [left.Sdec])
        have := hres.2.1 _ _ ⟨a1, a2⟩
        rw [hlen] at this
        simp [left.Sdec] at this
    | n + 2, hj, _, _, _ => exact absurd hj (by simp [left.rules])

theorem frame_init : frameE (left.Init.okAt ⟨⟩ [] 0 : List Ent) = [n0] := by
  erw [frameE_okAt]; rfl

theorem frame_E1 : frameE E1 = [n0] := by
  unfold E1; rw [frameE_append]; erw [frameE_okAt]; rfl

theorem frame_answered {σ : left.Sdec.Vars} {h : Nat} (hx : σ.x = n0) :
    frameE (E1 ++ left.Sdec.okAt σ [h] 5) = [n0] ++ left.Sdec.outs ⟨n0⟩ (freshVec 5 0) := by
  obtain ⟨x⟩ := σ
  simp only at hx
  subst hx
  unfold E1; rw [frameE_append, frameE_append]; erw [frameE_okAt, frameE_okAt]; rfl

theorem sdec_outs_length : (left.Sdec.outs ⟨n0⟩ (freshVec 5 0)).length = 1 := rfl

theorem snoc_inj {α : Type} {w w0 : List α} {o o0 : α} (h : w ++ [o] = w0 ++ [o0]) : w = w0 ∧ o = o0 := by
  have := List.append_inj' h rfl
  exact ⟨this.1, by simpa using this.2⟩

/-- The left's invariant along the right's visible labels: before the first `recv`, at most
    `Init`; then `Init` only, with its output received; after the input, `E1` and at most one
    answer of `Sdec`; after the second `recv`, the answer, received. -/
def Inv (w : List Tamarin.Diff.Label) (es : List Ent) (vs : List Seen) : Prop :=
  (w = [] → (es = [] ∨ es = left.Init.okAt ⟨⟩ [] 0) ∧ vs = []) ∧
  (w = [.recv] → es = left.Init.okAt ⟨⟩ [] 0 ∧ vs = [.net 0]) ∧
  (w = [.recv, .send (.out 0)] → (es = E1 ∨ Answered es) ∧ vs = [.net 0]) ∧
  (w = [.recv, .send (.out 0), .recv] → Answered es ∧ vs = [.net 0, .net 1])

/-- **Tamarin's verdict refuted**: the two sides are not observationally equivalent. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := fun hobs => by
  refine not_obs_of_test trace_disjoint right_run Inv
    ⟨fun _ => ⟨.inl rfl, rfl⟩, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
    ?_ ?_ ?_ (ObservationalEquivalence.symm hobs)
  · -- Rule steps of the left.
    intro w es vs i hs es' ⟨h0, h1, h2, h3⟩ hE
    obtain ⟨r0, r1, r2, r3⟩ := left_rule hE
    refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨hes, hvs⟩ := h0 hw
      rcases hes with he | he
      · exact ⟨.inr (r0 he), hvs⟩
      · exact (r1 he).elim
    · exact (r1 (h1 hw).1).elim
    · obtain ⟨hes, hvs⟩ := h2 hw
      rcases hes with he | he
      · exact ⟨.inr (r2 he), hvs⟩
      · exact (r3 he).elim
    · exact (r3 (h3 hw).1).elim
  · -- Visible steps of the left.
    intro w es vs l o es' vs' ⟨h0, h1, h2, h3⟩ hE hv
    have := visible_eq hv
    subst this
    refine ⟨fun hw => by simp at hw, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨rfl, rfl⟩ := snoc_inj (w0 := []) hw
      obtain ⟨hes, rfl⟩ := h0 rfl
      cases hE with
      | recv i hi hn =>
        rcases hes with rfl | rfl
        · simp [frameE] at hi
        · rw [frame_init] at hi
          have : i = 0 := by simp at hi; omega
          subst this
          exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := snoc_inj (w0 := [Label.recv]) hw
      obtain ⟨rfl, rfl⟩ := h1 rfl
      cases hE with
      | send _ m hm _ _ =>
        simp [viewE, viewOf, Seen.value, frame_init, Recipe.eval] at hm
        subst hm
        exact ⟨.inl rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := snoc_inj (w0 := [Label.recv, Label.send (.out 0)]) hw
      obtain ⟨hes, rfl⟩ := h2 rfl
      cases hE with
      | recv i hi hn =>
        rcases hes with rfl | ⟨σ, h, rfl, hx⟩
        · rw [frame_E1] at hi
          have : i = 0 := by simp at hi; omega
          subst this
          simp at hn
        · rw [frame_answered hx, List.length_append, sdec_outs_length] at hi
          have : i = 1 := by simp at hn; simp at hi; omega
          subst this
          exact ⟨⟨σ, h, rfl, hx⟩, rfl⟩
  · -- The test fails on the left.
    intro es vs ⟨_, _, _, h3⟩ h1
    obtain ⟨⟨σ, h, rfl, hx⟩, rfl⟩ := h3 rfl
    have hv : viewE (E1 ++ left.Sdec.okAt σ [h] 5) [.net 0, .net 1] = [n0] ++ left.Sdec.outs ⟨n0⟩ (freshVec 5 0) := by
      rw [viewE, frame_answered hx]; simp [viewOf, Seen.value, left.Sdec, freshVec]
    rw [hv] at h1 ⊢
    intro heq
    have := left_ne
    rw [heq] at this
    simp at this

end DiffPrivDec
