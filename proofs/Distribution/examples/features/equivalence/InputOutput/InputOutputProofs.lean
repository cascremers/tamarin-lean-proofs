/-
  `features/equivalence/InputOutput` (diff mode): Tamarin reports an attack on observational
  equivalence (found trace, 8 steps), but the two sides are observationally equivalent; Lean
  proves it (decision D103).

  `Register_pk` consumes an input `x` and a stored `Test(diff(x, y))` and outputs a fresh
  `~ltk`. On the left the input must be a stored value; on the right any input will do. The
  theory's comment expects the environment to tell this apart. But every message either side
  outputs is a fresh value of its rule, and `Initialize`, which needs no premise, outputs one
  too: whatever protocol step one side takes, the other side matches it by `Initialize`, and
  the environment, which sees only messages, sees a new fresh value on both sides. Tamarin's
  attack is on diff-equivalence (the right's `Register_pk` instance has no mirror on the left).

  The proof is a weak bisimulation (`obs_of_entries`) in which each protocol step is matched by
  `Initialize` on the other side, and a visible step by the same step with the same view
  entries (`recv` takes the output at the same network position on both sides); the networks,
  lists of distinct fresh values, correspond by position (a one-to-one renaming,
  `TamarinDyLean/Diff/Rename.lean`), and so do the views.
-/
import Distribution.examples.features.equivalence.InputOutput.Theory
import TamarinDyLean.Diff.Rename

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace InputOutputTest

#tamarin_disjointness

abbrev Ent := Entry Fact Action

theorem noAC : NoAC sig := ⟨rfl, rfl, rfl, rfl⟩

theorem nodup_idx {α : Type} : ∀ {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length),
    l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: l, h, i, j, hi, hj, e => by
    rw [List.nodup_cons] at h
    match i, j, hi, hj, e with
    | 0, 0, _, _, _ => rfl
    | 0, j + 1, _, hj, e => simp at e; exact absurd (e ▸ List.getElem_mem (by simpa using hj)) h.1
    | i + 1, 0, hi, _, e => simp at e; exact absurd (e.symm ▸ List.getElem_mem (by simpa using hi)) h.1
    | i + 1, j + 1, hi, hj, e =>
      exact congrArg (· + 1) (nodup_idx h.2 (by simpa using hi) (by simpa using hj) (by simpa using e))

/-! ## Views of fresh values, related by position -/

/-- The view consists of distinct fresh values from before `es.length`. -/
def FrameOK (es : List Ent) : Prop :=
  (frameE es).Nodup ∧ ∀ m ∈ frameE es, ∃ t s, t < es.length ∧ m = freshValue t s

/-- Corresponding positions of the two views. -/
def πF (frL frR : List Bytes) (a b : Bytes) : Prop :=
  ∃ i, ∃ (h : i < frL.length) (h' : i < frR.length), frL[i] = a ∧ frR[i] = b

theorem πF_renaming {esL esR : List Ent} (hL : FrameOK esL) (hR : FrameOK esR) :
    Renaming (πF (frameE esL) (frameE esR)) where
  fresh := by
    rintro a b ⟨i, h, h', rfl, -⟩
    obtain ⟨t, s, -, e⟩ := hL.2 _ (List.getElem_mem h); exact ⟨t, s, e⟩
  fresh' := by
    rintro a b ⟨i, h, h', -, rfl⟩
    obtain ⟨t, s, -, e⟩ := hR.2 _ (List.getElem_mem h'); exact ⟨t, s, e⟩
  func := by
    rintro a b b' ⟨i, h1, h1', rfl, rfl⟩ ⟨j, h2, h2', e, rfl⟩
    obtain rfl := nodup_idx hL.1 h2 h1 e
    rfl
  inj := by
    rintro a a' b ⟨i, h1, h1', rfl, rfl⟩ ⟨j, h2, h2', rfl, e⟩
    obtain rfl := nodup_idx hR.1 h2' h1' e
    rfl

theorem πF_ren {frL frR : List Bytes} (hl : frL.length = frR.length) : RenL (πF frL frR) frL frR :=
  ⟨hl, fun i h h' => .ren ⟨i, h, h', rfl, rfl⟩⟩

/-! ## Steps that do not change the view -/

theorem frameE_rnd (es : List Ent) (s : Nat) (v : Bytes) : frameE (es ++ [.rnd s, .net v]) = frameE es ++ [v] := by
  rw [frameE_append]; rfl

theorem frameE_isend (es : List Ent) (m : Bytes) :
    frameE (es ++ [.ev (isendInst (A := Action) m), .st (.In m)]) = frameE es := by
  rw [frameE_append]; simp [frameE, Entry.net?]

/-- Every protocol step outputs its one fresh value. -/
theorem frame_rule {rules : List (Rule Fact Action)} {restr : ExecTrace → Prop}
    (hout : ∀ (j : Fin rules.length) σ (L : Nat), (rules.get j).outs σ (freshVec L (rules.get j).nFresh) = [freshValue L 32])
    {es es' : List Ent} {vs vs' : List Seen} {i : Nat} {hs : List Nat}
    (h : StepE sig rules restr es vs (.rule i hs) es' vs') :
    frameE es' = frameE es ++ [freshValue es.length 32] ∧ es.length + 1 ≤ es'.length := by
  cases h with
  | rule j σ hs _ _ _ _ =>
    refine ⟨by rw [frameE_append, frameE_okAt, hout], ?_⟩
    have := congrArg List.length (hout j σ es.length)
    simp only [List.length_append, Rule.okAt, okEntries_length]
    simp at this
    omega

theorem left_out : ∀ (j : Fin left.rules.length) σ (L : Nat),
    (left.rules.get j).outs σ (freshVec L (left.rules.get j).nFresh) = [freshValue L 32]
  | ⟨0, _⟩, _, L => by simp [left.Initialize, freshVec_get]
  | ⟨1, _⟩, _, L => by simp [left.Initialize2, freshVec_get]
  | ⟨2, _⟩, _, L => by simp [left.Register_pk, freshVec_get]

theorem right_out : ∀ (j : Fin right.rules.length) σ (L : Nat),
    (right.rules.get j).outs σ (freshVec L (right.rules.get j).nFresh) = [freshValue L 32]
  | ⟨0, _⟩, _, L => by simp [right.Initialize, freshVec_get]
  | ⟨1, _⟩, _, L => by simp [right.Initialize2, freshVec_get]
  | ⟨2, _⟩, _, L => by simp [right.Register_pk, freshVec_get]

theorem FrameOK.grow {es es' : List Ent} (h : FrameOK es) (hf : frameE es' = frameE es)
    (hl : es.length ≤ es'.length) : FrameOK es' := by
  refine ⟨hf ▸ h.1, fun m hm => ?_⟩
  rw [hf] at hm
  obtain ⟨t, s, ht, e⟩ := h.2 m hm
  exact ⟨t, s, by omega, e⟩

/-- A new fresh value in the view. -/
theorem FrameOK.add {es es' : List Ent} (h : FrameOK es) {s : Nat}
    (hf : frameE es' = frameE es ++ [freshValue es.length s]) (hl : es.length + 1 ≤ es'.length) : FrameOK es' := by
  rw [FrameOK, hf]
  refine ⟨List.nodup_append.2 ⟨h.1, by simp, ?_⟩, ?_⟩
  · intro a ha b hb e
    simp at hb; subst hb; subst e
    obtain ⟨t, s', ht, e⟩ := h.2 _ ha
    have := (freshValue_inj₂ e).1; omega
  · intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨t, s', ht, e⟩ := h.2 m hm; exact ⟨t, s', by omega, e⟩
    · simp at hm; subst hm; exact ⟨es.length, s, by omega, rfl⟩

theorem FrameOK.fresh {es : List Ent} (h : FrameOK es) (s : Nat) :
    FrameOK (es ++ [.rnd s, .net (freshValue es.length s)]) := by
  rw [FrameOK, frameE_rnd]
  refine ⟨List.nodup_append.2 ⟨h.1, by simp, ?_⟩, ?_⟩
  · intro a ha b hb e
    simp at hb; subst hb; subst e
    obtain ⟨t, s', ht, e⟩ := h.2 _ ha
    have := (freshValue_inj₂ e).1; omega
  · intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨t, s', ht, e⟩ := h.2 m hm; exact ⟨t, s', by simp; omega, e⟩
    · simp at hm; subst hm; exact ⟨es.length, s, by simp, rfl⟩

theorem lin_rnd {es : List Ent} (h : LinearE es) (s : Nat) (v : Bytes) : LinearE (es ++ [.rnd s, .net v]) :=
  LinearE.nolin h fun j ri hj => by
    match j, hj with
    | 0, hj => simp at hj
    | 1, hj => simp at hj
    | n + 2, hj => simp at hj

theorem lin_isend {es : List Ent} (h : LinearE es) (m : Bytes) :
    LinearE (es ++ [.ev (isendInst (A := Action) m), .st (.In m)]) :=
  LinearE.nolin h fun j ri hj => by
    match j, hj with
    | 0, hj => simp at hj; subst hj; rfl
    | 1, hj => simp at hj
    | n + 2, hj => simp at hj

theorem lin_init {es : List Ent} (h : LinearE es) (r : Rule Fact Action) (σ : r.Vars) :
    LinearE (es ++ r.okAt σ [] es.length) := linearE_okAt_nil h r σ _

/-! ## The weak bisimulation -/

structure R (esL esR : List Ent) : Prop where
  linL : LinearE esL
  linR : LinearE esR
  okL : FrameOK esL
  okR : FrameOK esR
  len : (frameE esL).length = (frameE esR).length

theorem R.ren {esL esR : List Ent} (h : R esL esR) :
    Renaming (πF (frameE esL) (frameE esR)) ∧ RenL (πF (frameE esL) (frameE esR)) (frameE esL) (frameE esR) :=
  ⟨πF_renaming h.okL h.okR, πF_ren h.len⟩

/-- The relation with the environment's views: the same entries on both sides, network
    messages only. -/
def RV (esL : List Ent) (vsL : List Seen) (esR : List Ent) (vsR : List Seen) : Prop :=
  R esL esR ∧ vsL = vsR ∧ NetOnly vsL

/-- The views correspond by position, as the networks do. -/
theorem RV.ren {esL esR : List Ent} {vs : List Seen} (h : RV esL vs esR vs) :
    Renaming (πF (frameE esL) (frameE esR)) ∧ RenL (πF (frameE esL) (frameE esR)) (viewE esL vs) (viewE esR vs) :=
  ⟨h.1.ren.1, viewOf_pointwise h.1.ren.2.1 h.1.ren.2.2 h.2.2⟩

theorem init_checks_left {σ : left.Initialize.Vars} {es : List Ent} : left.Initialize.checksAt σ [] es := by
  simp [Rule.checksAt, left.Initialize, checkOK]
theorem init_checks_right {σ : right.Initialize.Vars} {es : List Ent} : right.Initialize.checksAt σ [] es := by
  simp [Rule.checksAt, right.Initialize, checkOK]

/-- **Observational equivalence of `InputOutput`**, although Tamarin reports an attack on
    diff-equivalence. -/
theorem Observational_equivalence_proof : Observational_equivalence := by
  refine obs_of_entries trace_disjoint RV ⟨⟨linearE_nil, linearE_nil, ⟨by simp [frameE], by simp [frameE]⟩,
    ⟨by simp [frameE], by simp [frameE]⟩, rfl⟩, rfl, NetOnly.nil⟩ ?_ ?_ ?_ ?_
  · rintro esL vs esR _ ⟨h, rfl, hn⟩ l o esL' vsL' hE hv
    obtain ⟨hπ, hfr⟩ := RV.ren ⟨h, rfl, hn⟩
    cases hE with
    | fresh s hlin hres =>
      refine ⟨_, _, .fresh esR vs s (lin_rnd h.linR _ _) trivial, ⟨hlin, lin_rnd h.linR _ _, h.okL.fresh s,
        h.okR.fresh s, ?_⟩, by rw [h.len], hn.append_net _⟩
      simp [frameE_rnd, h.len]
    | send ρ m hm hlin hres =>
      have hr := ren_eval hπ bytes_disjoint noAC hfr ρ
      rw [hm] at hr
      cases hm' : ρ.eval sig (viewE esR vs) with
      | none => rw [hm'] at hr; cases hr
      | some m' =>
        refine ⟨_, _, .send esR vs ρ m' hm' (lin_isend h.linR _) trivial, ⟨hlin, lin_isend h.linR _,
          h.okL.grow (frameE_isend _ _) (by simp), h.okR.grow (frameE_isend _ _) (by simp), ?_⟩, rfl, hn⟩
        simp [frameE_isend, h.len]
    | test ρ₁ ρ₂ h1 h2 hlin hres =>
      have ht := (ren_test hπ bytes_disjoint noAC hfr ρ₁ ρ₂).1 ⟨h1, h2⟩
      exact ⟨esR, vs, .test esR vs ρ₁ ρ₂ ht.1 ht.2 h.linR trivial, h, rfl, hn⟩
    | recv i hi hni =>
      exact ⟨esR, _, .recv esR vs i (h.len ▸ hi) hni, h, rfl, hn.append_net _⟩
    | elem ρ x m _ hm => exact absurd hm (not_mem_elems rfl)
    | rule j σ hs _ _ _ _ => simp [Label.visible] at hv
  · -- A protocol step of the left side, matched by `Initialize` on the right.
    rintro esL vs esR _ ⟨h, rfl, hn⟩ i hs esL' hE
    obtain ⟨hfL, hlL⟩ := frame_rule left_out hE
    have hlin : LinearE esL' := by cases hE with | rule _ _ _ _ _ hl _ => exact hl
    have hR : StepE sig right.rules right.Restrictions esR vs (.rule (⟨0, by decide⟩ : Fin right.rules.length) [])
        (esR ++ right.Initialize.okAt ⟨⟩ [] esR.length) vs :=
      StepE.rule (rules := right.rules) esR vs ⟨0, by decide⟩ (⟨⟩ : right.Initialize.Vars) [] trivial init_checks_right
        (lin_init h.linR _ _) trivial
    obtain ⟨hfR, hlR⟩ := frame_rule right_out hR
    exact ⟨_, .step hR (.refl _), ⟨hlin, lin_init h.linR _ _, h.okL.add hfL hlL, h.okR.add hfR hlR,
      by rw [hfL, hfR]; simp [h.len]⟩, rfl, hn⟩
  · rintro esL vs esR _ ⟨h, rfl, hn⟩ l o esR' vsR' hE hv
    obtain ⟨hπ, hfr⟩ := RV.ren ⟨h, rfl, hn⟩
    cases hE with
    | fresh s hlin hres =>
      refine ⟨_, _, .fresh esL vs s (lin_rnd h.linL _ _) trivial, ⟨lin_rnd h.linL _ _, hlin, h.okL.fresh s,
        h.okR.fresh s, ?_⟩, by rw [h.len], hn.append_net _⟩
      simp [frameE_rnd, h.len]
    | send ρ m hm hlin hres =>
      have hr := ren_eval hπ bytes_disjoint noAC hfr ρ
      rw [hm] at hr
      cases hm' : ρ.eval sig (viewE esL vs) with
      | none => rw [hm'] at hr; cases hr
      | some m' =>
        refine ⟨_, _, .send esL vs ρ m' hm' (lin_isend h.linL _) trivial, ⟨lin_isend h.linL _, hlin,
          h.okL.grow (frameE_isend _ _) (by simp), h.okR.grow (frameE_isend _ _) (by simp), ?_⟩, rfl, hn⟩
        simp [frameE_isend, h.len]
    | test ρ₁ ρ₂ h1 h2 hlin hres =>
      have ht := (ren_test hπ bytes_disjoint noAC hfr ρ₁ ρ₂).2 ⟨h1, h2⟩
      exact ⟨esL, vs, .test esL vs ρ₁ ρ₂ ht.1 ht.2 h.linL trivial, h, rfl, hn⟩
    | recv i hi hni =>
      exact ⟨esL, _, .recv esL vs i (h.len.symm ▸ hi) hni, h, rfl, hn.append_net _⟩
    | elem ρ x m _ hm => exact absurd hm (not_mem_elems rfl)
    | rule j σ hs _ _ _ _ => simp [Label.visible] at hv
  · -- A protocol step of the right side, matched by `Initialize` on the left.
    rintro esL vs esR _ ⟨h, rfl, hn⟩ i hs esR' hE
    obtain ⟨hfR, hlR⟩ := frame_rule right_out hE
    have hlin : LinearE esR' := by cases hE with | rule _ _ _ _ _ hl _ => exact hl
    have hL : StepE sig left.rules left.Restrictions esL vs (.rule (⟨0, by decide⟩ : Fin left.rules.length) [])
        (esL ++ left.Initialize.okAt ⟨⟩ [] esL.length) vs :=
      StepE.rule (rules := left.rules) esL vs ⟨0, by decide⟩ (⟨⟩ : left.Initialize.Vars) [] trivial init_checks_left
        (lin_init h.linL _ _) trivial
    obtain ⟨hfL, hlL⟩ := frame_rule left_out hL
    exact ⟨_, .step hL (.refl _), ⟨lin_init h.linL _ _, hlin, h.okL.add hfL hlL, h.okR.add hfR hlR,
      by rw [hfL, hfR]; simp [h.len]⟩, rfl, hn⟩

end InputOutputTest
