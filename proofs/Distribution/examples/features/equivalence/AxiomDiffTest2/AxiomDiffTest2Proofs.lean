/-
  `features/equivalence/AxiomDiffTest2` (diff mode): Tamarin reports an attack on
  observational equivalence (found trace, 5 steps), but the two sides are observationally
  equivalent; Lean proves it (decision D103).

  `Test` creates `Fact(~f)`, `Test2` turns it into `Fact2(~f)`, and neither outputs anything.
  On the left, the restrictions `blockLeft [left]` and `blockLeft2 [left]` forbid `Test2` after
  `Test` for the same `f`: the left side can take `Test` steps only, the right side both. The
  environment sees no protocol step and no protocol message, so it cannot tell them apart.
  Tamarin's attack is on diff-equivalence: the right's `Test2` instance has no mirror on the
  left.

  The proof is a weak bisimulation (`obs_of_entries`): a protocol step of one side is matched
  by no step of the other, a visible step by the same step, with the same view entries. The
  network holds only the environment's own random values (no protocol step outputs anything,
  so `recv` has nothing to receive), which sit at different trace positions on the two sides
  (the sides take different numbers of protocol steps); the networks, hence the views,
  correspond by position, a one-to-one renaming (`TamarinDyLean/Diff/Rename.lean`).
-/
import Distribution.examples.features.equivalence.AxiomDiffTest2.Theory
import TamarinDyLean.Diff.Rename

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace AxiomDiffTest2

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

/-- Protocol steps output nothing. -/
theorem frame_rule {rules : List (Rule Fact Action)} {restr : ExecTrace → Prop}
    (hout : ∀ (j : Fin rules.length) σ fr, (rules.get j).outs σ fr = [])
    {es es' : List Ent} {vs vs' : List Seen} {i : Nat} {hs : List Nat}
    (h : StepE sig rules restr es vs (.rule i hs) es' vs') :
    frameE es' = frameE es := by
  cases h with
  | rule j σ hs _ _ _ _ =>
    rw [frameE_append, frameE_okAt, hout, List.append_nil]

theorem left_out : ∀ (j : Fin left.rules.length) σ fr, (left.rules.get j).outs σ fr = []
  | ⟨0, _⟩, _, _ => rfl
  | ⟨1, _⟩, _, _ => rfl

theorem right_out : ∀ (j : Fin right.rules.length) σ fr, (right.rules.get j).outs σ fr = []
  | ⟨0, _⟩, _, _ => rfl
  | ⟨1, _⟩, _, _ => rfl

theorem FrameOK.grow {es es' : List Ent} (h : FrameOK es) (hf : frameE es' = frameE es)
    (hl : es.length ≤ es'.length) : FrameOK es' := by
  refine ⟨hf ▸ h.1, fun m hm => ?_⟩
  rw [hf] at hm
  obtain ⟨t, s, ht, e⟩ := h.2 m hm
  exact ⟨t, s, by omega, e⟩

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

/-! ## The left side's restrictions after the environment's steps -/

theorem loggedAt_build_inv {es : List Ent} {i : Nat} {ri : RuleInstance Action}
    (h : (build es).EventLoggedAt ri i) : es[i]? = some (.ev ri) := by
  simp only [Trace.EventLoggedAt] at h
  rw [at?_build_ev trace_disjoint] at h
  cases he : es[i]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    cases e <;> simp_all [Entry.ev?]

/-- The environment's steps log no action of the theory. -/
theorem actionAt_old {es new : List Ent} (hnew : ∀ (j : Nat) (ri : RuleInstance Action), new[j]? = some (.ev ri) → ∀ b : Action, LAction.user b ∉ ri.actions)
    {i : Nat} {a : Action} (h : ActionAt (build (es ++ new)) i (LAction.user a)) :
    ActionAt (build es) i (LAction.user a) := by
  obtain ⟨ri, hl, ha⟩ := h
  have he := loggedAt_build_inv hl
  rcases Nat.lt_or_ge i es.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at he
    exact ⟨ri, loggedAt_build trace_disjoint he, ha⟩
  · rw [List.getElem?_append_right hge] at he
    exact absurd ha (hnew _ _ he a)

theorem restr_old {es new : List Ent} (hnew : ∀ (j : Nat) (ri : RuleInstance Action), new[j]? = some (.ev ri) → ∀ b : Action, LAction.user b ∉ ri.actions)
    (h : left.Restrictions (build es)) : left.Restrictions (build (es ++ new)) :=
  ⟨fun i j f ⟨h1, h2⟩ => h.1 i j f ⟨actionAt_old hnew h1, actionAt_old hnew h2⟩,
   fun i f h1 j h2 => h.2.1 i f (actionAt_old hnew h1) j (actionAt_old hnew h2), trivial⟩

theorem nouser_rnd (s : Nat) (v : Bytes) :
    ∀ (j : Nat) (ri : RuleInstance Action), ([.rnd s, .net v] : List Ent)[j]? = some (.ev ri) → ∀ b : Action, LAction.user b ∉ ri.actions := by
  intro j ri h
  match j, h with
  | 0, h => simp at h
  | 1, h => simp at h
  | n + 2, h => simp at h

theorem nouser_isend (m : Bytes) :
    ∀ (j : Nat) (ri : RuleInstance Action), ([.ev (isendInst m), .st (.In m)] : List Ent)[j]? = some (.ev ri) → ∀ b : Action, LAction.user b ∉ ri.actions := by
  intro j ri h
  match j, h with
  | 0, h => simp at h; subst h; simp [isendInst]
  | 1, h => simp at h
  | n + 2, h => simp at h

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

/-! ## The weak bisimulation -/

/-- **The relation**: linear traces, the left one within its restrictions, and views of
    distinct fresh values, of the same length. -/
structure R (esL esR : List Ent) : Prop where
  linL : LinearE esL
  linR : LinearE esR
  restrL : left.Restrictions (build esL)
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

/-- **Observational equivalence of `AxiomDiffTest2`**, although Tamarin reports an attack on
    diff-equivalence. -/
theorem Observational_equivalence_proof : Observational_equivalence := by
  refine obs_of_entries trace_disjoint RV ⟨⟨linearE_nil, linearE_nil, ⟨fun _ _ _ ⟨h, _⟩ => by
      obtain ⟨ri, hl, _⟩ := h; have := loggedAt_build_inv hl; simp at this,
    fun _ _ h => by obtain ⟨ri, hl, _⟩ := h; have := loggedAt_build_inv hl; simp at this, trivial⟩,
    ⟨by simp [frameE], by simp [frameE]⟩, ⟨by simp [frameE], by simp [frameE]⟩, rfl⟩, rfl, NetOnly.nil⟩
    ?_ ?_ ?_ ?_
  · -- A visible step of the left side, matched by the same step on the right.
    rintro esL vs esR _ ⟨h, rfl, hn⟩ l o esL' vsL' hE hv
    obtain ⟨hπ, hfr⟩ := RV.ren ⟨h, rfl, hn⟩
    cases hE with
    | fresh s hlin hres =>
      refine ⟨_, _, .fresh esR vs s (lin_rnd h.linR _ _) trivial, ⟨hlin, lin_rnd h.linR _ _, hres,
        h.okL.fresh s, h.okR.fresh s, ?_⟩, by rw [h.len], hn.append_net _⟩
      simp [frameE_rnd, h.len]
    | send ρ m hm hlin hres =>
      have hr := ren_eval hπ bytes_disjoint noAC hfr ρ
      rw [hm] at hr
      cases hm' : ρ.eval sig (viewE esR vs) with
      | none => rw [hm'] at hr; cases hr
      | some m' =>
        refine ⟨_, _, .send esR vs ρ m' hm' (lin_isend h.linR _) trivial, ⟨hlin, lin_isend h.linR _, hres,
          h.okL.grow (frameE_isend _ _) (by simp), h.okR.grow (frameE_isend _ _) (by simp), ?_⟩, rfl, hn⟩
        simp [frameE_isend, h.len]
    | test ρ₁ ρ₂ h1 h2 hlin hres =>
      have ht := (ren_test hπ bytes_disjoint noAC hfr ρ₁ ρ₂).1 ⟨h1, h2⟩
      exact ⟨esR, vs, .test esR vs ρ₁ ρ₂ ht.1 ht.2 h.linR trivial, h, rfl, hn⟩
    | recv i hi hni =>
      exact ⟨esR, _, .recv esR vs i (h.len ▸ hi) hni, h, rfl, hn.append_net _⟩
    | elem ρ x m _ hm => exact absurd hm (not_mem_elems rfl)
    | rule j σ hs _ _ _ _ => simp [Label.visible] at hv
  · -- A protocol step of the left side, matched by no step.
    rintro esL vs esR _ ⟨h, rfl, hn⟩ i hs esL' hE
    refine ⟨esR, .refl esR, ?_, rfl, hn⟩
    have hf := frame_rule left_out hE
    cases hE with
    | rule j σ hs' hwf hc hlin hres =>
      exact ⟨hlin, h.linR, hres, h.okL.grow hf (by simp), h.okR, by rw [hf]; exact h.len⟩
  · -- A visible step of the right side, matched by the same step on the left.
    rintro esL vs esR _ ⟨h, rfl, hn⟩ l o esR' vsR' hE hv
    obtain ⟨hπ, hfr⟩ := RV.ren ⟨h, rfl, hn⟩
    cases hE with
    | fresh s hlin hres =>
      refine ⟨_, _, .fresh esL vs s (lin_rnd h.linL _ _) (restr_old (nouser_rnd _ _) h.restrL),
        ⟨lin_rnd h.linL _ _, hlin, restr_old (nouser_rnd _ _) h.restrL, h.okL.fresh s, h.okR.fresh s, ?_⟩,
        by rw [h.len], hn.append_net _⟩
      simp [frameE_rnd, h.len]
    | send ρ m hm hlin hres =>
      have hr := ren_eval hπ bytes_disjoint noAC hfr ρ
      rw [hm] at hr
      cases hm' : ρ.eval sig (viewE esL vs) with
      | none => rw [hm'] at hr; cases hr
      | some m' =>
        refine ⟨_, _, .send esL vs ρ m' hm' (lin_isend h.linL _) (restr_old (nouser_isend _) h.restrL),
          ⟨lin_isend h.linL _, hlin, restr_old (nouser_isend _) h.restrL,
          h.okL.grow (frameE_isend _ _) (by simp), h.okR.grow (frameE_isend _ _) (by simp), ?_⟩, rfl, hn⟩
        simp [frameE_isend, h.len]
    | test ρ₁ ρ₂ h1 h2 hlin hres =>
      have ht := (ren_test hπ bytes_disjoint noAC hfr ρ₁ ρ₂).2 ⟨h1, h2⟩
      exact ⟨esL, vs, .test esL vs ρ₁ ρ₂ ht.1 ht.2 h.linL h.restrL, h, rfl, hn⟩
    | recv i hi hni =>
      exact ⟨esL, _, .recv esL vs i (h.len.symm ▸ hi) hni, h, rfl, hn.append_net _⟩
    | elem ρ x m _ hm => exact absurd hm (not_mem_elems rfl)
    | rule j σ hs _ _ _ _ => simp [Label.visible] at hv
  · -- A protocol step of the right side, matched by no step.
    rintro esL vs esR _ ⟨h, rfl, hn⟩ i hs esR' hE
    refine ⟨esL, .refl esL, ?_, rfl, hn⟩
    have hf := frame_rule right_out hE
    cases hE with
    | rule j σ hs' hwf hc hlin hres =>
      exact ⟨h.linL, hlin, h.restrL, h.okL, h.okR.grow hf (by simp), by rw [hf]; exact h.len⟩

end AxiomDiffTest2
