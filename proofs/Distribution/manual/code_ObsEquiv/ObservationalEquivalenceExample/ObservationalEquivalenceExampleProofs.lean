/-
  `manual/code_ObsEquiv/ObservationalEquivalenceExample` (diff mode, the example of Tamarin's
  manual): Tamarin finds an attack on observational equivalence (found trace, 9 steps); Lean
  refutes the equivalence (decision D103).

  The rule `Example` outputs `pk(~ltk)`, `~a` and `aenc(diff(~a, ~b), pk(~ltk))`. Encryption is
  deterministic, so the environment receives the three outputs (in the order of the rule's
  conclusions), encrypts the second under the first and compares with the third:
  `out 2 = aenc(out 1, out 0)`. On the left this holds. On the right, an encryption
  `aenc(~b, pk(~ltk))` on the network never has its plaintext `~b` on the network, and the other
  messages are fresh values and public keys; the environment's view is a part of the network
  (`viewOf_mem`), whatever outputs the right delivers and in whatever order, so the test fails
  in every state of the right side.
-/
import Distribution.manual.code_ObsEquiv.ObservationalEquivalenceExample.Theory
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace ObservationalEquivalenceExample

#tamarin_disjointness

abbrev Ent := Entry Fact Action

local notation "nd" => Tamarin.node

theorem fresh_isFresh (t s : Nat) : isFresh (freshValue t s) = true := by
  simp [isFresh, freshValue, BytesView.view?_pack]

theorem fresh_ne_node (t s : Nat) (f : String) (xs : List Bytes) : freshValue t s ≠ nd f xs := by
  intro e
  have h := fresh_isFresh t s
  rw [e] at h
  simp [isFresh, bytes_disjoint.rnd_node] at h

theorem app_pk (xs : List Bytes) : Tamarin.app sig "pk" xs = nd "pk" xs := by
  unfold Tamarin.app
  simp [sig, Semantics.Signature.merge, Semantics.Signature.pairing, Semantics.Signature.asymmetricEncryption, Semantics.RRule.rewrite?]
  rfl

theorem app_aenc (xs : List Bytes) : Tamarin.app sig "aenc" xs = nd "aenc" xs := by
  unfold Tamarin.app
  simp [sig, Semantics.Signature.merge, Semantics.Signature.pairing, Semantics.Signature.asymmetricEncryption, Semantics.RRule.rewrite?]
  rfl

/-- The messages the right side's environment sees, of the length-`L` trace: fresh values
    (from before `L`), public keys, and encryptions of fresh values from before `L`. -/
def Kind (L : Nat) (m : Bytes) : Prop :=
  (∃ t s, t < L ∧ m = freshValue t s) ∨ (∃ t, m = nd "pk" [freshValue t 32]) ∨
  (∃ t t', t < L ∧ m = nd "aenc" [freshValue t 32, nd "pk" [freshValue t' 32]])

theorem Kind.mono {L L' : Nat} {m : Bytes} (h : Kind L m) (hl : L ≤ L') : Kind L' m := by
  rcases h with ⟨t, s, ht, rfl⟩ | h | ⟨t, t', ht, rfl⟩
  · exact .inl ⟨t, s, by omega, rfl⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨t, t', by omega, rfl⟩)

/-- The invariant of the right side: the view's messages are of these kinds, and no
    encrypted fresh value is in the view. -/
def FInv (L : Nat) (fr : List Bytes) : Prop :=
  (∀ m ∈ fr, Kind L m) ∧ ∀ t t', nd "aenc" [freshValue t 32, nd "pk" [freshValue t' 32]] ∈ fr → freshValue t 32 ∉ fr

/-- Appending fresh values and public keys of timestamps from `L` on. -/
theorem FInv.append {L L' : Nat} {fr new : List Bytes} (h : FInv L fr) (hl : L ≤ L')
    (hnew : ∀ m ∈ new, Kind L' m) (hfr : ∀ t s, freshValue t s ∈ new → L ≤ t)
    (henc : ∀ t t', nd "aenc" [freshValue t 32, nd "pk" [freshValue t' 32]] ∈ new →
      freshValue t 32 ∉ fr ++ new) :
    FInv L' (fr ++ new) := by
  refine ⟨fun m hm => ?_, fun t t' hm hb => ?_⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact (h.1 m hm).mono hl
    · exact hnew m hm
  · rcases List.mem_append.1 hm with hm | hm
    · rcases List.mem_append.1 hb with hb | hb
      · exact h.2 t t' hm hb
      · -- An old encryption's plaintext is from before `L`; new fresh values are not.
        have hk := h.1 _ hm
        rcases hk with ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨u, u', hu, he⟩
        · exact fresh_ne_node _ _ _ _ he.symm
        · exact absurd (Tamarin.node_inj he).1 (by decide)
        · obtain ⟨-, he⟩ := Tamarin.node_inj he
          simp only [List.cons.injEq] at he
          obtain ⟨rfl, -⟩ := freshValue_inj₂ he.1
          have := hfr _ _ hb
          omega
    · exact henc t t' hm hb

/-- The invariant of the right side's entries and views. -/
def Inv (es : List Ent) (vs : List Seen) : Prop := FInv es.length (frameE es) ∧ NetOnly vs

theorem frameE_fresh (es : List Ent) (s : Nat) :
    frameE (es ++ [.rnd s, .net (freshValue es.length s)]) = frameE es ++ [freshValue es.length s] := by
  rw [frameE_append]; rfl

theorem frameE_send (es : List Ent) (m : Bytes) :
    frameE (es ++ [.ev (isendInst (A := Action) m), .st (.In m)]) = frameE es := by
  rw [frameE_append]; simp [frameE, Entry.net?]

theorem example_outs (σ : right.Example.Vars) (L : Nat) :
    right.Example.outs σ (freshVec L right.Example.nFresh) =
      [nd "pk" [freshValue L 32], freshValue (L + 1) 32,
       nd "aenc" [freshValue (L + 2) 32, nd "pk" [freshValue L 32]]] := by
  simp [right.Example, right.Example.ltk, right.Example.a, right.Example.b, freshVec_get, app_pk, app_aenc]

theorem left_outs (σ : left.Example.Vars) (L : Nat) :
    left.Example.outs σ (freshVec L left.Example.nFresh) =
      [nd "pk" [freshValue L 32], freshValue (L + 1) 32,
       nd "aenc" [freshValue (L + 1) 32, nd "pk" [freshValue L 32]]] := by
  simp [left.Example, left.Example.ltk, left.Example.a, freshVec_get, app_pk, app_aenc]

theorem okAt_length (σ : right.Example.Vars) (hs : List Nat) (L : Nat) :
    (right.Example.okAt σ hs L).length = 7 := by
  simp [Rule.okAt, okEntries, right.Example]

/-- After `Example`, on the left. -/
def es1 : List Ent := [] ++ left.Example.okAt ⟨⟩ [] 0

theorem frame_es1 : frameE es1 =
    [nd "pk" [freshValue 0 32], freshValue 1 32, nd "aenc" [freshValue 1 32, nd "pk" [freshValue 0 32]]] := by
  unfold es1
  rw [List.nil_append]
  erw [frameE_okAt]
  exact left_outs _ 0

/-- The left side's run: `Example` (silent), the environment receives its three outputs, then
    the test `out 2 = aenc(out 1, out 0)`. -/
theorem left_run : WTraceE sig left.rules left.Restrictions
    ([] ++ [.recv] ++ [.recv] ++ [.recv] ++ [.test (.out 2) (.app "aenc" [.out 1, .out 0])]) es1
      [.net 0, .net 1, .net 2] := by
  have h1 : StepE sig left.rules left.Restrictions [] [] (.rule (⟨0, by decide⟩ : Fin left.rules.length) []) es1 [] :=
    StepE.rule (rules := left.rules) [] [] ⟨0, by decide⟩ ⟨⟩ [] trivial (by simp [Rule.checksAt, left.Example, checkOK])
      (linearE_okAt_nil linearE_nil _ _ _) trivial
  have hl : (frameE es1).length = 3 := by rw [frame_es1]; rfl
  have r0 : StepE sig left.rules left.Restrictions es1 [] .recv es1 [.net 0] :=
    .recv es1 [] 0 (by omega) List.not_mem_nil
  have r1 : StepE sig left.rules left.Restrictions es1 [.net 0] .recv es1 [.net 0, .net 1] :=
    .recv es1 [.net 0] 1 (by omega) (by simp)
  have r2 : StepE sig left.rules left.Restrictions es1 [.net 0, .net 1] .recv es1 [.net 0, .net 1, .net 2] :=
    .recv es1 [.net 0, .net 1] 2 (by omega) (by simp)
  have hv : viewE es1 [.net 0, .net 1, .net 2] = frameE es1 := by
    simp [viewE, viewOf, Seen.value, frame_es1]
  refine .test (.recv (.recv (.recv (.rule .nil h1) r0) r1) r2)
    (.test es1 _ _ _ ?_ ?_ (linearE_okAt_nil linearE_nil _ _ _) trivial)
  · rw [hv]; simp [Recipe.eval, frame_es1]
  · have hd : sig.destructors = [] := rfl
    rw [hv]
    simp only [Recipe.eval, Recipe.evalList, frame_es1]
    simp [app_aenc, hd]
    all_goals rfl

/-- **Tamarin's attack, in Lean**: the two sides are not observationally equivalent. -/
theorem not_Observational_equivalence : ¬ Observational_equivalence := by
  refine not_obs_of_entries_inv trace_disjoint left_run Inv
    ⟨⟨by simp [frameE], by simp [frameE]⟩, NetOnly.nil⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · intro es vs i hs es' ⟨hI, hn⟩ hE
    refine ⟨?_, hn⟩
    cases hE with
    | rule j σ hs hwf hc hl hres =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ with
      | 0, hj, σ =>
        change FInv (es ++ right.Example.okAt σ hs es.length).length (frameE (es ++ right.Example.okAt σ hs es.length))
        rw [frameE_append]
        erw [frameE_okAt]
        have eo := example_outs σ es.length
        have ol := okAt_length σ hs es.length
        rw [eo, List.length_append, ol]
        refine FInv.append hI (by omega) ?_ ?_ ?_
        · intro m hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact .inr (.inl ⟨_, rfl⟩)
          · exact .inl ⟨_, _, by omega, rfl⟩
          · exact .inr (.inr ⟨_, _, by omega, rfl⟩)
        · intro t s hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with e | e | e
          · exact absurd e (fresh_ne_node _ _ _ _)
          · obtain ⟨rfl, -⟩ := freshValue_inj₂ e; omega
          · exact absurd e (fresh_ne_node _ _ _ _)
        · intro t t' hm hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with e | e | e
          · exact absurd (Tamarin.node_inj e).1 (by decide)
          · exact fresh_ne_node _ _ _ _ e.symm
          · obtain ⟨-, e⟩ := Tamarin.node_inj e
            simp only [List.cons.injEq] at e
            obtain ⟨rfl, -⟩ := freshValue_inj₂ e.1.symm
            rcases List.mem_append.1 hb with hb | hb
            · -- The old network's fresh values are from before `es.length`.
              rcases hI.1 _ hb with ⟨u, s, hu, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩
              · obtain ⟨rfl, -⟩ := freshValue_inj₂ he; omega
              · exact fresh_ne_node _ _ _ _ he
              · exact fresh_ne_node _ _ _ _ he
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with e | e | e
              · exact fresh_ne_node _ _ _ _ e
              · obtain ⟨h1, -⟩ := freshValue_inj₂ e; omega
              · exact fresh_ne_node _ _ _ _ e
      | n + 1, hj, _ => exact absurd hj (by simp [right.rules])
  · intro es vs s ⟨hI, hn⟩
    refine ⟨?_, hn.append_net _⟩
    change FInv (es ++ _).length (frameE (es ++ [.rnd s, .net (freshValue es.length s)]))
    rw [frameE_fresh, List.length_append]
    refine FInv.append hI (by simp) ?_ ?_ ?_
    · intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact .inl ⟨_, _, by simp, rfl⟩
    · intro t s' hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, -⟩ := freshValue_inj₂ hm.symm
      exact Nat.le_refl _
    · intro t t' hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact absurd hm (fresh_ne_node _ _ _ _).symm
  · intro es vs m ⟨hI, hn⟩
    refine ⟨?_, hn⟩
    change FInv (es ++ _).length (frameE (es ++ [.ev (isendInst m), .st (.In m)]))
    rw [frameE_send, List.length_append]
    exact ⟨fun m' hm => (hI.1 m' hm).mono (by simp), hI.2⟩
  · intro es vs i ⟨hI, hn⟩ _
    exact ⟨hI, hn.append_net _⟩
  · intro es vs ρ x m _ _ hm
    exact absurd hm (not_mem_elems rfl)
  · intro es vs ⟨hI, hn⟩ h1 e
    have hmem : ∀ {k : Nat} {m : Bytes}, (viewE es vs)[k]? = some m → m ∈ frameE es :=
      fun h => viewOf_mem hn (List.mem_of_getElem? h)
    simp only [Recipe.eval, Recipe.evalList] at e h1
    cases h2 : (viewE es vs)[2]? with
    | none => rw [h2] at h1; cases h1
    | some m2 =>
      rw [h2] at e
      have hp : sig.isPublic "aenc" 2 = true := by decide
      have hd : sig.destructors = [] := rfl
      cases h1' : (viewE es vs)[1]? with
      | none => rw [h1'] at e; simp [hp, hd] at e
      | some m1 =>
      cases h0 : (viewE es vs)[0]? with
      | none => rw [h1', h0] at e; simp [hp, hd] at e
      | some m0 =>
      rw [h1', h0] at e
      have e' : m2 = Tamarin.app sig "aenc" [m1, m0] := by simpa [hp, hd] using e
      rw [app_aenc] at e'
      rcases hI.1 _ (hmem h2) with ⟨_, _, _, he⟩ | ⟨_, he⟩ | ⟨t, t', _, he⟩
      · exact fresh_ne_node _ _ _ _ (he.symm.trans e')
      · exact absurd (Tamarin.node_inj (he.symm.trans e')).1 (by decide)
      · obtain ⟨-, e2⟩ := Tamarin.node_inj (he.symm.trans e')
        simp only [List.cons.injEq] at e2
        exact hI.2 t t' (he ▸ hmem h2) (e2.1 ▸ hmem h1')

end ObservationalEquivalenceExample
