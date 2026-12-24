/- A copy of `Distribution/examples/ccs15/rfid_feldhofer/RfidFeldhoferProofs.lean` for
   `features/auto-sources/tamarin-repo/ccs15/rfid-feldhofer-wsl`, which differs from
   `ccs15/rfid-feldhofer` only in a lemma that is commented out (the rules are the same). -/
/-
  `ccs15/rfid-feldhofer` (diff mode): Lean proves `Observational_equivalence`, which Tamarin
  verifies in 383 steps (decision D104).

  The two sides differ in which key of a setup the reader and the tag use: on the left both use
  the first key `~k1`, on the right both use the second key `~k2` (the reader's pattern
  `!Reader(diff(<~k, ~k2>, <~k2, ~k>))`, the tag's `diff(~k1, ~k2)`). The keys never leave the
  protocol, so the environment cannot tell them apart: the right side's trace is the left
  side's with the two keys of each setup swapped.

  The proof is a lockstep equivalence (notion (c)). The two traces have entries of the same
  kinds, rule instances with the same premise handles, the same `!Reader` and `!Tag` facts,
  and messages and other facts equal up to the renaming `πOf keys` that swaps the two keys of
  each setup (`keys`: the setups' indices). The renaming grows with each setup; existing values
  are young (their fresh values are older than the new keys), so it does not change them
  (`Ren.mono`). The environment's view holds the same network messages on both sides (the same
  entries `vs`, D291, D292), so the views correspond under the renaming too, and the
  environment's recipes commute with it (`ren_eval`, `ren_test`, `TamarinDyLean/Diff/Rename.lean`).
-/
import Distribution.examples.features.auto_sources.tamarin_repo.ccs15.rfid_feldhofer_wsl.Theory
import TamarinDyLean.Diff.Rename

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace RFID_Feldhofer

#tamarin_disjointness

abbrev Ent := Entry Fact Action

local notation "nd" => Tamarin.node

theorem noAC : NoAC sig := ⟨rfl, rfl, rfl, rfl⟩

/-! ## The renaming of keys -/

/-- The fresh value of index `t`. -/
abbrev fv (t : Nat) : Bytes := freshValue t 32

/-- The key pair of the setup at index `t`. -/
def kp (t : Nat) : Bytes := Tamarin.app sig "pair" [fv t, fv (t + 1)]

/-- Swap the two keys of each setup. -/
def πOf (keys : List Nat) (a b : Bytes) : Prop :=
  ∃ t ∈ keys, (a = fv t ∧ b = fv (t + 1)) ∨ (a = fv (t + 1) ∧ b = fv t)

/-- The setups' key pairs do not overlap. -/
def KeysOK (keys : List Nat) : Prop := ∀ t ∈ keys, ∀ t' ∈ keys, t' = t + 1 → False

theorem fv_inj {t t' : Nat} (h : fv t = fv t') : t = t' := (freshValue_inj₂ h).1

/-- The key renaming is symmetric (a product of swaps). -/
theorem keys_symm {keys : List Nat} {a b : Bytes} : πOf keys a b → πOf keys b a := by
  rintro ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨t, ht, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨t, ht, .inl ⟨rfl, rfl⟩⟩

theorem keys_closed {keys : List Nat} : Closed (πOf keys) := fun h => ⟨_, keys_symm h⟩

theorem keys_func {keys : List Nat} (hk : KeysOK keys) {a b b' : Bytes} :
    πOf keys a b → πOf keys a b' → b = b' := by
  rintro ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨t', ht', ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
  · have := fv_inj e; subst this; rfl
  · have := fv_inj e; exact (hk t' ht' t ht this).elim
  · have := fv_inj e; exact (hk t ht t' ht' this.symm).elim
  · have := fv_inj e; obtain rfl : t = t' := by omega
    rfl

theorem keys_renaming {keys : List Nat} (hk : KeysOK keys) : Renaming (πOf keys) where
  fresh := by
    rintro a b ⟨t, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact ⟨t, 32, rfl⟩
    · exact ⟨t + 1, 32, rfl⟩
  fresh' := by
    rintro a b ⟨t, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨t + 1, 32, rfl⟩
    · exact ⟨t, 32, rfl⟩
  func := keys_func hk
  inj h h' := keys_func hk (keys_symm h) (keys_symm h')

/-! ## Corresponding entries -/

/-- Corresponding facts: the same `!Reader` and `!Tag` facts (of a setup's key pair), the
    other facts' arguments renamed. -/
def FRel (π : Bytes → Bytes → Prop) (keys : List Nat) : Fact → Fact → Prop
  | .Reader x, .Reader x' => x = x' ∧ ∃ t ∈ keys, x = kp t
  | .Tag x, .Tag x' => x = x' ∧ ∃ t ∈ keys, x = kp t
  | .Reader_Sent n, .Reader_Sent n' => Ren π n n'
  | .Reader_Done a b c, .Reader_Done a' b' c' => Ren π a a' ∧ Ren π b b' ∧ Ren π c c'
  | .Trun a b c, .Trun a' b' c' => Ren π a a' ∧ Ren π b b' ∧ Ren π c c'
  | .Tdone a b c, .Tdone a' b' c' => Ren π a a' ∧ Ren π b b' ∧ Ren π c c'
  | _, _ => False

/-- Corresponding entries. -/
def ERel (π : Bytes → Bytes → Prop) (keys : List Nat) : Ent → Ent → Prop
  | .net m, .net m' => Ren π m m'
  | .rnd s, .rnd s' => s = s'
  | .st (.In m), .st (.In m') => Ren π m m'
  | .st (.user f), .st (.user f') => FRel π keys f f'
  | .ev r, .ev r' => r.rule = r'.rule ∧ r.linear = r'.linear ∧ r.persistent = r'.persistent
  | _, _ => False

/-- The values of a fact. -/
def Fact.vals : Fact → List Bytes
  | .Reader x | .Tag x | .Reader_Sent x => [x]
  | .Reader_Done a b c | .Trun a b c | .Tdone a b c => [a, b, c]

/-- The values of an entry are young. -/
def YoungE (L : Nat) : Ent → Prop
  | .net m | .st (.In m) => Young L m
  | .st (.user f) => ∀ v ∈ f.vals, Young L v
  | _ => True

theorem YoungE.mono {L L' : Nat} {e : Ent} (h : YoungE L e) (hl : L ≤ L') : YoungE L' e := by
  match e, h with
  | .net m, h => exact Young.mono h hl
  | .st (.In m), h => exact Young.mono h hl
  | .st (.user f), h => exact fun v hv => Young.mono (h v hv) hl
  | .rnd _, _ => trivial
  | .ev _, _ => trivial

/-- **The relation between the two sides' traces**, for the setups at `keys`. -/
structure Inv (keys : List Nat) (esL esR : List Ent) : Prop where
  len : esL.length = esR.length
  keysOK : KeysOK keys
  keys_lt : ∀ t ∈ keys, t + 1 < esL.length
  rel : ∀ i (h : i < esL.length) (h' : i < esR.length), ERel (πOf keys) keys esL[i] esR[i]
  young : ∀ e ∈ esL, YoungE esL.length e

def TrInv (esL esR : List Ent) : Prop := ∃ keys, Inv keys esL esR

theorem TrInv.nil : TrInv [] [] :=
  ⟨[], rfl, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ h => by simp at h⟩

/-! ## What corresponding traces have in common -/

theorem erel_getElem? {π : Bytes → Bytes → Prop} {keys : List Nat} {esL esR : List Ent}
    (hl : esL.length = esR.length) (h : ∀ i (h : i < esL.length) (h' : i < esR.length), ERel π keys esL[i] esR[i])
    {i : Nat} {e : Ent} (he : esL[i]? = some e) : ∃ e', esR[i]? = some e' ∧ ERel π keys e e' := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 he
  exact ⟨esR[i]'(hl ▸ hi), List.getElem?_eq_getElem _, h i hi (hl ▸ hi)⟩

theorem erel_getElem?' {π : Bytes → Bytes → Prop} {keys : List Nat} {esL esR : List Ent}
    (hl : esL.length = esR.length) (h : ∀ i (h : i < esL.length) (h' : i < esR.length), ERel π keys esL[i] esR[i])
    {i : Nat} {e' : Ent} (he : esR[i]? = some e') : ∃ e, esL[i]? = some e ∧ ERel π keys e e' := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 he
  exact ⟨esL[i]'(hl ▸ hi), List.getElem?_eq_getElem _, h i (hl ▸ hi) hi⟩

/-- The environment's views correspond. -/
theorem frame_ren {π : Bytes → Bytes → Prop} {keys : List Nat} :
    ∀ {esL esR : List Ent}, esL.length = esR.length →
      (∀ i (h : i < esL.length) (h' : i < esR.length), ERel π keys esL[i] esR[i]) →
      RenL π (frameE esL) (frameE esR)
  | [], [], _, _ => RenL.nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | e :: es, e' :: es', hl, h => by
    have h0 : ERel π keys e e' := h 0 (by simp) (by simp)
    have ih := frame_ren (esL := es) (esR := es') (by simpa using hl)
      (fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi'))
    simp only [frameE, List.filterMap_cons] at ih ⊢
    match e, e', h0 with
    | .net m, .net m', h0 => exact RenL.cons h0 ih
    | .rnd _, .rnd _, _ => exact ih
    | .st (.In _), .st (.In _), _ => exact ih
    | .st (.user _), .st (.user _), _ => exact ih
    | .ev _, .ev _, _ => exact ih

/-- Linearity carries over. -/
theorem linear_of_rel {π : Bytes → Bytes → Prop} {keys : List Nat} {esL esR : List Ent}
    (hl : esL.length = esR.length) (h : ∀ i (h : i < esL.length) (h' : i < esR.length), ERel π keys esL[i] esR[i])
    (hlin : LinearE esL) : LinearE esR := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  obtain ⟨e₁, he₁, hr₁⟩ := erel_getElem?' hl h h1
  obtain ⟨e₂, he₂, hr₂⟩ := erel_getElem?' hl h h2
  match e₁, e₂, hr₁, hr₂ with
  | .ev q₁, .ev q₂, hr₁, hr₂ =>
    exact hlin i₁ i₂ k₁ k₂ hh q₁ q₂ he₁ he₂ (hr₁.2.1 ▸ hk1) (hr₂.2.1 ▸ hk2)

theorem linear_of_rel' {π : Bytes → Bytes → Prop} {keys : List Nat} {esL esR : List Ent}
    (hl : esL.length = esR.length) (h : ∀ i (h : i < esL.length) (h' : i < esR.length), ERel π keys esL[i] esR[i])
    (hlin : LinearE esR) : LinearE esL := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  obtain ⟨e₁, he₁, hr₁⟩ := erel_getElem? hl h h1
  obtain ⟨e₂, he₂, hr₂⟩ := erel_getElem? hl h h2
  match e₁, e₂, hr₁, hr₂ with
  | .ev q₁, .ev q₂, hr₁, hr₂ =>
    exact hlin i₁ i₂ k₁ k₂ hh q₁ q₂ he₁ he₂ (hr₁.2.1 ▸ hk1) (hr₂.2.1 ▸ hk2)

/-! ## Growing the traces -/

theorem young_fresh {t L s : Nat} (h : t < L) : Young L (freshValue t s) := by
  intro t' s' ho
  generalize e : freshValue t s = v at ho
  cases ho with
  | here => obtain ⟨rfl, -⟩ := freshValue_inj₂ e; exact h
  | arg _ _ => have := bytes_disjoint.app_rnd t s; rw [e, view_node] at this; cases this

/-- A fresh value from `L` on is not renamed. -/
theorem ren_new {keys : List Nat} {L : Nat} (hk : ∀ t ∈ keys, t + 1 < L) {t s : Nat} (ht : L ≤ t) :
    Ren (πOf keys) (freshValue t s) (freshValue t s) := by
  refine .atom (bytes_disjoint.app_rnd t s) ?_ ?_
  · rintro b ⟨t', ht', ⟨e, -⟩ | ⟨e, -⟩⟩
    · have := (freshValue_inj₂ e).1; have := hk t' ht'; omega
    · have := (freshValue_inj₂ e).1; have := hk t' ht'; omega
  · rintro b ⟨t', ht', ⟨-, e⟩ | ⟨-, e⟩⟩
    · have := (freshValue_inj₂ e).1; have := hk t' ht'; omega
    · have := (freshValue_inj₂ e).1; have := hk t' ht'; omega

theorem Inv.append {keys : List Nat} {esL esR newL newR : List Ent} (h : Inv keys esL esR)
    (hl : newL.length = newR.length)
    (hrel : ∀ j (h : j < newL.length) (h' : j < newR.length), ERel (πOf keys) keys newL[j] newR[j])
    (hy : ∀ e ∈ newL, YoungE (esL.length + newL.length) e) :
    Inv keys (esL ++ newL) (esR ++ newR) where
  len := by simp [h.len, hl]
  keysOK := h.keysOK
  keys_lt t ht := by have := h.keys_lt t ht; simp; omega
  rel i hi hi' := by
    rcases Nat.lt_or_ge i esL.length with hlt | hge
    · rw [List.getElem_append_left hlt, List.getElem_append_left (h.len ▸ hlt)]
      exact h.rel i hlt (h.len ▸ hlt)
    · rw [List.getElem_append_right hge, List.getElem_append_right (h.len ▸ hge)]
      simp only [List.length_append] at hi hi'
      have := hrel (i - esL.length) (by omega) (by have := h.len; omega)
      simpa [h.len] using this
  young e he := by
    rw [List.length_append]
    rcases List.mem_append.1 he with he | he
    · exact (h.young e he).mono (by omega)
    · exact hy e he

/-- A relation for the setups at `keys` holds for more setups, on young values. -/
theorem ERel.grow {keys : List Nat} {L : Nat} {e e' : Ent} (h : ERel (πOf keys) keys e e')
    (hy : YoungE L e) : ERel (πOf (L :: keys)) (L :: keys) e e' := by
  have hsub : ∀ {x y}, πOf keys x y → πOf (L :: keys) x y := fun ⟨t, ht, hh⟩ => ⟨t, List.mem_cons_of_mem _ ht, hh⟩
  have hnew : ∀ {a : Bytes}, Young L a → ∀ {x y}, πOf (L :: keys) x y → Occurs x a → πOf keys x y := by
    intro a ha x y ⟨t, ht, hh⟩ ho
    rcases List.mem_cons.1 ht with rfl | ht
    · rcases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have := ha _ _ ho; omega
      · have := ha _ _ ho; omega
    · exact ⟨t, ht, hh⟩
  have hnew' : ∀ {a : Bytes}, Young L a → ∀ {x y}, πOf (L :: keys) x y → Occurs y a → πOf keys x y :=
    fun ha _ _ hxy ho => keys_symm (hnew ha (keys_symm hxy) ho)
  have hk : ∀ {t}, t ∈ keys → t ∈ L :: keys := fun ht => List.mem_cons_of_mem _ ht
  match e, e', h, hy with
  | .net m, .net m', h, hy => exact Ren.mono h hsub (hnew hy) (hnew' hy)
  | .rnd _, .rnd _, h, _ => exact h
  | .st (.In m), .st (.In m'), h, hy => exact Ren.mono h hsub (hnew hy) (hnew' hy)
  | .ev _, .ev _, h, _ => exact h
  | .st (.user f), .st (.user f'), h, hy =>
    have hv : ∀ v ∈ f.vals, Young L v := hy
    match f, f', h with
    | .Reader x, .Reader _, ⟨rfl, t, ht, hx⟩ => exact ⟨rfl, t, hk ht, hx⟩
    | .Tag x, .Tag _, ⟨rfl, t, ht, hx⟩ => exact ⟨rfl, t, hk ht, hx⟩
    | .Reader_Sent n, .Reader_Sent _, h => exact Ren.mono h hsub (hnew (hv n (by simp [Fact.vals]))) (hnew' (hv n (by simp [Fact.vals])))
    | .Reader_Done a b c, .Reader_Done _ _ _, ⟨h1, h2, h3⟩ =>
      exact ⟨Ren.mono h1 hsub (hnew (hv a (by simp [Fact.vals]))) (hnew' (hv a (by simp [Fact.vals]))), Ren.mono h2 hsub (hnew (hv b (by simp [Fact.vals]))) (hnew' (hv b (by simp [Fact.vals]))),
        Ren.mono h3 hsub (hnew (hv c (by simp [Fact.vals]))) (hnew' (hv c (by simp [Fact.vals])))⟩
    | .Trun a b c, .Trun _ _ _, ⟨h1, h2, h3⟩ =>
      exact ⟨Ren.mono h1 hsub (hnew (hv a (by simp [Fact.vals]))) (hnew' (hv a (by simp [Fact.vals]))), Ren.mono h2 hsub (hnew (hv b (by simp [Fact.vals]))) (hnew' (hv b (by simp [Fact.vals]))),
        Ren.mono h3 hsub (hnew (hv c (by simp [Fact.vals]))) (hnew' (hv c (by simp [Fact.vals])))⟩
    | .Tdone a b c, .Tdone _ _ _, ⟨h1, h2, h3⟩ =>
      exact ⟨Ren.mono h1 hsub (hnew (hv a (by simp [Fact.vals]))) (hnew' (hv a (by simp [Fact.vals]))), Ren.mono h2 hsub (hnew (hv b (by simp [Fact.vals]))) (hnew' (hv b (by simp [Fact.vals]))),
        Ren.mono h3 hsub (hnew (hv c (by simp [Fact.vals]))) (hnew' (hv c (by simp [Fact.vals])))⟩

/-- A setup at `esL.length` adds its keys to the renaming. -/
theorem Inv.setup {keys : List Nat} {esL esR newL newR : List Ent} (h : Inv keys esL esR)
    (hl : newL.length = newR.length) (h2 : 2 ≤ newL.length)
    (hrel : ∀ j (h : j < newL.length) (h' : j < newR.length),
      ERel (πOf (esL.length :: keys)) (esL.length :: keys) newL[j] newR[j])
    (hy : ∀ e ∈ newL, YoungE (esL.length + newL.length) e) :
    Inv (esL.length :: keys) (esL ++ newL) (esR ++ newR) where
  len := by simp [h.len, hl]
  keysOK := by
    intro t ht t' ht' e
    rcases List.mem_cons.1 ht with rfl | ht <;> rcases List.mem_cons.1 ht' with rfl | ht'
    · omega
    · have := h.keys_lt t' ht'; omega
    · have := h.keys_lt t ht; omega
    · exact h.keysOK t ht t' ht' e
  keys_lt t ht := by
    rcases List.mem_cons.1 ht with rfl | ht
    · simp; omega
    · have := h.keys_lt t ht; simp; omega
  rel i hi hi' := by
    rcases Nat.lt_or_ge i esL.length with hlt | hge
    · rw [List.getElem_append_left hlt, List.getElem_append_left (h.len ▸ hlt)]
      exact (h.rel i hlt (h.len ▸ hlt)).grow (h.young _ (List.getElem_mem hlt))
    · rw [List.getElem_append_right hge, List.getElem_append_right (h.len ▸ hge)]
      simp only [List.length_append] at hi hi'
      have := hrel (i - esL.length) (by omega) (by have := h.len; omega)
      simpa [h.len] using this
  young e he := by
    rw [List.length_append]
    rcases List.mem_append.1 he with he | he
    · exact (h.young e he).mono (by omega)
    · exact hy e he

/-- The environment's views correspond: the same entries of corresponding frames. -/
theorem view_ren {π : Bytes → Bytes → Prop} {keys : List Nat} {esL esR : List Ent}
    (hl : esL.length = esR.length)
    (h : ∀ i (h : i < esL.length) (h' : i < esR.length), ERel π keys esL[i] esR[i])
    {vs : List Seen} (hn : NetOnly vs) : RenL π (viewE esL vs) (viewE esR vs) :=
  viewOf_pointwise (frame_ren hl h).1 (frame_ren hl h).2 hn

/-! ## The environment's steps -/

theorem frame_young {L : Nat} {es : List Ent} (h : ∀ e ∈ es, YoungE L e) : ∀ m ∈ frameE es, Young L m := by
  intro m hm
  obtain ⟨e, he, hn⟩ := List.mem_filterMap.1 hm
  match e, hn with
  | .net _, rfl => exact h _ he

theorem Inv.fresh {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) (s : Nat) :
    Inv keys (esL ++ [.rnd s, .net (freshValue esL.length s)]) (esR ++ [.rnd s, .net (freshValue esR.length s)]) := by
  rw [← h.len]
  refine h.append rfl ?_ ?_
  · intro j hj hj'
    match j, hj with
    | 0, _ => exact (rfl : s = s)
    | 1, _ => exact ren_new h.keys_lt (Nat.le_refl _)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · trivial
    · exact young_fresh (by simp)

theorem Inv.send {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {vs : List Seen}
    (hn : NetOnly vs) {ρ : Recipe} {mL mR : Bytes}
    (hmL : ρ.eval sig (viewE esL vs) = some mL) (hmR : ρ.eval sig (viewE esR vs) = some mR) :
    Ren (πOf keys) mL mR ∧
    Inv keys (esL ++ [.ev (isendInst mL), .st (.In mL)]) (esR ++ [.ev (isendInst mR), .st (.In mR)]) := by
  have hr := ren_eval (keys_renaming h.keysOK) bytes_disjoint noAC (view_ren h.len h.rel hn) ρ
  rw [hmL, hmR] at hr
  refine ⟨hr, h.append rfl ?_ ?_⟩
  · intro j hj hj'
    match j, hj with
    | 0, _ => exact ⟨rfl, rfl, rfl⟩
    | 1, _ => exact hr
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · trivial
    · exact (young_eval bytes_disjoint noAC (fun m hm => frame_young h.young m (viewOf_mem hn hm)) ρ hmL).mono
        (by simp)

theorem Inv.test {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {vs : List Seen}
    (hn : NetOnly vs) (ρ₁ ρ₂ : Recipe) :
    ((ρ₁.eval sig (viewE esL vs)).isSome = true ∧ ρ₁.eval sig (viewE esL vs) = ρ₂.eval sig (viewE esL vs)) ↔
      ((ρ₁.eval sig (viewE esR vs)).isSome = true ∧ ρ₁.eval sig (viewE esR vs) = ρ₂.eval sig (viewE esR vs)) :=
  ren_test (keys_renaming h.keysOK) bytes_disjoint noAC (view_ren h.len h.rel hn) ρ₁ ρ₂

/-- Corresponding traces have frames of the same length. -/
theorem Inv.frame_len {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) :
    (frameE esL).length = (frameE esR).length := (frame_ren h.len h.rel).1

/-! ## Terms and premises of the rules -/

abbrev pr (a b : Bytes) : Bytes := Tamarin.app sig "pair" [a, b]
abbrev se (m k : Bytes) : Bytes := Tamarin.app sig "senc" [m, k]

theorem app_pair (xs : List Bytes) : Tamarin.app sig "pair" xs = nd "pair" xs := by
  unfold Tamarin.app
  simp [sig, Semantics.Signature.merge, Semantics.Signature.pairing, Semantics.Signature.symmetricEncryption, Semantics.RRule.rewrite?]
  rfl

theorem app_senc (xs : List Bytes) : Tamarin.app sig "senc" xs = nd "senc" xs := by
  unfold Tamarin.app
  simp [sig, Semantics.Signature.merge, Semantics.Signature.pairing, Semantics.Signature.symmetricEncryption, Semantics.RRule.rewrite?]
  rfl

theorem pr_inj {a b c d : Bytes} (h : pr a b = pr c d) : a = c ∧ b = d := by
  simp only [pr, app_pair] at h
  have := (Tamarin.node_inj h).2
  simp only [List.cons.injEq] at this
  exact ⟨this.1, this.2.1⟩

theorem kp_inj {a b : Bytes} {t : Nat} (h : pr a b = kp t) : a = fv t ∧ b = fv (t + 1) := pr_inj h

/-- Renaming through `pair` and `senc`. -/
theorem ren_pr {π : Bytes → Bytes → Prop} (hπ : Renaming π) {a a' b b' : Bytes} (ha : Ren π a a') (hb : Ren π b b') :
    Ren π (pr a b) (pr a' b') :=
  ren_app hπ bytes_disjoint noAC _ (RenL.cons ha (RenL.cons hb RenL.nil))

theorem ren_se {π : Bytes → Bytes → Prop} (hπ : Renaming π) {a a' b b' : Bytes} (ha : Ren π a a') (hb : Ren π b b') :
    Ren π (se a b) (se a' b') :=
  ren_app hπ bytes_disjoint noAC _ (RenL.cons ha (RenL.cons hb RenL.nil))

theorem occurs_pr_left (a b : Bytes) : Occurs a (pr a b) := by
  rw [pr, app_pair]; exact .arg (List.mem_cons_self) .here
theorem occurs_pr_right (a b : Bytes) : Occurs b (pr a b) := by
  rw [pr, app_pair]; exact .arg (List.mem_cons_of_mem _ List.mem_cons_self) .here
theorem occurs_se_left (a b : Bytes) : Occurs a (se a b) := by
  rw [se, app_senc]; exact .arg (List.mem_cons_self) .here
theorem occurs_se_right (a b : Bytes) : Occurs b (se a b) := by
  rw [se, app_senc]; exact .arg (List.mem_cons_of_mem _ List.mem_cons_self) .here

theorem young_pr {L : Nat} {a b : Bytes} (ha : Young L a) (hb : Young L b) : Young L (pr a b) :=
  young_app bytes_disjoint noAC _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)
theorem young_se {L : Nat} {a b : Bytes} (ha : Young L a) (hb : Young L b) : Young L (se a b) :=
  young_app bytes_disjoint noAC _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-- In a key renaming, a setup's keys are swapped. -/
theorem π_kp {keys : List Nat} {t : Nat} (ht : t ∈ keys) : πOf keys (fv t) (fv (t + 1)) := ⟨t, ht, .inl ⟨rfl, rfl⟩⟩

section Checks

variable {es : List Ent}

theorem sk_checks_left {σ : left.Setup_Shared_Key.Vars} {hs : List Nat} :
    left.Setup_Shared_Key.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, -⟩; simpa [left.Setup_Shared_Key] using hl
  · rintro rfl; simp [left.Setup_Shared_Key, checkOK]
theorem sk_checks_right {σ : right.Setup_Shared_Key.Vars} {hs : List Nat} :
    right.Setup_Shared_Key.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, -⟩; simpa [right.Setup_Shared_Key] using hl
  · rintro rfl; simp [right.Setup_Shared_Key, checkOK]
theorem rs_checks_left {σ : left.Reader_Start.Vars} {hs : List Nat} :
    left.Reader_Start.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, -⟩; simpa [left.Reader_Start] using hl
  · rintro rfl; simp [left.Reader_Start, checkOK]
theorem rs_checks_right {σ : right.Reader_Start.Vars} {hs : List Nat} :
    right.Reader_Start.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, -⟩; simpa [right.Reader_Start] using hl
  · rintro rfl; simp [right.Reader_Start, checkOK]

theorem rf_checks_left {σ : left.Reader_Finish.Vars} {hs : List Nat} :
    left.Reader_Finish.checksAt σ hs es ↔ ∃ h1 h2 h3, hs = [h1, h2, h3] ∧
      es[h1]? = some (.st (.user (.Reader_Sent σ.nr))) ∧ es[h2]? = some (.st (.user (.Reader (pr σ.k σ.k2)))) ∧
      es[h3]? = some (.st (.In (se (pr σ.nr σ.hnt) σ.k))) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h1, h2, h3], _ =>
      simp only [left.Reader_Finish, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h1, h2, h3, rfl, st_of_bind hc.1, st_of_bind hc.2.1, st_of_bind hc.2.2⟩
  · rintro ⟨h1, h2, h3, rfl, ha, hb, hc⟩
    refine ⟨rfl, ?_⟩
    simp [left.Reader_Finish, checkOK, ha, hb, hc, Entry.st?, Prem.fact]
    all_goals ((try constructor) <;> rfl)

theorem rf_checks_right {σ : right.Reader_Finish.Vars} {hs : List Nat} :
    right.Reader_Finish.checksAt σ hs es ↔ ∃ h1 h2 h3, hs = [h1, h2, h3] ∧
      es[h1]? = some (.st (.user (.Reader_Sent σ.nr))) ∧ es[h2]? = some (.st (.user (.Reader (pr σ.k2 σ.k)))) ∧
      es[h3]? = some (.st (.In (se (pr σ.nr σ.hnt) σ.k))) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h1, h2, h3], _ =>
      simp only [right.Reader_Finish, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h1, h2, h3, rfl, st_of_bind hc.1, st_of_bind hc.2.1, st_of_bind hc.2.2⟩
  · rintro ⟨h1, h2, h3, rfl, ha, hb, hc⟩
    refine ⟨rfl, ?_⟩
    simp [right.Reader_Finish, checkOK, ha, hb, hc, Entry.st?, Prem.fact]
    all_goals ((try constructor) <;> rfl)

theorem ts_checks_left {σ : left.Tag_Start.Vars} {hs : List Nat} :
    left.Tag_Start.checksAt σ hs es ↔ ∃ h1 h2, hs = [h1, h2] ∧
      es[h1]? = some (.st (.user (.Tag (pr σ.k1 σ.k2)))) ∧ es[h2]? = some (.st (.In σ.nr)) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h1, h2], _ =>
      simp only [left.Tag_Start, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h1, h2, rfl, st_of_bind hc.1, st_of_bind hc.2⟩
  · rintro ⟨h1, h2, rfl, ha, hb⟩
    refine ⟨rfl, ?_⟩
    simp [left.Tag_Start, checkOK, ha, hb, Entry.st?, Prem.fact]
    all_goals ((try constructor) <;> rfl)

theorem ts_checks_right {σ : right.Tag_Start.Vars} {hs : List Nat} :
    right.Tag_Start.checksAt σ hs es ↔ ∃ h1 h2, hs = [h1, h2] ∧
      es[h1]? = some (.st (.user (.Tag (pr σ.k1 σ.k2)))) ∧ es[h2]? = some (.st (.In σ.nr)) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h1, h2], _ =>
      simp only [right.Tag_Start, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h1, h2, rfl, st_of_bind hc.1, st_of_bind hc.2⟩
  · rintro ⟨h1, h2, rfl, ha, hb⟩
    refine ⟨rfl, ?_⟩
    simp [right.Tag_Start, checkOK, ha, hb, Entry.st?, Prem.fact]
    all_goals ((try constructor) <;> rfl)

theorem tf_checks_left {σ : left.Tag_Finish.Vars} {hs : List Nat} :
    left.Tag_Finish.checksAt σ hs es ↔ ∃ h1 h2, hs = [h1, h2] ∧
      es[h1]? = some (.st (.user (.Trun σ.k σ.nr σ.nt))) ∧ es[h2]? = some (.st (.In (se (pr σ.nt σ.nr) σ.k))) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h1, h2], _ =>
      simp only [left.Tag_Finish, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h1, h2, rfl, st_of_bind hc.1, st_of_bind hc.2⟩
  · rintro ⟨h1, h2, rfl, ha, hb⟩
    refine ⟨rfl, ?_⟩
    simp [left.Tag_Finish, checkOK, ha, hb, Entry.st?, Prem.fact]
    all_goals ((try constructor) <;> rfl)

theorem tf_checks_right {σ : right.Tag_Finish.Vars} {hs : List Nat} :
    right.Tag_Finish.checksAt σ hs es ↔ ∃ h1 h2, hs = [h1, h2] ∧
      es[h1]? = some (.st (.user (.Trun σ.k σ.nr σ.nt))) ∧ es[h2]? = some (.st (.In (se (pr σ.nt σ.nr) σ.k))) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h1, h2], _ =>
      simp only [right.Tag_Finish, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h1, h2, rfl, st_of_bind hc.1, st_of_bind hc.2⟩
  · rintro ⟨h1, h2, rfl, ha, hb⟩
    refine ⟨rfl, ?_⟩
    simp [right.Tag_Finish, checkOK, ha, hb, Entry.st?, Prem.fact]
    all_goals ((try constructor) <;> rfl)

end Checks

/-! ## Rule steps on both sides -/

/-- The entries of corresponding rule steps correspond. -/
theorem erel_okEntries {π : Bytes → Bytes → Prop} {keys : List Nat} {k : Nat} {iL iR : RuleInstance Action}
    {cL cR : List Fact} {oL oR : List Bytes}
    (hi : iL.rule = iR.rule ∧ iL.linear = iR.linear ∧ iL.persistent = iR.persistent)
    (hc : cL.length = cR.length) (hcr : ∀ j (h : j < cL.length) (h' : j < cR.length), FRel π keys cL[j] cR[j])
    (ho : RenL π oL oR) :
    ∀ j (h : j < (okEntries k iL cL oL).length) (h' : j < (okEntries k iR cR oR).length),
      ERel π keys (okEntries k iL cL oL)[j] (okEntries k iR cR oR)[j] := by
  intro j h h'
  have e1 := okEntries_getElem? (k := k) (inst := iL) (concs := cL) (outs := oL) j
  have e2 := okEntries_getElem? (k := k) (inst := iR) (concs := cR) (outs := oR) j
  rw [List.getElem?_eq_getElem h] at e1
  rw [List.getElem?_eq_getElem h'] at e2
  generalize (okEntries k iL cL oL)[j] = x at e1
  generalize (okEntries k iR cR oR)[j] = y at e2
  by_cases h1 : j < k
  · simp only [if_pos h1, Option.some.injEq] at e1 e2; subst e1 e2; rfl
  by_cases h2 : j = k
  · simp only [if_neg h1, if_pos h2, Option.some.injEq] at e1 e2; subst e1 e2; exact hi
  by_cases h3 : j < k + 1 + cL.length
  · have h3' : j < k + 1 + cR.length := hc ▸ h3
    simp only [if_neg h1, if_neg h2, if_pos h3, if_pos h3'] at e1 e2
    rw [List.getElem?_eq_getElem (by omega)] at e1
    rw [List.getElem?_eq_getElem (by omega)] at e2
    simp only [Option.map_some, Option.some.injEq] at e1 e2
    subst e1 e2
    exact hcr _ _ _
  · have h3' : ¬ j < k + 1 + cR.length := hc ▸ h3
    obtain ⟨hol, hor⟩ := ho
    simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h3'] at e1 e2
    rw [← hc] at e2
    have hlo : j - (k + 1 + cL.length) < oL.length := by
      cases hh : oL[j - (k + 1 + cL.length)]? with
      | none => rw [hh] at e1; cases e1
      | some _ => exact (List.getElem?_eq_some_iff.1 hh).1
    rw [List.getElem?_eq_getElem hlo] at e1
    rw [List.getElem?_eq_getElem (hol ▸ hlo)] at e2
    simp only [Option.map_some, Option.some.injEq] at e1 e2
    subst e1 e2
    exact hor _ hlo _

/-- The values of a rule step's entries are young. -/
theorem young_okEntries {L : Nat} {k : Nat} {i : RuleInstance Action} {cs : List Fact} {os : List Bytes}
    (hc : ∀ f ∈ cs, ∀ v ∈ f.vals, Young L v) (ho : ∀ m ∈ os, Young L m) :
    ∀ e ∈ okEntries k i cs os, YoungE L e := by
  intro e he
  simp only [okEntries, List.mem_append, List.mem_replicate, List.mem_singleton, List.mem_map] at he
  rcases he with ((⟨-, rfl⟩ | rfl) | ⟨f, hf, rfl⟩) | ⟨m, hm, rfl⟩
  · trivial
  · trivial
  · exact hc f hf
  · exact ho m hm

theorem Inv.append_ok {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {k : Nat}
    {iL iR : RuleInstance Action} {cL cR : List Fact} {oL oR : List Bytes}
    (hi : iL.rule = iR.rule ∧ iL.linear = iR.linear ∧ iL.persistent = iR.persistent)
    (hc : cL.length = cR.length) (hcr : ∀ j (h : j < cL.length) (h' : j < cR.length), FRel (πOf keys) keys cL[j] cR[j])
    (ho : RenL (πOf keys) oL oR)
    (hyc : ∀ f ∈ cL, ∀ v ∈ f.vals, Young (esL.length + k) v) (hyo : ∀ m ∈ oL, Young (esL.length + k) m) :
    Inv keys (esL ++ okEntries k iL cL oL) (esR ++ okEntries k iR cR oR) := by
  refine h.append (by simp [okEntries_length, hc, ho.1]) (erel_okEntries hi hc hcr ho) ?_
  intro e he
  exact (young_okEntries hyc hyo e he).mono (by simp [okEntries_length]; omega)

/-- A setup's step. -/
theorem Inv.setup_ok {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {k : Nat} (hk : 2 ≤ k)
    {iL iR : RuleInstance Action} {cL cR : List Fact} {oL oR : List Bytes}
    (hi : iL.rule = iR.rule ∧ iL.linear = iR.linear ∧ iL.persistent = iR.persistent)
    (hc : cL.length = cR.length)
    (hcr : ∀ j (h : j < cL.length) (h' : j < cR.length),
      FRel (πOf (esL.length :: keys)) (esL.length :: keys) cL[j] cR[j])
    (ho : RenL (πOf (esL.length :: keys)) oL oR)
    (hyc : ∀ f ∈ cL, ∀ v ∈ f.vals, Young (esL.length + k) v) (hyo : ∀ m ∈ oL, Young (esL.length + k) m) :
    Inv (esL.length :: keys) (esL ++ okEntries k iL cL oL) (esR ++ okEntries k iR cR oR) := by
  refine h.setup (by simp [okEntries_length, hc, ho.1]) (by simp [okEntries_length]; omega)
    (erel_okEntries hi hc hcr ho) ?_
  intro e he
  exact (young_okEntries hyc hyo e he).mono (by simp [okEntries_length]; omega)

/-! ## Inversions -/

section Inversions

variable {π : Bytes → Bytes → Prop} {keys : List Nat} {e : Ent}

theorem inv_In {m : Bytes} (h : ERel π keys (.st (.In m)) e) : ∃ m', e = .st (.In m') ∧ Ren π m m' := by
  match e, h with
  | .st (.In m'), h => exact ⟨m', rfl, h⟩
theorem inv_In' {m' : Bytes} (h : ERel π keys e (.st (.In m'))) : ∃ m, e = .st (.In m) ∧ Ren π m m' := by
  match e, h with
  | .st (.In m), h => exact ⟨m, rfl, h⟩
theorem inv_RS {n : Bytes} (h : ERel π keys (.st (.user (.Reader_Sent n))) e) :
    ∃ n', e = .st (.user (.Reader_Sent n')) ∧ Ren π n n' := by
  match e, h with
  | .st (.user (.Reader_Sent n')), h => exact ⟨n', rfl, h⟩
theorem inv_RS' {n' : Bytes} (h : ERel π keys e (.st (.user (.Reader_Sent n')))) :
    ∃ n, e = .st (.user (.Reader_Sent n)) ∧ Ren π n n' := by
  match e, h with
  | .st (.user (.Reader_Sent n)), h => exact ⟨n, rfl, h⟩
theorem inv_Reader {x : Bytes} (h : ERel π keys (.st (.user (.Reader x))) e) :
    e = .st (.user (.Reader x)) ∧ ∃ t ∈ keys, x = kp t := by
  match e, h with
  | .st (.user (.Reader _)), ⟨rfl, h⟩ => exact ⟨rfl, h⟩
theorem inv_Reader' {x : Bytes} (h : ERel π keys e (.st (.user (.Reader x)))) :
    e = .st (.user (.Reader x)) ∧ ∃ t ∈ keys, x = kp t := by
  match e, h with
  | .st (.user (.Reader _)), ⟨rfl, h⟩ => exact ⟨rfl, h⟩
theorem inv_Tag {x : Bytes} (h : ERel π keys (.st (.user (.Tag x))) e) :
    e = .st (.user (.Tag x)) ∧ ∃ t ∈ keys, x = kp t := by
  match e, h with
  | .st (.user (.Tag _)), ⟨rfl, h⟩ => exact ⟨rfl, h⟩
theorem inv_Tag' {x : Bytes} (h : ERel π keys e (.st (.user (.Tag x)))) :
    e = .st (.user (.Tag x)) ∧ ∃ t ∈ keys, x = kp t := by
  match e, h with
  | .st (.user (.Tag _)), ⟨rfl, h⟩ => exact ⟨rfl, h⟩
theorem inv_Trun {a b c : Bytes} (h : ERel π keys (.st (.user (.Trun a b c))) e) :
    ∃ a' b' c', e = .st (.user (.Trun a' b' c')) ∧ Ren π a a' ∧ Ren π b b' ∧ Ren π c c' := by
  match e, h with
  | .st (.user (.Trun a' b' c')), h => exact ⟨a', b', c', rfl, h⟩
theorem inv_Trun' {a' b' c' : Bytes} (h : ERel π keys e (.st (.user (.Trun a' b' c')))) :
    ∃ a b c, e = .st (.user (.Trun a b c)) ∧ Ren π a a' ∧ Ren π b b' ∧ Ren π c c' := by
  match e, h with
  | .st (.user (.Trun a b c)), h => exact ⟨a, b, c, rfl, h⟩

end Inversions

/-- The value of an entry is young. -/
theorem young_at {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {i : Nat} {e : Ent}
    (he : esL[i]? = some e) : YoungE esL.length e :=
  h.young e (List.mem_of_getElem? he)

theorem young_sub {L : Nat} {a b : Bytes} (hb : Young L b) (h : Occurs a b) : Young L a := young_of_occurs hb h

/-! ## The left side's rule steps, matched on the right -/

theorem step_sk {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : left.Setup_Shared_Key.Vars}
    {hs : List Nat} (hc : left.Setup_Shared_Key.checksAt σ hs esL) :
    ∃ σ' : right.Setup_Shared_Key.Vars, right.Setup_Shared_Key.wf σ' ∧ right.Setup_Shared_Key.checksAt σ' hs esR ∧
      TrInv (esL ++ left.Setup_Shared_Key.okAt σ hs esL.length) (esR ++ right.Setup_Shared_Key.okAt σ' hs esR.length) := by
  obtain rfl := sk_checks_left.1 hc
  refine ⟨⟨⟩, trivial, sk_checks_right.2 rfl, esL.length :: keys, ?_⟩
  unfold Rule.okAt
  rw [← h.len]
  have hcL : left.Setup_Shared_Key.concs σ (freshVec esL.length left.Setup_Shared_Key.nFresh) =
      [.Reader (kp esL.length), .Tag (kp esL.length)] := by
    simp [left.Setup_Shared_Key, freshVec_get, kp, Tamarin.tuple]
  have hcR : right.Setup_Shared_Key.concs ⟨⟩ (freshVec esL.length right.Setup_Shared_Key.nFresh) =
      [.Reader (kp esL.length), .Tag (kp esL.length)] := by
    simp [right.Setup_Shared_Key, freshVec_get, kp, Tamarin.tuple]
  have hoL : left.Setup_Shared_Key.outs σ (freshVec esL.length left.Setup_Shared_Key.nFresh) = [] := rfl
  have hoR : right.Setup_Shared_Key.outs ⟨⟩ (freshVec esL.length right.Setup_Shared_Key.nFresh) = [] := rfl
  rw [hcL, hcR, hoL, hoR]
  have hkp : FRel (πOf (esL.length :: keys)) (esL.length :: keys) (.Reader (kp esL.length)) (.Reader (kp esL.length)) :=
    ⟨rfl, _, List.mem_cons_self, rfl⟩
  have hkp' : FRel (πOf (esL.length :: keys)) (esL.length :: keys) (.Tag (kp esL.length)) (.Tag (kp esL.length)) :=
    ⟨rfl, _, List.mem_cons_self, rfl⟩
  have hy : Young (esL.length + left.Setup_Shared_Key.nFresh) (kp esL.length) :=
    young_pr (young_fresh (by simp [left.Setup_Shared_Key])) (young_fresh (by simp [left.Setup_Shared_Key]))
  refine h.setup_ok (by simp [left.Setup_Shared_Key]) ?_ rfl ?_ RenL.nil ?_ (by simp)
  · simp [Rule.instAt, mkInstance, left.Setup_Shared_Key, right.Setup_Shared_Key]
  · intro j hj _
    match j, hj with
    | 0, _ => exact hkp
    | 1, _ => exact hkp'
  · intro f hf v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp [Fact.vals] at hv <;> subst hv <;> exact hy

theorem step_rs {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : left.Reader_Start.Vars}
    {hs : List Nat} (hc : left.Reader_Start.checksAt σ hs esL) :
    ∃ σ' : right.Reader_Start.Vars, right.Reader_Start.wf σ' ∧ right.Reader_Start.checksAt σ' hs esR ∧
      TrInv (esL ++ left.Reader_Start.okAt σ hs esL.length) (esR ++ right.Reader_Start.okAt σ' hs esR.length) := by
  obtain rfl := rs_checks_left.1 hc
  refine ⟨⟨⟩, trivial, rs_checks_right.2 rfl, keys, ?_⟩
  unfold Rule.okAt
  rw [← h.len]
  have hcL : left.Reader_Start.concs σ (freshVec esL.length left.Reader_Start.nFresh) = [.Reader_Sent (fv esL.length)] := by
    simp [left.Reader_Start, freshVec_get]
  have hcR : right.Reader_Start.concs ⟨⟩ (freshVec esL.length right.Reader_Start.nFresh) = [.Reader_Sent (fv esL.length)] := by
    simp [right.Reader_Start, freshVec_get]
  have hoL : left.Reader_Start.outs σ (freshVec esL.length left.Reader_Start.nFresh) = [fv esL.length] := by
    simp [left.Reader_Start, freshVec_get]
  have hoR : right.Reader_Start.outs ⟨⟩ (freshVec esL.length right.Reader_Start.nFresh) = [fv esL.length] := by
    simp [right.Reader_Start, freshVec_get]
  rw [hcL, hcR, hoL, hoR]
  have hr : Ren (πOf keys) (fv esL.length) (fv esL.length) := ren_new h.keys_lt (Nat.le_refl _)
  have hy : Young (esL.length + left.Reader_Start.nFresh) (fv esL.length) := young_fresh (by simp [left.Reader_Start])
  refine h.append_ok ?_ rfl ?_ (RenL.cons hr RenL.nil) ?_ ?_
  · simp [Rule.instAt, mkInstance, left.Reader_Start, right.Reader_Start]
  · intro j hj _
    match j, hj with
    | 0, _ => exact hr
  · intro f hf v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; simp [Fact.vals] at hv; subst hv; exact hy
  · intro m hm; simp at hm; subst hm; exact hy

theorem step_rf {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : left.Reader_Finish.Vars}
    {hs : List Nat} (hwf : left.Reader_Finish.wf σ) (hc : left.Reader_Finish.checksAt σ hs esL) :
    ∃ σ' : right.Reader_Finish.Vars, right.Reader_Finish.wf σ' ∧ right.Reader_Finish.checksAt σ' hs esR ∧
      TrInv (esL ++ left.Reader_Finish.okAt σ hs esL.length) (esR ++ right.Reader_Finish.okAt σ' hs esR.length) := by
  have hπ := keys_renaming h.keysOK
  obtain ⟨h1, h2, h3, rfl, e1, e2, e3⟩ := rf_checks_left.1 hc
  obtain ⟨x1, ex1, r1⟩ := erel_getElem? h.len h.rel e1
  obtain ⟨x2, ex2, r2⟩ := erel_getElem? h.len h.rel e2
  obtain ⟨x3, ex3, r3⟩ := erel_getElem? h.len h.rel e3
  obtain ⟨nr', rfl, rn⟩ := inv_RS r1
  obtain ⟨rfl, t, ht, hx⟩ := inv_Reader r2
  obtain ⟨m', rfl, rm⟩ := inv_In r3
  obtain ⟨hk, hk2⟩ := kp_inj hx
  obtain ⟨hnt', rh⟩ := ren_exists hπ keys_closed σ.hnt
  have rk : Ren (πOf keys) σ.k σ.k2 := by rw [hk, hk2]; exact .ren (π_kp ht)
  have em : m' = se (pr nr' hnt') σ.k2 := rm.functional hπ bytes_disjoint (ren_se hπ (ren_pr hπ rn rh) rk)
  subst em
  refine ⟨{ nr := nr', k2 := σ.k, k := σ.k2, hnt := hnt' },
    ⟨rn.isFresh hπ bytes_disjoint hwf.1, hwf.2.1, hwf.2.2.1, rh.isNormal hπ bytes_disjoint noAC keys_closed hwf.2.2.2⟩,
    rf_checks_right.2 ⟨h1, h2, h3, rfl, ex1, ex2, ex3⟩, keys, ?_⟩
  unfold Rule.okAt
  rw [← h.len]
  -- Youth of the values the step uses.
  have y2 : Young esL.length (pr σ.k σ.k2) := by
    have := young_at h e2; exact this _ (by simp [Fact.vals])
  have y1 : Young esL.length σ.nr := by
    have := young_at h e1; exact this _ (by simp [Fact.vals])
  have y3 : Young esL.length (se (pr σ.nr σ.hnt) σ.k) := young_at h e3
  have yk := young_sub y2 (occurs_pr_left _ _)
  have yh := young_sub y3 ((occurs_pr_right _ _).trans (occurs_se_left _ _))
  refine h.append_ok ?_ rfl ?_ (RenL.cons (ren_se hπ (ren_pr hπ rh rn) rk) RenL.nil) ?_ ?_
  · simp [Rule.instAt, mkInstance, left.Reader_Finish, right.Reader_Finish, Prem.isLinear]
  · intro j hj _
    match j, hj with
    | 0, _ => exact ⟨rk, rn, rh⟩
  · intro f hf v hv
    simp [left.Reader_Finish] at hf
    subst hf
    simp [Fact.vals] at hv
    rcases hv with rfl | rfl | rfl
    · exact yk.mono (by simp)
    · exact y1.mono (by simp)
    · exact yh.mono (by simp)
  · intro m hm
    simp [left.Reader_Finish, left.Reader_Finish.r_out] at hm
    subst hm
    exact (young_se (young_pr yh y1) yk).mono (by simp)

theorem step_ts {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : left.Tag_Start.Vars}
    {hs : List Nat} (hwf : left.Tag_Start.wf σ) (hc : left.Tag_Start.checksAt σ hs esL) :
    ∃ σ' : right.Tag_Start.Vars, right.Tag_Start.wf σ' ∧ right.Tag_Start.checksAt σ' hs esR ∧
      TrInv (esL ++ left.Tag_Start.okAt σ hs esL.length) (esR ++ right.Tag_Start.okAt σ' hs esR.length) := by
  have hπ := keys_renaming h.keysOK
  obtain ⟨h1, h2, rfl, e1, e2⟩ := ts_checks_left.1 hc
  obtain ⟨x1, ex1, r1⟩ := erel_getElem? h.len h.rel e1
  obtain ⟨x2, ex2, r2⟩ := erel_getElem? h.len h.rel e2
  obtain ⟨rfl, t, ht, hx⟩ := inv_Tag r1
  obtain ⟨nr', rfl, rn⟩ := inv_In r2
  obtain ⟨hk1, hk2⟩ := kp_inj hx
  have rk : Ren (πOf keys) σ.k1 σ.k2 := by rw [hk1, hk2]; exact .ren (π_kp ht)
  refine ⟨{ k1 := σ.k1, k2 := σ.k2, nr := nr' }, ⟨hwf.1, hwf.2.1, rn.isFresh hπ bytes_disjoint hwf.2.2⟩,
    ts_checks_right.2 ⟨h1, h2, rfl, ex1, ex2⟩, keys, ?_⟩
  unfold Rule.okAt
  rw [← h.len]
  have rt : Ren (πOf keys) (fv esL.length) (fv esL.length) := ren_new h.keys_lt (Nat.le_refl _)
  have y1 : Young esL.length (pr σ.k1 σ.k2) := by
    have := young_at h e1; exact this _ (by simp [Fact.vals])
  have yn : Young esL.length σ.nr := young_at h e2
  have yk := young_sub y1 (occurs_pr_left _ _)
  have yt : Young (esL.length + left.Tag_Start.nFresh) (fv esL.length) := young_fresh (by simp [left.Tag_Start])
  have hcL : left.Tag_Start.concs σ (freshVec esL.length left.Tag_Start.nFresh) = [.Trun σ.k1 σ.nr (fv esL.length)] := by
    simp [left.Tag_Start, freshVec_get]
  have hcR : right.Tag_Start.concs { k1 := σ.k1, k2 := σ.k2, nr := nr' } (freshVec esL.length right.Tag_Start.nFresh) =
      [.Trun σ.k2 nr' (fv esL.length)] := by
    simp [right.Tag_Start, freshVec_get]
  have hoL : left.Tag_Start.outs σ (freshVec esL.length left.Tag_Start.nFresh) = [se (pr σ.nr (fv esL.length)) σ.k1] := by
    simp [left.Tag_Start, left.Tag_Start.t_msg, freshVec_get, Tamarin.tuple]
  have hoR : right.Tag_Start.outs { k1 := σ.k1, k2 := σ.k2, nr := nr' } (freshVec esL.length right.Tag_Start.nFresh) =
      [se (pr nr' (fv esL.length)) σ.k2] := by
    simp [right.Tag_Start, right.Tag_Start.t_msg, freshVec_get, Tamarin.tuple]
  rw [hcL, hcR, hoL, hoR]
  refine h.append_ok ?_ rfl ?_ (RenL.cons (ren_se hπ (ren_pr hπ rn rt) rk) RenL.nil) ?_ ?_
  · simp [Rule.instAt, mkInstance, left.Tag_Start, right.Tag_Start, Prem.isLinear]
  · intro j hj _
    match j, hj with
    | 0, _ => exact ⟨rk, rn, rt⟩
  · intro f hf v hv
    simp at hf
    subst hf
    simp [Fact.vals] at hv
    rcases hv with rfl | rfl | rfl
    · exact yk.mono (by simp)
    · exact yn.mono (by simp)
    · exact yt
  · intro m hm
    simp at hm
    subst hm
    exact young_se (young_pr (yn.mono (by simp)) yt) (yk.mono (by simp))

theorem step_tf {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : left.Tag_Finish.Vars}
    {hs : List Nat} (hwf : left.Tag_Finish.wf σ) (hc : left.Tag_Finish.checksAt σ hs esL) :
    ∃ σ' : right.Tag_Finish.Vars, right.Tag_Finish.wf σ' ∧ right.Tag_Finish.checksAt σ' hs esR ∧
      TrInv (esL ++ left.Tag_Finish.okAt σ hs esL.length) (esR ++ right.Tag_Finish.okAt σ' hs esR.length) := by
  have hπ := keys_renaming h.keysOK
  obtain ⟨h1, h2, rfl, e1, e2⟩ := tf_checks_left.1 hc
  obtain ⟨x1, ex1, r1⟩ := erel_getElem? h.len h.rel e1
  obtain ⟨x2, ex2, r2⟩ := erel_getElem? h.len h.rel e2
  obtain ⟨k', nr', nt', rfl, rk, rn, rt⟩ := inv_Trun r1
  obtain ⟨m', rfl, rm⟩ := inv_In r2
  have em : m' = se (pr nt' nr') k' := rm.functional hπ bytes_disjoint (ren_se hπ (ren_pr hπ rt rn) rk)
  subst em
  refine ⟨{ k := k', nr := nr', nt := nt' },
    ⟨rk.isFresh hπ bytes_disjoint hwf.1, rn.isFresh hπ bytes_disjoint hwf.2.1, rt.isFresh hπ bytes_disjoint hwf.2.2⟩,
    tf_checks_right.2 ⟨h1, h2, rfl, ex1, ex2⟩, keys, ?_⟩
  unfold Rule.okAt
  rw [← h.len]
  have y1 : ∀ v ∈ (Fact.Trun σ.k σ.nr σ.nt).vals, Young esL.length v := young_at h e1
  refine h.append_ok ?_ rfl ?_ RenL.nil ?_ (by simp [left.Tag_Finish])
  · simp [Rule.instAt, mkInstance, left.Tag_Finish, right.Tag_Finish, Prem.isLinear]
  · intro j hj _
    match j, hj with
    | 0, _ => exact ⟨rk, rn, rt⟩
  · intro f hf v hv
    simp [left.Tag_Finish] at hf
    subst hf
    exact (y1 v (by simpa [Fact.vals] using hv)).mono (by simp)

/-! ## The right side's rule steps, matched on the left -/

theorem step_sk' {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : right.Setup_Shared_Key.Vars}
    {hs : List Nat} (hc : right.Setup_Shared_Key.checksAt σ hs esR) :
    ∃ σ' : left.Setup_Shared_Key.Vars, left.Setup_Shared_Key.wf σ' ∧ left.Setup_Shared_Key.checksAt σ' hs esL ∧
      TrInv (esL ++ left.Setup_Shared_Key.okAt σ' hs esL.length) (esR ++ right.Setup_Shared_Key.okAt σ hs esR.length) := by
  obtain rfl := sk_checks_right.1 hc
  obtain ⟨σ', -, hc', hI⟩ := step_sk h (σ := ⟨⟩) (sk_checks_left.2 rfl)
  exact ⟨⟨⟩, trivial, sk_checks_left.2 rfl, hI⟩

theorem step_rs' {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : right.Reader_Start.Vars}
    {hs : List Nat} (hc : right.Reader_Start.checksAt σ hs esR) :
    ∃ σ' : left.Reader_Start.Vars, left.Reader_Start.wf σ' ∧ left.Reader_Start.checksAt σ' hs esL ∧
      TrInv (esL ++ left.Reader_Start.okAt σ' hs esL.length) (esR ++ right.Reader_Start.okAt σ hs esR.length) := by
  obtain rfl := rs_checks_right.1 hc
  obtain ⟨σ', -, hc', hI⟩ := step_rs h (σ := ⟨⟩) (rs_checks_left.2 rfl)
  exact ⟨⟨⟩, trivial, rs_checks_left.2 rfl, hI⟩

theorem step_rf' {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : right.Reader_Finish.Vars}
    {hs : List Nat} (hwf : right.Reader_Finish.wf σ) (hc : right.Reader_Finish.checksAt σ hs esR) :
    ∃ σ' : left.Reader_Finish.Vars, left.Reader_Finish.wf σ' ∧ left.Reader_Finish.checksAt σ' hs esL ∧
      TrInv (esL ++ left.Reader_Finish.okAt σ' hs esL.length) (esR ++ right.Reader_Finish.okAt σ hs esR.length) := by
  have hπ := keys_renaming h.keysOK
  obtain ⟨h1, h2, h3, rfl, e1, e2, e3⟩ := rf_checks_right.1 hc
  obtain ⟨x1, ex1, r1⟩ := erel_getElem?' h.len h.rel e1
  obtain ⟨x2, ex2, r2⟩ := erel_getElem?' h.len h.rel e2
  obtain ⟨x3, ex3, r3⟩ := erel_getElem?' h.len h.rel e3
  obtain ⟨nr, rfl, rn⟩ := inv_RS' r1
  obtain ⟨rfl, t, ht, hx⟩ := inv_Reader' r2
  obtain ⟨m, rfl, rm⟩ := inv_In' r3
  obtain ⟨hk2, hk⟩ := kp_inj hx
  obtain ⟨hnt, rh'⟩ := ren_exists hπ keys_closed σ.hnt
  have rh := rh'.symm keys_symm
  have rk : Ren (πOf keys) σ.k2 σ.k := by rw [hk, hk2]; exact .ren (π_kp ht)
  have em : m = se (pr nr hnt) σ.k2 := rm.injective hπ bytes_disjoint (ren_se hπ (ren_pr hπ rn rh) rk)
  subst em
  refine ⟨{ nr := nr, k := σ.k2, k2 := σ.k, hnt := hnt },
    ⟨(rn.symm keys_symm).isFresh hπ bytes_disjoint hwf.1, hwf.2.1, hwf.2.2.1, rh'.isNormal hπ bytes_disjoint noAC keys_closed hwf.2.2.2⟩,
    rf_checks_left.2 ⟨h1, h2, h3, rfl, ex1, ex2, ex3⟩, keys, ?_⟩
  unfold Rule.okAt
  rw [← h.len]
  have y2 : Young esL.length (pr σ.k2 σ.k) := by
    have := young_at h ex2; exact this _ (by simp [Fact.vals])
  have y1 : Young esL.length nr := by
    have := young_at h ex1; exact this _ (by simp [Fact.vals])
  have y3 : Young esL.length (se (pr nr hnt) σ.k2) := young_at h ex3
  have yk := young_sub y2 (occurs_pr_left _ _)
  have yh := young_sub y3 ((occurs_pr_right _ _).trans (occurs_se_left _ _))
  refine h.append_ok ?_ rfl ?_ (RenL.cons (ren_se hπ (ren_pr hπ rh rn) rk) RenL.nil) ?_ ?_
  · simp [Rule.instAt, mkInstance, left.Reader_Finish, right.Reader_Finish, Prem.isLinear]
  · intro j hj _
    match j, hj with
    | 0, _ => exact ⟨rk, rn, rh⟩
  · intro f hf v hv
    simp [left.Reader_Finish] at hf
    subst hf
    simp [Fact.vals] at hv
    rcases hv with rfl | rfl | rfl
    · exact yk.mono (by simp)
    · exact y1.mono (by simp)
    · exact yh.mono (by simp)
  · intro m hm
    simp [left.Reader_Finish, left.Reader_Finish.r_out] at hm
    subst hm
    exact (young_se (young_pr yh y1) yk).mono (by simp)

theorem step_ts' {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : right.Tag_Start.Vars}
    {hs : List Nat} (hwf : right.Tag_Start.wf σ) (hc : right.Tag_Start.checksAt σ hs esR) :
    ∃ σ' : left.Tag_Start.Vars, left.Tag_Start.wf σ' ∧ left.Tag_Start.checksAt σ' hs esL ∧
      TrInv (esL ++ left.Tag_Start.okAt σ' hs esL.length) (esR ++ right.Tag_Start.okAt σ hs esR.length) := by
  have hπ := keys_renaming h.keysOK
  obtain ⟨h1, h2, rfl, e1, e2⟩ := ts_checks_right.1 hc
  obtain ⟨x1, ex1, r1⟩ := erel_getElem?' h.len h.rel e1
  obtain ⟨x2, ex2, r2⟩ := erel_getElem?' h.len h.rel e2
  obtain ⟨rfl, t, ht, hx⟩ := inv_Tag' r1
  obtain ⟨nr, rfl, rn⟩ := inv_In' r2
  obtain ⟨hk1, hk2⟩ := kp_inj hx
  have rk : Ren (πOf keys) σ.k1 σ.k2 := by rw [hk1, hk2]; exact .ren (π_kp ht)
  refine ⟨{ k1 := σ.k1, k2 := σ.k2, nr := nr }, ⟨hwf.1, hwf.2.1, (rn.symm keys_symm).isFresh hπ bytes_disjoint hwf.2.2⟩,
    ts_checks_left.2 ⟨h1, h2, rfl, ex1, ex2⟩, keys, ?_⟩
  unfold Rule.okAt
  rw [← h.len]
  have rt : Ren (πOf keys) (fv esL.length) (fv esL.length) := ren_new h.keys_lt (Nat.le_refl _)
  have y1 : Young esL.length (pr σ.k1 σ.k2) := by
    have := young_at h ex1; exact this _ (by simp [Fact.vals])
  have yn : Young esL.length nr := young_at h ex2
  have yk := young_sub y1 (occurs_pr_left _ _)
  have yt : Young (esL.length + left.Tag_Start.nFresh) (fv esL.length) := young_fresh (by simp [left.Tag_Start])
  have hcL : left.Tag_Start.concs { k1 := σ.k1, k2 := σ.k2, nr := nr } (freshVec esL.length left.Tag_Start.nFresh) =
      [.Trun σ.k1 nr (fv esL.length)] := by
    simp [left.Tag_Start, freshVec_get]
  have hcR : right.Tag_Start.concs σ (freshVec esL.length right.Tag_Start.nFresh) =
      [.Trun σ.k2 σ.nr (fv esL.length)] := by
    simp [right.Tag_Start, freshVec_get]
  have hoL : left.Tag_Start.outs { k1 := σ.k1, k2 := σ.k2, nr := nr } (freshVec esL.length left.Tag_Start.nFresh) =
      [se (pr nr (fv esL.length)) σ.k1] := by
    simp [left.Tag_Start, left.Tag_Start.t_msg, freshVec_get, Tamarin.tuple]
  have hoR : right.Tag_Start.outs σ (freshVec esL.length right.Tag_Start.nFresh) =
      [se (pr σ.nr (fv esL.length)) σ.k2] := by
    simp [right.Tag_Start, right.Tag_Start.t_msg, freshVec_get, Tamarin.tuple]
  rw [hcL, hcR, hoL, hoR]
  refine h.append_ok ?_ rfl ?_ (RenL.cons (ren_se hπ (ren_pr hπ rn rt) rk) RenL.nil) ?_ ?_
  · simp [Rule.instAt, mkInstance, left.Tag_Start, right.Tag_Start, Prem.isLinear]
  · intro j hj _
    match j, hj with
    | 0, _ => exact ⟨rk, rn, rt⟩
  · intro f hf v hv
    simp at hf
    subst hf
    simp [Fact.vals] at hv
    rcases hv with rfl | rfl | rfl
    · exact yk.mono (by simp)
    · exact yn.mono (by simp)
    · exact yt
  · intro m hm
    simp at hm
    subst hm
    exact young_se (young_pr (yn.mono (by simp)) yt) (yk.mono (by simp))

theorem step_tf' {keys : List Nat} {esL esR : List Ent} (h : Inv keys esL esR) {σ : right.Tag_Finish.Vars}
    {hs : List Nat} (hwf : right.Tag_Finish.wf σ) (hc : right.Tag_Finish.checksAt σ hs esR) :
    ∃ σ' : left.Tag_Finish.Vars, left.Tag_Finish.wf σ' ∧ left.Tag_Finish.checksAt σ' hs esL ∧
      TrInv (esL ++ left.Tag_Finish.okAt σ' hs esL.length) (esR ++ right.Tag_Finish.okAt σ hs esR.length) := by
  have hπ := keys_renaming h.keysOK
  obtain ⟨h1, h2, rfl, e1, e2⟩ := tf_checks_right.1 hc
  obtain ⟨x1, ex1, r1⟩ := erel_getElem?' h.len h.rel e1
  obtain ⟨x2, ex2, r2⟩ := erel_getElem?' h.len h.rel e2
  obtain ⟨k, nr, nt, rfl, rk, rn, rt⟩ := inv_Trun' r1
  obtain ⟨m, rfl, rm⟩ := inv_In' r2
  have em : m = se (pr nt nr) k := rm.injective hπ bytes_disjoint (ren_se hπ (ren_pr hπ rt rn) rk)
  subst em
  refine ⟨{ k := k, nr := nr, nt := nt },
    ⟨(rk.symm keys_symm).isFresh hπ bytes_disjoint hwf.1, (rn.symm keys_symm).isFresh hπ bytes_disjoint hwf.2.1,
      (rt.symm keys_symm).isFresh hπ bytes_disjoint hwf.2.2⟩,
    tf_checks_left.2 ⟨h1, h2, rfl, ex1, ex2⟩, keys, ?_⟩
  unfold Rule.okAt
  rw [← h.len]
  have y1 : ∀ v ∈ (Fact.Trun k nr nt).vals, Young esL.length v := young_at h ex1
  refine h.append_ok ?_ rfl ?_ RenL.nil ?_ (by simp [left.Tag_Finish])
  · simp [Rule.instAt, mkInstance, left.Tag_Finish, right.Tag_Finish, Prem.isLinear]
  · intro j hj _
    match j, hj with
    | 0, _ => exact ⟨rk, rn, rt⟩
  · intro f hf v hv
    simp [left.Tag_Finish] at hf
    subst hf
    exact (y1 v (by simpa [Fact.vals] using hv)).mono (by simp)

/-! ## Lockstep equivalence, hence observational equivalence -/

/-- **Lockstep equivalence** (notion (c)) of the two sides of `rfid-feldhofer`. -/
theorem lockstep :
    Tamarin.Diff.LockstepEquivalence sig left.rules left.Restrictions right.rules right.Restrictions := by
  refine lockstep_of_entries trace_disjoint (fun esL vsL esR vsR => TrInv esL esR ∧ vsL = vsR ∧ NetOnly vsL)
    ⟨TrInv.nil, rfl, NetOnly.nil⟩ ?_ ?_
  · rintro esL vsL esR _ ⟨⟨keys, h⟩, rfl, hn⟩ l esL' vsL' hL
    cases hL with
    | fresh s hlin _ =>
      have hI := h.fresh s
      refine ⟨_, _, .fresh esR vsL s (linear_of_rel hI.len hI.rel hlin) trivial, ⟨keys, hI⟩, ?_, hn.append_net _⟩
      rw [h.frame_len]
    | send ρ mL hm hlin _ =>
      have hr := ren_eval (keys_renaming h.keysOK) bytes_disjoint noAC (view_ren h.len h.rel hn) ρ
      rw [hm] at hr
      cases hmR : ρ.eval sig (viewE esR vsL) with
      | none => rw [hmR] at hr; cases hr
      | some mR =>
        have hI := (h.send hn hm hmR).2
        exact ⟨_, _, .send esR vsL ρ mR hmR (linear_of_rel hI.len hI.rel hlin) trivial, ⟨keys, hI⟩, rfl, hn⟩
    | test ρ₁ ρ₂ h1 h2 hlin _ =>
      have ht := (h.test hn ρ₁ ρ₂).1 ⟨h1, h2⟩
      exact ⟨esR, vsL, .test esR vsL ρ₁ ρ₂ ht.1 ht.2 (linear_of_rel h.len h.rel hlin) trivial, ⟨keys, h⟩, rfl, hn⟩
    | recv i hi hni =>
      exact ⟨esR, _, .recv esR vsL i (h.frame_len ▸ hi) hni, ⟨keys, h⟩, rfl, hn.append_net _⟩
    | elem ρ x m hx hm => exact absurd hm (not_mem_elems rfl)
    | rule j σ hs hwf hc hlin _ =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hwf, hc, hlin with
      | 0, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_sk h (σ := σ) hc
        exact ⟨_, _, StepE.rule (rules := right.rules) esR vsL ⟨0, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | 1, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_rs h (σ := σ) hc
        exact ⟨_, _, StepE.rule (rules := right.rules) esR vsL ⟨1, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | 2, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_rf h (σ := σ) hwf hc
        exact ⟨_, _, StepE.rule (rules := right.rules) esR vsL ⟨2, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | 3, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_ts h (σ := σ) hwf hc
        exact ⟨_, _, StepE.rule (rules := right.rules) esR vsL ⟨3, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | 4, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_tf h (σ := σ) hwf hc
        exact ⟨_, _, StepE.rule (rules := right.rules) esR vsL ⟨4, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | n + 5, hj, _, _, _, _ => exact absurd hj (by simp [left.rules])
  · rintro esL vsL esR _ ⟨⟨keys, h⟩, rfl, hn⟩ l esR' vsR' hR
    cases hR with
    | fresh s hlin _ =>
      have hI := h.fresh s
      refine ⟨_, _, .fresh esL vsL s (linear_of_rel' hI.len hI.rel hlin) trivial, ⟨keys, hI⟩, ?_, hn.append_net _⟩
      rw [h.frame_len]
    | send ρ mR hm hlin _ =>
      have hr := ren_eval (keys_renaming h.keysOK) bytes_disjoint noAC (view_ren h.len h.rel hn) ρ
      rw [hm] at hr
      cases hmL : ρ.eval sig (viewE esL vsL) with
      | none => rw [hmL] at hr; cases hr
      | some mL =>
        have hI := (h.send hn hmL hm).2
        exact ⟨_, _, .send esL vsL ρ mL hmL (linear_of_rel' hI.len hI.rel hlin) trivial, ⟨keys, hI⟩, rfl, hn⟩
    | test ρ₁ ρ₂ h1 h2 hlin _ =>
      have ht := (h.test hn ρ₁ ρ₂).2 ⟨h1, h2⟩
      exact ⟨esL, vsL, .test esL vsL ρ₁ ρ₂ ht.1 ht.2 (linear_of_rel' h.len h.rel hlin) trivial, ⟨keys, h⟩, rfl, hn⟩
    | recv i hi hni =>
      exact ⟨esL, _, .recv esL vsL i (h.frame_len ▸ hi) hni, ⟨keys, h⟩, rfl, hn.append_net _⟩
    | elem ρ x m hx hm => exact absurd hm (not_mem_elems rfl)
    | rule j σ hs hwf hc hlin _ =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hwf, hc, hlin with
      | 0, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_sk' h (σ := σ) hc
        exact ⟨_, _, StepE.rule (rules := left.rules) esL vsL ⟨0, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel' hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | 1, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_rs' h (σ := σ) hc
        exact ⟨_, _, StepE.rule (rules := left.rules) esL vsL ⟨1, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel' hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | 2, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_rf' h (σ := σ) hwf hc
        exact ⟨_, _, StepE.rule (rules := left.rules) esL vsL ⟨2, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel' hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | 3, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_ts' h (σ := σ) hwf hc
        exact ⟨_, _, StepE.rule (rules := left.rules) esL vsL ⟨3, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel' hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | 4, hj, σ, hwf, hc, hlin =>
        obtain ⟨σ', hwf', hc', keys', hI⟩ := step_tf' h (σ := σ) hwf hc
        exact ⟨_, _, StepE.rule (rules := left.rules) esL vsL ⟨4, by decide⟩ σ' hs hwf' hc'
          (linear_of_rel' hI.len hI.rel hlin) trivial, ⟨keys', hI⟩, rfl, hn⟩
      | n + 5, hj, _, _, _, _ => exact absurd hj (by simp [right.rules])

/-- **Observational equivalence of `rfid-feldhofer`** (Tamarin's `diffLemma
    Observational_equivalence`, verified in 383 steps): statement (a), through lockstep
    equivalence (c). -/
theorem Observational_equivalence_proof : Observational_equivalence :=
  lockstep.observational

end RFID_Feldhofer
