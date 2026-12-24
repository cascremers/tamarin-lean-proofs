/- A copy of `ProbEncProofs.lean` for `features/equivalence/MacroDiffprobEnc`, whose macro
   `pubkey(x) = pk(x)` expands to the rules of `ccs15/probEnc` (the generated expansions are the
   same). Tamarin verifies its `Observational_equivalence` in 75 steps. -/
/-
  Observational equivalence of `ccs15/probEnc` (diff mode, decisions D90–D92): the pilot proof.

  The bi-system: `gen` makes a key `~k` and sends `pk(~k)`; `enc` takes a message `x` and sends
  `diff(~r1, penc(x, pk(k), ~r2))`, a fresh value on the left and a probabilistic encryption
  under `pk(k)` on the right.

  Proof of lockstep equivalence (notion (c)), which implies the statement (a):
  * A **redex** of the signature: when an equation rewrites `f(args)` at the root (`Redex`).
  * **Clean** values (`Clean`): no `~r2` of an `enc` step occurs, and a key `~k` occurs only as
    the argument of `pk`. Every value the left attacker computes is clean.
  * **Corresponding** values (`Corr θ`): equal, except that an atom `a` with `θ a b` (an `enc`
    output `~r1`) becomes `b` (the right output `penc(x, pk(k), ~r2)`).
  * On clean values `Corr θ` is functional and injective, and commutes with `app` and with root
    rewriting (`app_corr`): a `pdec` redex across a replaced atom would need the key `k`.
  * The traces correspond (`TrInv`: same shapes, corresponding network messages), and the two
    sides' views take the same network messages (D291, D292: the environment's view is fed by
    its visible steps, `recv` and `fresh`); so the views correspond too (`viewOf_pointwise`).
-/
import Distribution.examples.features.equivalence.MacroDiffprobEnc.Theory
import TamarinDyLean.Diff.Kit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open DY Tamarin Tamarin.Diff

namespace MacroDiffprobEnc

#tamarin_disjointness

/-! ## Root rewriting in the signature of `probEnc` -/

/-- The equations of `sig`: pairing, and `pdec(penc(m, pk(k), r), k) = m`. -/
abbrev fstR : Semantics.RRule := ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩
abbrev sndR : Semantics.RRule := ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩
abbrev pdecR : Semantics.RRule := ⟨.app "pdec" [.app "penc" [.var 0, .app "pk" [.var 1], .var 2], .var 1], .var 0⟩

theorem sig_rules : sig.rules = [fstR, sndR, pdecR] := rfl
theorem sig_destructors : sig.destructors = [] := rfl

/-- `f(args)` is a redex of `sig`, with result `r`. -/
def Redex (f : String) (args : List Bytes) (r : Bytes) : Prop :=
  (f = "fst" ∧ ∃ y z, args = [node "pair" [y, z]] ∧ r = y) ∨
  (f = "snd" ∧ ∃ y z, args = [node "pair" [y, z]] ∧ r = z) ∨
  (f = "pdec" ∧ ∃ m k s, args = [node "penc" [m, node "pk" [k], s], k] ∧ r = m)

/-- Matching a pattern `g(v₀, …)` with distinct fresh variables at the root. -/
theorem matchEquationTerm_app_vars {g : String} {b : Bytes} {s : Subst} {s' : Subst} {ps : List Semantics.EquationTerm}
    (h : matchEquationTerm (.app g ps) b s = some s') : ∃ xs, b = node g xs ∧ matchEquationTerms ps xs s = some s' := by
  simp only [matchEquationTerm] at h
  split at h
  · next x hv =>
    split at h
    · next hg => exact ⟨x.args, by rw [eq_node_of_view' hv, hg], h⟩
    · cases h
  · cases h

theorem rw_fstR {f : String} {args : List Bytes} {r : Bytes} :
    fstR.rewrite? f args = some r ↔ f = "fst" ∧ ∃ y z, args = [node "pair" [y, z]] ∧ r = y := by
  constructor
  · intro h
    simp only [Semantics.RRule.rewrite?] at h
    split at h
    · next hf =>
      refine ⟨hf.symm, ?_⟩
      obtain ⟨s, hs, hr⟩ := Option.map_eq_some_iff.1 h
      match args, hs with
      | [b], hs =>
        simp only [matchEquationTerms] at hs
        cases hb : matchEquationTerm (.app "pair" [.var 0, .var 1]) b [] with
        | none => rw [hb] at hs; cases hs
        | some s1 =>
          rw [hb] at hs
          simp only [Option.bind_some] at hs
          obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app_vars hb
          match xs, hxs with
          | [y, z], hxs =>
            simp [matchEquationTerms, matchEquationTerm, List.lookup] at hxs
            cases hs
            subst hxs
            exact ⟨y, z, rfl, by simp [instEquationTerm, List.lookup] at hr; exact hr.symm⟩
          | [], hxs => simp [matchEquationTerms] at hxs
          | [_], hxs => simp [matchEquationTerms, matchEquationTerm, List.lookup] at hxs
          | _ :: _ :: _ :: _, hxs => simp [matchEquationTerms, matchEquationTerm, List.lookup] at hxs
      | [], hs => simp [matchEquationTerms] at hs
      | b :: c :: rest, hs =>
        simp only [matchEquationTerms] at hs
        revert hs
        cases matchEquationTerm (.app "pair" [.var 0, .var 1]) b [] <;> simp [matchEquationTerms]
    · cases h
  · rintro ⟨rfl, y, z, rfl, rfl⟩
    simp [Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, List.lookup, instEquationTerm]

theorem rw_sndR {f : String} {args : List Bytes} {r : Bytes} :
    sndR.rewrite? f args = some r ↔ f = "snd" ∧ ∃ y z, args = [node "pair" [y, z]] ∧ r = z := by
  constructor
  · intro h
    simp only [Semantics.RRule.rewrite?] at h
    split at h
    · next hf =>
      refine ⟨hf.symm, ?_⟩
      obtain ⟨s, hs, hr⟩ := Option.map_eq_some_iff.1 h
      match args, hs with
      | [b], hs =>
        simp only [matchEquationTerms] at hs
        cases hb : matchEquationTerm (.app "pair" [.var 0, .var 1]) b [] with
        | none => rw [hb] at hs; cases hs
        | some s1 =>
          rw [hb] at hs
          simp only [Option.bind_some] at hs
          obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app_vars hb
          match xs, hxs with
          | [y, z], hxs =>
            simp [matchEquationTerms, matchEquationTerm, List.lookup] at hxs
            cases hs
            subst hxs
            exact ⟨y, z, rfl, by simp [instEquationTerm, List.lookup] at hr; exact hr.symm⟩
          | [], hxs => simp [matchEquationTerms] at hxs
          | [_], hxs => simp [matchEquationTerms, matchEquationTerm, List.lookup] at hxs
          | _ :: _ :: _ :: _, hxs => simp [matchEquationTerms, matchEquationTerm, List.lookup] at hxs
      | [], hs => simp [matchEquationTerms] at hs
      | b :: c :: rest, hs =>
        simp only [matchEquationTerms] at hs
        revert hs
        cases matchEquationTerm (.app "pair" [.var 0, .var 1]) b [] <;> simp
    · cases h
  · rintro ⟨rfl, y, z, rfl, rfl⟩
    simp [Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, List.lookup, instEquationTerm]

/-- A successful match has as many arguments as patterns. -/
theorem matchEquationTerms_length : ∀ {ps : List Semantics.EquationTerm} {xs : List Bytes} {s s' : Subst},
    matchEquationTerms ps xs s = some s' → ps.length = xs.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [matchEquationTerms] at h
  | _ :: _, [], _, _, h => by simp [matchEquationTerms] at h
  | p :: ps, x :: xs, s, s', h => by
    simp only [matchEquationTerms] at h
    cases hm : matchEquationTerm p x s with
    | none => rw [hm] at h; cases h
    | some s1 =>
      rw [hm] at h
      simp only [Option.bind_some] at h
      simp [matchEquationTerms_length h]

theorem rw_pdecR {f : String} {args : List Bytes} {r : Bytes} :
    pdecR.rewrite? f args = some r ↔
      f = "pdec" ∧ ∃ m k s, args = [node "penc" [m, node "pk" [k], s], k] ∧ r = m := by
  constructor
  · intro h
    simp only [Semantics.RRule.rewrite?] at h
    split at h
    · next hf =>
      refine ⟨hf.symm, ?_⟩
      obtain ⟨st, hst, hr⟩ := Option.map_eq_some_iff.1 h
      have hl := matchEquationTerms_length hst
      match args, hst, hl with
      | [c, K], hst, _ =>
        simp only [matchEquationTerms] at hst
        cases hc : matchEquationTerm (.app "penc" [.var 0, .app "pk" [.var 1], .var 2]) c [] with
        | none => rw [hc] at hst; cases hst
        | some s1 =>
          rw [hc] at hst
          simp only [Option.bind_some] at hst
          obtain ⟨xs, rfl, hxs⟩ := matchEquationTerm_app_vars hc
          have hl3 := matchEquationTerms_length hxs
          match xs, hxs, hl3 with
          | [m, p, s'], hxs, _ =>
            have e0 : matchEquationTerm (.var 0) m [] = some [(0, m)] := rfl
            simp only [matchEquationTerms, e0, Option.bind_some] at hxs
            cases hp : matchEquationTerm (.app "pk" [.var 1]) p [(0, m)] with
            | none => rw [hp] at hxs; cases hxs
            | some s2 =>
              rw [hp] at hxs
              obtain ⟨ys, rfl, hys⟩ := matchEquationTerm_app_vars hp
              have hl1 := matchEquationTerms_length hys
              match ys, hys, hl1 with
              | [k], hys, _ =>
                simp [matchEquationTerms, matchEquationTerm, List.lookup] at hys
                subst hys
                simp [matchEquationTerms, matchEquationTerm, List.lookup] at hxs
                subst hxs
                simp [matchEquationTerms, matchEquationTerm, List.lookup] at hst
                obtain ⟨hk, rfl⟩ := hst
                subst hk
                exact ⟨m, k, s', rfl, by simp [instEquationTerm, List.lookup] at hr; exact hr.symm⟩
              | [], _, hl1 => simp at hl1
              | _ :: _ :: _, _, hl1 => simp at hl1
          | [], _, hl3 => simp at hl3
          | [_], _, hl3 => simp at hl3
          | [_, _], _, hl3 => simp at hl3
          | _ :: _ :: _ :: _ :: _, _, hl3 => simp at hl3
      | [], _, hl => simp at hl
      | [_], _, hl => simp at hl
      | _ :: _ :: _ :: _, _, hl => simp at hl
    · cases h
  · rintro ⟨rfl, m, k, s, rfl, rfl⟩
    simp [Semantics.RRule.rewrite?, matchEquationTerms, matchEquationTerm, view_node, List.lookup, instEquationTerm]

/-- An equation whose root is another symbol does not rewrite. -/
theorem rewrite_other {g f : String} {ps : List Semantics.EquationTerm} {rhs : Semantics.EquationTerm} {args : List Bytes} (h : g ≠ f) :
    Semantics.RRule.rewrite? ⟨.app g ps, rhs⟩ f args = none := by
  simp [Semantics.RRule.rewrite?, h]

/-- The first equation that rewrites `f(args)` at the root. -/
theorem findSome_rules {f : String} {args : List Bytes} {r : Bytes} :
    sig.rules.findSome? (fun ru => ru.rewrite? f args) = some r ↔ Redex f args r := by
  rw [sig_rules]
  simp only [List.findSome?_cons, List.findSome?_nil]
  constructor
  · intro h
    cases h1 : fstR.rewrite? f args with
    | some b => rw [h1] at h; cases h; exact .inl (rw_fstR.1 h1)
    | none =>
      rw [h1] at h
      cases h2 : sndR.rewrite? f args with
      | some b => rw [h2] at h; cases h; exact .inr (.inl (rw_sndR.1 h2))
      | none =>
        rw [h2] at h
        cases h3 : pdecR.rewrite? f args with
        | some b => rw [h3] at h; cases h; exact .inr (.inr (rw_pdecR.1 h3))
        | none => rw [h3] at h; cases h
  · rintro (h | h | h)
    · rw [rw_fstR.2 h]
    · rw [rewrite_other (by rw [h.1]; decide), rw_sndR.2 h]
    · rw [rewrite_other (by rw [h.1]; decide), rewrite_other (by rw [h.1]; decide), rw_pdecR.2 h]

/-- `app` in `sig`: the result of the redex, or the node. -/
theorem app_sig (f : String) (args : List Bytes) :
    Tamarin.app sig f args = (sig.rules.findSome? (fun ru => ru.rewrite? f args)).getD (node f args) := by
  unfold Tamarin.app
  simp only [sig_multiset, sig_dh, sig_xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases sig.rules.findSome? (fun r => r.rewrite? f args) <;> rfl

theorem app_of_redex {f : String} {args : List Bytes} {r : Bytes} (h : Redex f args r) :
    Tamarin.app sig f args = r := by
  rw [app_sig, findSome_rules.2 h]
  rfl

theorem app_of_not_redex {f : String} {args : List Bytes} (h : ∀ r, ¬ Redex f args r) :
    Tamarin.app sig f args = node f args := by
  rw [app_sig]
  cases hs : sig.rules.findSome? (fun ru => ru.rewrite? f args) with
  | none => rfl
  | some r => exact absurd (findSome_rules.1 hs) (h r)

theorem rewritesAtRoot_iff {f : String} {args : List Bytes} :
    rewritesAtRoot sig f args = true ↔ ∃ r, Redex f args r := by
  unfold rewritesAtRoot
  constructor
  · intro h
    cases hs : sig.rules.findSome? (fun ru => ru.rewrite? f args) with
    | none => rw [hs] at h; cases h
    | some r => exact ⟨r, findSome_rules.1 hs⟩
  · rintro ⟨r, hr⟩
    rw [findSome_rules.2 hr]
    rfl

/-! ## Clean values and corresponding values -/

/-- `Tamarin.node` (inside `Corr.…` and `Clean.…`, `node` names their constructors). -/
local notation "nd" => Tamarin.node

/-- The values the left attacker must not compute: the `~r2` of `enc` steps (`bad`), and the keys
    of `gen` steps (`key`), which may occur only as the argument of `pk`. -/
structure Secrets where
  bad : Bytes → Prop
  key : Bytes → Prop

/-- A clean value: no bad atom, and keys only below `pk`. -/
inductive Clean (S : Secrets) : Bytes → Prop
  | atom {b : Bytes} : b.view? AppF = none → ¬ S.bad b → ¬ S.key b → Clean S b
  | pk {k : Bytes} : S.key k → Clean S (nd "pk" [k])
  | node {f : String} {args : List Bytes} : (∀ a ∈ args, Clean S a) → Clean S (nd f args)

/-- Corresponding values: equal, except that an atom `a` with `θ a b` becomes `b`. -/
inductive Corr (θ : Bytes → Bytes → Prop) : Bytes → Bytes → Prop
  | sub {a b : Bytes} : θ a b → Corr θ a b
  | atom {a : Bytes} : a.view? AppF = none → (∀ b, ¬ θ a b) → Corr θ a a
  | node {f : String} {args args' : List Bytes} (hl : args.length = args'.length) :
      (∀ i (h : i < args.length) (h' : i < args'.length), Corr θ args[i] args'[i]) →
      Corr θ (nd f args) (nd f args')

/-- What the proof needs of the replacement `θ` and of the secrets: `θ` replaces fresh atoms,
    one-to-one, by encryptions `penc(x, pk(k), r)` under a key with a bad randomness. -/
structure Good (θ : Bytes → Bytes → Prop) (S : Secrets) : Prop where
  dom_fresh : ∀ {a b}, θ a b → ∃ t s, a = freshValue t s
  dom_clean : ∀ {a b}, θ a b → ¬ S.bad a ∧ ¬ S.key a
  img : ∀ {a b}, θ a b → ∃ x k r, b = nd "penc" [x, nd "pk" [k], r] ∧ S.key k ∧ S.bad r
  func : ∀ {a b b'}, θ a b → θ a b' → b = b'
  inj : ∀ {a a' b}, θ a b → θ a' b → a = a'
  key_fresh : ∀ {k}, S.key k → ∃ t s, k = freshValue t s
  bad_fresh : ∀ {r}, S.bad r → ∃ t s, r = freshValue t s

section Corr

variable {θ : Bytes → Bytes → Prop} {S : Secrets} (hG : Good θ S)

theorem node_view_ne (f : String) (args : List Bytes) : (nd f args).view? AppF ≠ none := by
  rw [view_node]; simp

theorem fresh_view (t s : Nat) : (freshValue t s).view? AppF = none := bytes_disjoint.app_rnd t s

include hG in
theorem Good.dom_atom {a b : Bytes} (h : θ a b) : a.view? AppF = none := by
  obtain ⟨t, s, rfl⟩ := hG.dom_fresh h
  exact fresh_view t s

include hG in
theorem Good.key_atom {k : Bytes} (h : S.key k) : k.view? AppF = none := by
  obtain ⟨t, s, rfl⟩ := hG.key_fresh h
  exact fresh_view t s

include hG in
theorem Good.bad_atom {r : Bytes} (h : S.bad r) : r.view? AppF = none := by
  obtain ⟨t, s, rfl⟩ := hG.bad_fresh h
  exact fresh_view t s

/-- Only an atom corresponds to an atom that `θ` does not produce. -/
theorem Corr.eq_of_atom {a b : Bytes} (h : Corr θ a b) (hb : b.view? AppF = none)
    (himg : ∀ a', ¬ θ a' b) : a = b := by
  cases h with
  | sub h => exact absurd h (himg a)
  | atom _ _ => rfl
  | node _ _ => exact absurd hb (node_view_ne _ _)

include hG in
/-- The images of `θ` are applications of `penc`. -/
theorem Good.img_node {a b : Bytes} (h : θ a b) : ∃ args, b = nd "penc" args := by
  obtain ⟨x, k, r, rfl, -⟩ := hG.img h
  exact ⟨_, rfl⟩

include hG in
theorem Good.not_img_atom {a b : Bytes} (hb : b.view? AppF = none) : ¬ θ a b := by
  intro h
  obtain ⟨args, rfl⟩ := hG.img_node h
  exact node_view_ne _ _ hb

include hG in
theorem Good.not_img_node {a : Bytes} {f : String} {args : List Bytes} (hf : f ≠ "penc") :
    ¬ θ a (nd f args) := by
  intro h
  obtain ⟨args', he⟩ := hG.img_node h
  exact hf (node_inj he).1

include hG in
/-- A value that corresponds to an atom is that atom. -/
theorem Corr.eq_atom {a b : Bytes} (h : Corr θ a b) (hb : b.view? AppF = none) : a = b :=
  h.eq_of_atom hb (fun _ => hG.not_img_atom hb)

include hG in
/-- A value that corresponds to `f(args')` with `f ≠ penc` is `f(args)` with corresponding
    arguments. -/
theorem Corr.of_node_right {a : Bytes} {f : String} {args' : List Bytes} (hf : f ≠ "penc")
    (h : Corr θ a (nd f args')) :
    ∃ args, a = nd f args ∧ args.length = args'.length ∧
      ∀ i (h : i < args.length) (h' : i < args'.length), Corr θ args[i] args'[i] := by
  generalize hb : nd f args' = b at h
  cases h with
  | sub h => rw [← hb] at h; exact absurd h (hG.not_img_node hf)
  | atom ha _ => rw [← hb] at ha; exact absurd ha (node_view_ne _ _)
  | @node g as as' hl hargs =>
    obtain ⟨rfl, rfl⟩ := node_inj hb
    exact ⟨as, rfl, hl, hargs⟩

include hG in
/-- A nd corresponds only to a node, with corresponding arguments. -/
theorem Corr.of_node_left {b : Bytes} {f : String} {args : List Bytes} (h : Corr θ (nd f args) b) :
    ∃ args', b = nd f args' ∧ args.length = args'.length ∧
      ∀ i (h : i < args.length) (h' : i < args'.length), Corr θ args[i] args'[i] := by
  generalize ha : nd f args = a at h
  cases h with
  | sub h => rw [← ha] at h; exact absurd (hG.dom_atom h) (node_view_ne _ _)
  | atom hv _ => rw [← ha] at hv; exact absurd hv (node_view_ne _ _)
  | @node g as as' hl hargs =>
    obtain ⟨rfl, rfl⟩ := node_inj ha
    exact ⟨as', rfl, hl, hargs⟩

/-- The arguments of a clean application are clean, or keys (below `pk`). -/
theorem Clean.of_node {f : String} {args : List Bytes} (h : Clean S (nd f args)) :
    (∀ a ∈ args, Clean S a) ∨ (f = "pk" ∧ ∃ k, args = [k] ∧ S.key k) := by
  generalize hb : nd f args = b at h
  cases h with
  | atom hv _ _ => rw [← hb] at hv; exact absurd hv (node_view_ne _ _)
  | @pk k hk =>
    obtain ⟨rfl, rfl⟩ := node_inj hb
    exact .inr ⟨rfl, k, rfl, hk⟩
  | @node g as hall =>
    obtain ⟨rfl, rfl⟩ := node_inj hb
    exact .inl hall

include hG in
/-- A key is not clean. -/
theorem Clean.not_key {k : Bytes} (h : Clean S k) (hk : S.key k) : False := by
  cases h with
  | atom _ _ hnk => exact hnk hk
  | pk _ => exact node_view_ne _ _ (hG.key_atom hk)
  | node _ => exact node_view_ne _ _ (hG.key_atom hk)

include hG in
/-- The arguments of a clean application other than `pk` are clean. -/
theorem Clean.args {f : String} {args : List Bytes} (h : Clean S (nd f args)) (hf : f ≠ "pk") :
    ∀ a ∈ args, Clean S a := by
  rcases h.of_node with h | ⟨rfl, -⟩
  · exact h
  · exact absurd rfl hf

include hG in
/-- **`Corr θ` is functional.** -/
theorem Corr.functional {a b : Bytes} (h : Corr θ a b) : ∀ {b'}, Corr θ a b' → b = b' := by
  induction h with
  | sub h =>
    intro b' h'
    cases h' with
    | sub h' => exact hG.func h h'
    | atom _ hn => exact absurd h (hn _)
    | node _ _ => exact absurd (hG.dom_atom h) (node_view_ne _ _)
  | atom ha hn =>
    intro b' h'
    cases h' with
    | sub h' => exact absurd h' (hn _)
    | atom _ _ => rfl
    | node _ _ => exact absurd ha (node_view_ne _ _)
  | @node f args args' hl _ ih =>
    intro b' h'
    obtain ⟨args'', rfl, hl', h''⟩ := Corr.of_node_left hG h'
    congr 1
    apply List.ext_getElem (hl.symm.trans hl')
    intro i h1 h2
    exact ih i (hl ▸ h1) h1 (h'' i (hl ▸ h1) h2)

/-- Clean, or a key (as the argument of a clean `pk`). -/
def CleanK (S : Secrets) (a : Bytes) : Prop := Clean S a ∨ S.key a

include hG in
/-- The arguments of a clean application are clean or keys. -/
theorem Clean.argsK {f : String} {args : List Bytes} (h : Clean S (nd f args)) :
    ∀ a ∈ args, CleanK S a := by
  rcases h.of_node with h | ⟨-, k, rfl, hk⟩
  · exact fun a ha => .inl (h a ha)
  · intro a ha
    simp only [List.mem_singleton] at ha
    exact .inr (ha ▸ hk)

include hG in
/-- **`Corr θ` is injective on clean values (and keys).** -/
theorem Corr.injective {a b : Bytes} (h : Corr θ a b) (ha : CleanK S a) :
    ∀ {a'}, Corr θ a' b → CleanK S a' → a = a' := by
  induction h with
  | @sub a b h =>
    intro a' h' ha'
    obtain ⟨x, k, r, rfl, hk, hr⟩ := hG.img h
    generalize hb : nd "penc" [x, nd "pk" [k], r] = b at h'
    cases h' with
    | sub h' => rw [← hb] at h'; exact hG.inj h h'
    | atom hv _ => rw [← hb] at hv; exact absurd hv (node_view_ne _ _)
    | @node f as as' hl hargs =>
      -- `a'` would be `penc(…, …, r)` with the bad `r`.
      exfalso
      obtain ⟨rfl, rfl⟩ := node_inj hb
      have h3 : 2 < as.length := by rw [hl]; simp
      have h2 : Corr θ (as[2]'h3) r := hargs 2 h3 (by simp)
      have hr' : as[2]'h3 = r := Corr.eq_atom hG h2 (hG.bad_atom hr)
      rcases ha' with hc | hk'
      · have hc2 := Clean.args hG hc (by decide) (as[2]'h3) (List.getElem_mem _)
        rw [hr'] at hc2
        cases hc2 with
        | atom _ hnb _ => exact hnb hr
        | pk _ => exact node_view_ne _ _ (hG.bad_atom hr)
        | node _ => exact node_view_ne _ _ (hG.bad_atom hr)
      · exact node_view_ne _ _ (hG.key_atom hk')
  | @atom a hv hn =>
    intro a' h' ha'
    exact (Corr.eq_atom hG h' hv).symm
  | @node f args args' hl hargs ih =>
    intro a' h' ha'
    -- `nd f args'` is not an image of `θ`, since a clean value contains no bad atom.
    have hnot : ∀ a'', ¬ θ a'' (nd f args') := by
      intro a'' hθ
      obtain ⟨x, k, r, he, hk, hr⟩ := hG.img hθ
      obtain ⟨rfl, rfl⟩ := node_inj he
      have h3 : 2 < args.length := by rw [hl]; simp
      have h2 : Corr θ (args[2]'h3) r := hargs 2 h3 (by simp)
      have hr' : args[2]'h3 = r := Corr.eq_atom hG h2 (hG.bad_atom hr)
      rcases ha with hc | hk'
      · have hc2 := Clean.args hG hc (by decide) (args[2]'h3) (List.getElem_mem _)
        rw [hr'] at hc2
        cases hc2 with
        | atom _ hnb _ => exact hnb hr
        | pk _ => exact node_view_ne _ _ (hG.bad_atom hr)
        | node _ => exact node_view_ne _ _ (hG.bad_atom hr)
      · exact node_view_ne _ _ (hG.key_atom hk')
    generalize hb : nd f args' = b at h'
    cases h' with
    | sub h' => rw [← hb] at h'; exact absurd h' (hnot _)
    | atom hv _ => rw [← hb] at hv; exact absurd hv (node_view_ne _ _)
    | @node g as as' hl' hargs' =>
      obtain ⟨rfl, rfl⟩ := node_inj hb
      have hcl : ∀ x ∈ args, CleanK S x := by
        rcases ha with hc | hk'
        · exact Clean.argsK hG hc
        · exact absurd (hG.key_atom hk') (node_view_ne _ _)
      have hcl' : ∀ x ∈ as, CleanK S x := by
        rcases ha' with hc | hk'
        · exact Clean.argsK hG hc
        · exact absurd (hG.key_atom hk') (node_view_ne _ _)
      congr 1
      apply List.ext_getElem (hl.trans hl'.symm)
      intro i h1 h2
      exact ih i h1 (hl ▸ h1) (hcl _ (List.getElem_mem _)) (hargs' i h2 (hl ▸ h1))
        (hcl' _ (List.getElem_mem _))

end Corr

/-! ## Corresponding values commute with `app` and with recipes -/

section App

variable {θ : Bytes → Bytes → Prop} {S : Secrets} (hG : Good θ S)

/-- Corresponding lists of values. -/
def CorrL (θ : Bytes → Bytes → Prop) (args args' : List Bytes) : Prop :=
  args.length = args'.length ∧ ∀ i (h : i < args.length) (h' : i < args'.length), Corr θ args[i] args'[i]

theorem CorrL.nil_left {bs : List Bytes} (h : CorrL θ [] bs) : bs = [] := by
  obtain ⟨hl, -⟩ := h
  cases bs with
  | nil => rfl
  | cons _ _ => simp at hl

theorem CorrL.nil_right {as : List Bytes} (h : CorrL θ as []) : as = [] := by
  obtain ⟨hl, -⟩ := h
  cases as with
  | nil => rfl
  | cons _ _ => simp at hl

theorem CorrL.cons_left {a : Bytes} {as bs : List Bytes} (h : CorrL θ (a :: as) bs) :
    ∃ b bs', bs = b :: bs' ∧ Corr θ a b ∧ CorrL θ as bs' := by
  obtain ⟨hl, h⟩ := h
  match bs, hl, h with
  | b :: bs', hl, h =>
    refine ⟨b, bs', rfl, h 0 (by simp) (by simp), by simpa using hl, ?_⟩
    intro i hi hi'
    have := h (i + 1) (by simp; omega) (by simp; omega)
    rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this

theorem CorrL.cons_right {b : Bytes} {as bs : List Bytes} (h : CorrL θ as (b :: bs)) :
    ∃ a as', as = a :: as' ∧ Corr θ a b ∧ CorrL θ as' bs := by
  obtain ⟨hl, h⟩ := h
  match as, hl, h with
  | a :: as', hl, h =>
    refine ⟨a, as', rfl, h 0 (by simp) (by simp), by simpa using hl, ?_⟩
    intro i hi hi'
    have := h (i + 1) (by simp; omega) (by simp; omega)
    rwa [List.getElem_cons_succ, List.getElem_cons_succ] at this

theorem CorrL.cons {a b : Bytes} {as bs : List Bytes} (h : Corr θ a b) (h' : CorrL θ as bs) :
    CorrL θ (a :: as) (b :: bs) := by
  refine ⟨by simp [h'.1], ?_⟩
  intro i hi hi'
  cases i with
  | zero => simpa using h
  | succ i => simpa using h'.2 i (by simp at hi; omega) (by simp at hi'; omega)

theorem CorrL.nil : CorrL θ [] [] := ⟨rfl, fun _ h => absurd h (by simp)⟩

include hG in
/-- A redex of clean values has a corresponding redex. -/
theorem redex_corr {f : String} {args args' : List Bytes} {r : Bytes} (hc : ∀ a ∈ args, Clean S a)
    (hcorr : CorrL θ args args') (hr : Redex f args r) :
    ∃ r', Redex f args' r' ∧ Corr θ r r' ∧ Clean S r := by
  rcases hr with ⟨rfl, y, z, rfl, rfl⟩ | ⟨rfl, y, z, rfl, rfl⟩ | ⟨rfl, m, k, s, rfl, rfl⟩
  · obtain ⟨b', bs', rfl, h0, hrest⟩ := hcorr.cons_left
    obtain rfl := hrest.nil_left
    obtain ⟨as', rfl, hl'⟩ := Corr.of_node_left hG h0
    obtain ⟨y', t1, rfl, hy, h1⟩ := CorrL.cons_left (θ := θ) ⟨hl'.1, hl'.2⟩
    obtain ⟨z', t2, rfl, hz, h2⟩ := h1.cons_left
    obtain rfl := h2.nil_left
    exact ⟨y', .inl ⟨rfl, y', z', rfl, rfl⟩, hy,
      Clean.args hG (hc _ (List.mem_singleton_self _)) (by decide) _ (List.mem_cons_self ..)⟩
  · obtain ⟨b', bs', rfl, h0, hrest⟩ := hcorr.cons_left
    obtain rfl := hrest.nil_left
    obtain ⟨as', rfl, hl'⟩ := Corr.of_node_left hG h0
    obtain ⟨y', t1, rfl, hy, h1⟩ := CorrL.cons_left (θ := θ) ⟨hl'.1, hl'.2⟩
    obtain ⟨z', t2, rfl, hz, h2⟩ := h1.cons_left
    obtain rfl := h2.nil_left
    exact ⟨z', .inr (.inl ⟨rfl, y', z', rfl, rfl⟩), hz,
      Clean.args hG (hc _ (List.mem_singleton_self _)) (by decide) _
        (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
  · obtain ⟨c', bs', rfl, hc0, hrest⟩ := hcorr.cons_left
    obtain ⟨K', bs'', rfl, hK, hrest'⟩ := hrest.cons_left
    obtain rfl := hrest'.nil_left
    obtain ⟨as', rfl, hl'⟩ := Corr.of_node_left hG hc0
    obtain ⟨m', t1, rfl, hm, h1⟩ := CorrL.cons_left (θ := θ) ⟨hl'.1, hl'.2⟩
    obtain ⟨p', t2, rfl, hp, h2⟩ := h1.cons_left
    obtain ⟨s', t3, rfl, -, h3⟩ := h2.cons_left
    obtain rfl := h3.nil_left
    obtain ⟨qs', rfl, hq⟩ := Corr.of_node_left hG hp
    obtain ⟨k'', t4, rfl, hk, h4⟩ := CorrL.cons_left (θ := θ) ⟨hq.1, hq.2⟩
    obtain rfl := h4.nil_left
    have hKk : K' = k'' := Corr.functional hG hK hk
    subst hKk
    exact ⟨m', .inr (.inr ⟨rfl, m', K', s', rfl, rfl⟩), hm,
      Clean.args hG (hc _ (List.mem_cons_self ..)) (by decide) _ (List.mem_cons_self ..)⟩

include hG in
/-- A redex on the right has a redex on the left, for clean values on the left. -/
theorem redex_back {f : String} {args args' : List Bytes} {r' : Bytes} (hc : ∀ a ∈ args, Clean S a)
    (hcorr : CorrL θ args args') (hr : Redex f args' r') : ∃ r, Redex f args r := by
  rcases hr with ⟨rfl, y', z', rfl, -⟩ | ⟨rfl, y', z', rfl, -⟩ | ⟨rfl, m', k', s', rfl, -⟩
  · obtain ⟨b, as, rfl, h0, hrest⟩ := hcorr.cons_right
    obtain rfl := hrest.nil_right
    obtain ⟨as', rfl, hl', hargs'⟩ := Corr.of_node_right hG (by decide) h0
    obtain ⟨y, t1, rfl, -, h1⟩ := CorrL.cons_right (θ := θ) ⟨hl', hargs'⟩
    obtain ⟨z, t2, rfl, -, h2⟩ := h1.cons_right
    obtain rfl := h2.nil_right
    exact ⟨y, .inl ⟨rfl, y, z, rfl, rfl⟩⟩
  · obtain ⟨b, as, rfl, h0, hrest⟩ := hcorr.cons_right
    obtain rfl := hrest.nil_right
    obtain ⟨as', rfl, hl', hargs'⟩ := Corr.of_node_right hG (by decide) h0
    obtain ⟨y, t1, rfl, -, h1⟩ := CorrL.cons_right (θ := θ) ⟨hl', hargs'⟩
    obtain ⟨z, t2, rfl, -, h2⟩ := h1.cons_right
    obtain rfl := h2.nil_right
    exact ⟨z, .inr (.inl ⟨rfl, y, z, rfl, rfl⟩)⟩
  · obtain ⟨c, as, rfl, hc0, hrest⟩ := hcorr.cons_right
    obtain ⟨K, as', rfl, hK, hrest'⟩ := hrest.cons_right
    obtain rfl := hrest'.nil_right
    have hcK : Clean S K := hc K (by simp)
    have hcc : Clean S c := hc c (by simp)
    generalize hb : nd "penc" [m', nd "pk" [k'], s'] = b at hc0
    cases hc0 with
    | sub hθ =>
      -- `c` is replaced by an encryption under the key `k'`; then `K` would be that key.
      exfalso
      rw [← hb] at hθ
      obtain ⟨x, k, r, he, hk, -⟩ := hG.img hθ
      obtain ⟨-, he⟩ := node_inj he
      simp only [List.cons.injEq] at he
      obtain ⟨-, hpk, -⟩ := he
      obtain ⟨-, hkk⟩ := node_inj hpk
      simp only [List.cons.injEq, and_true] at hkk
      subst hkk
      have hKk : K = k' := Corr.eq_atom hG hK (hG.key_atom hk)
      subst hKk
      exact Clean.not_key hG hcK hk
    | atom hv _ => rw [← hb] at hv; exact absurd hv (node_view_ne _ _)
    | @node g as0 as0' hl0 hargs0 =>
      obtain ⟨rfl, rfl⟩ := node_inj hb
      obtain ⟨m, t1, rfl, -, h1⟩ := CorrL.cons_right (θ := θ) ⟨hl0, hargs0⟩
      obtain ⟨p, t2, rfl, hp, h2⟩ := h1.cons_right
      obtain ⟨s, t3, rfl, -, h3⟩ := h2.cons_right
      obtain rfl := h3.nil_right
      obtain ⟨qs, rfl, hlq, hq⟩ := Corr.of_node_right hG (by decide) hp
      obtain ⟨k, t4, rfl, hk, h4⟩ := CorrL.cons_right (θ := θ) ⟨hlq, hq⟩
      obtain rfl := h4.nil_right
      have hck : CleanK S k := by
        have hp' := Clean.args hG hcc (by decide) (nd "pk" [k]) (by simp)
        exact Clean.argsK hG hp' k (by simp)
      have hKk : K = k := Corr.injective hG hK (.inl hcK) hk hck
      subst hKk
      exact ⟨m, .inr (.inr ⟨rfl, m, K, s, rfl, rfl⟩)⟩

include hG in
/-- **`app` commutes with `Corr θ`** on clean values, and so does root rewriting. -/
theorem app_corr {f : String} {args args' : List Bytes} (hc : ∀ a ∈ args, Clean S a)
    (hcorr : CorrL θ args args') :
    Corr θ (Tamarin.app sig f args) (Tamarin.app sig f args') ∧ Clean S (Tamarin.app sig f args) ∧
      rewritesAtRoot sig f args = rewritesAtRoot sig f args' := by
  by_cases hex : ∃ r, Redex f args r
  · obtain ⟨r, hr⟩ := hex
    obtain ⟨r', hr', hcr, hcl⟩ := redex_corr hG hc hcorr hr
    rw [app_of_redex hr, app_of_redex hr']
    refine ⟨hcr, hcl, ?_⟩
    rw [Bool.eq_iff_iff, rewritesAtRoot_iff, rewritesAtRoot_iff]
    exact ⟨fun _ => ⟨r', hr'⟩, fun _ => ⟨r, hr⟩⟩
  · have hex' : ¬ ∃ r', Redex f args' r' := fun ⟨r', hr'⟩ => hex (redex_back hG hc hcorr hr')
    rw [app_of_not_redex (fun r h => hex ⟨r, h⟩), app_of_not_redex (fun r h => hex' ⟨r, h⟩)]
    refine ⟨.node hcorr.1 hcorr.2, .node hc, ?_⟩
    rw [Bool.eq_iff_iff, rewritesAtRoot_iff, rewritesAtRoot_iff]
    exact ⟨fun h => absurd h hex, fun h => absurd h hex'⟩

end App

/-! ## Recipes have corresponding values -/

section Eval

variable {θ : Bytes → Bytes → Prop} {S : Secrets} (hG : Good θ S)

/-- Corresponding results of a recipe: both undefined, or corresponding and clean on the left. -/
def OCorr (θ : Bytes → Bytes → Prop) (S : Secrets) : Option Bytes → Option Bytes → Prop
  | none, none => True
  | some m, some m' => Corr θ m m' ∧ Clean S m
  | _, _ => False

/-- Corresponding results of a list of recipes. -/
def OCorrL (θ : Bytes → Bytes → Prop) (S : Secrets) : Option (List Bytes) → Option (List Bytes) → Prop
  | none, none => True
  | some bs, some bs' => CorrL θ bs bs' ∧ ∀ a ∈ bs, Clean S a
  | _, _ => False

theorem lit_ne_fresh (l : ByteArray) (t s : Nat) : (Literal.literalToBytes l : Bytes) ≠ freshValue t s := by
  intro h
  have h1 := bytes_disjoint.lit_rnd t s
  rw [← h, Literal.bytesToLiteral_literalToBytes] at h1
  cases h1

variable {frL frR : List Bytes} (hfr : CorrL θ frL frR) (hcf : ∀ a ∈ frL, Clean S a)

include hG hfr hcf in
mutual
/-- **A recipe has corresponding values on the two sides.** -/
theorem eval_corr : ∀ ρ : Recipe, OCorr θ S (ρ.eval sig frL) (ρ.eval sig frR)
  | .out n => by
    simp only [Recipe.eval]
    by_cases hn : n < frL.length
    · rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (hfr.1 ▸ hn)]
      exact ⟨hfr.2 n hn _, hcf _ (List.getElem_mem _)⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [← hfr.1]; omega)]
      trivial
  | .lit l => by
    simp only [Recipe.eval]
    have hnf : ∀ t s, (Literal.literalToBytes l : Bytes) ≠ freshValue t s := lit_ne_fresh l
    refine ⟨.atom (bytes_disjoint.app_lit l) (fun b hθ => ?_), .atom (bytes_disjoint.app_lit l) ?_ ?_⟩
    · obtain ⟨t, s, he⟩ := hG.dom_fresh hθ
      exact hnf t s he
    · intro hb
      obtain ⟨t, s, he⟩ := hG.bad_fresh hb
      exact hnf t s he
    · intro hk
      obtain ⟨t, s, he⟩ := hG.key_fresh hk
      exact hnf t s he
  | .app f args => by
    have ih := evalList_corr args
    simp only [Recipe.eval]
    split
    · revert ih
      cases Recipe.evalList sig frL args <;> cases Recipe.evalList sig frR args <;>
        simp only [OCorrL, OCorr, imp_self, false_implies]
      rintro ⟨hc, hcl⟩
      exact ⟨(app_corr hG hcl hc).1, (app_corr hG hcl hc).2.1⟩
    · trivial
  | .destr f args => by
    have ih := evalList_corr args
    simp only [Recipe.eval]
    split
    · revert ih
      cases Recipe.evalList sig frL args <;> cases Recipe.evalList sig frR args <;>
        simp only [OCorrL, OCorr, imp_self, false_implies]
      rename_i bs bs'
      rintro ⟨hc, hcl⟩
      have h := app_corr (f := f) hG hcl hc
      simp only [destrApplies_eq sig sig_dh sig_xor]
      rw [← h.2.2]
      by_cases hr : rewritesAtRoot sig f bs = true
      · simp only [hr, ↓reduceIte, OCorr]
        exact ⟨h.1, h.2.1⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte, OCorr]
    · trivial

/-- A list of recipes has corresponding values on the two sides. -/
theorem evalList_corr : ∀ rs : List Recipe, OCorrL θ S (Recipe.evalList sig frL rs) (Recipe.evalList sig frR rs)
  | [] => by
    simp only [Recipe.evalList]
    exact ⟨CorrL.nil, fun _ h => absurd h (List.not_mem_nil)⟩
  | r :: rs => by
    have h1 := eval_corr r
    have h2 := evalList_corr rs
    simp only [Recipe.evalList]
    revert h1 h2
    cases r.eval sig frL <;> cases r.eval sig frR <;>
      cases Recipe.evalList sig frL rs <;> cases Recipe.evalList sig frR rs <;>
      simp only [OCorr, OCorrL, imp_self, false_implies, implies_true]
    rintro ⟨hc, hcl⟩ ⟨hcs, hcls⟩
    refine ⟨CorrL.cons hc hcs, ?_⟩
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hcl
    · exact hcls a ha
end

include hG hfr hcf in
/-- **Static equivalence**: an equality test succeeds on the left iff it succeeds on the right. -/
theorem test_iff (ρ₁ ρ₂ : Recipe) :
    ((ρ₁.eval sig frL).isSome = true ∧ ρ₁.eval sig frL = ρ₂.eval sig frL) ↔
      ((ρ₁.eval sig frR).isSome = true ∧ ρ₁.eval sig frR = ρ₂.eval sig frR) := by
  have h1 := eval_corr hG hfr hcf ρ₁
  have h2 := eval_corr hG hfr hcf ρ₂
  revert h1 h2
  cases ρ₁.eval sig frL <;> cases ρ₁.eval sig frR <;> cases ρ₂.eval sig frL <;> cases ρ₂.eval sig frR <;>
    simp only [OCorr, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_and, imp_self,
      implies_true, false_implies, true_and, Option.some.injEq, reduceCtorEq]
  rintro ⟨hc1, hcl1⟩ ⟨hc2, hcl2⟩
  constructor
  · rintro rfl
    exact Corr.functional hG hc1 hc2
  · rintro rfl
    exact Corr.injective hG hc1 (.inl hcl1) hc2 (.inl hcl2)

end Eval

/-! ## The atoms of values, and growing `θ` and the secrets -/

section Extend

/-- `x` occurs in `b`. -/
inductive Occurs (x : Bytes) : Bytes → Prop
  | refl : Occurs x x
  | arg {f : String} {args : List Bytes} {b : Bytes} : b ∈ args → Occurs x b → Occurs x (nd f args)

theorem Occurs.of_atom {x a : Bytes} (h : Occurs x a) (ha : a.view? AppF = none) : x = a := by
  cases h with
  | refl => rfl
  | arg _ _ => exact absurd ha (node_view_ne _ _)

theorem Occurs.of_node {x : Bytes} {f : String} {args : List Bytes} (h : Occurs x (nd f args))
    (hx : x.view? AppF = none) : ∃ b ∈ args, Occurs x b := by
  generalize hb : nd f args = c at h
  cases h with
  | refl => rw [← hb] at hx; exact absurd hx (node_view_ne _ _)
  | @arg g as b hmem hocc =>
    obtain ⟨rfl, rfl⟩ := node_inj hb
    exact ⟨b, hmem, hocc⟩

/-- Growing the secrets by atoms that do not occur in a clean value keeps it clean. -/
theorem Clean.extend {S S' : Secrets} {a : Bytes} (h : Clean S a) (hk : ∀ x, S.key x → S'.key x)
    (hb' : ∀ x, S'.bad x → S.bad x ∨ ¬ Occurs x a) (hk' : ∀ x, S'.key x → S.key x ∨ ¬ Occurs x a) :
    Clean S' a := by
  revert hb' hk'
  induction h with
  | @atom b hv hb hnk =>
    intro hb' hk'
    refine .atom hv ?_ ?_
    · intro h
      rcases hb' b h with h | h
      · exact hb h
      · exact h .refl
    · intro h
      rcases hk' b h with h | h
      · exact hnk h
      · exact h .refl
  | pk hkk => intro _ _; exact .pk (hk _ hkk)
  | @node f args _ ih =>
    intro hb' hk'
    exact .node fun a ha => ih a ha
      (fun x hx => (hb' x hx).imp id (fun h hocc => h (.arg ha hocc)))
      (fun x hx => (hk' x hx).imp id (fun h hocc => h (.arg ha hocc)))

/-- Growing `θ` by atoms that do not occur in `a` keeps `a`'s correspondences. -/
theorem Corr.extend {θ θ' : Bytes → Bytes → Prop} {a b : Bytes} (h : Corr θ a b)
    (hsub : ∀ x y, θ x y → θ' x y) (hnew : ∀ x y, θ' x y → θ x y ∨ ¬ Occurs x a) : Corr θ' a b := by
  revert hnew
  induction h with
  | sub h => intro _; exact .sub (hsub _ _ h)
  | @atom a hv hn =>
    intro hnew
    exact .atom hv (fun y hy => (hnew a y hy).elim (hn y) (fun h => h .refl))
  | @node f args args' hl _ ih =>
    intro hnew
    exact .node hl (fun i h h' => ih i h h'
      (fun x y hxy => (hnew x y hxy).imp id (fun hno hocc => hno (.arg (List.getElem_mem _) hocc))))

/-- An atom of `app sig f args` occurs in an argument. -/
theorem app_occurs {f : String} {args : List Bytes} {x : Bytes} (hx : x.view? AppF = none)
    (h : Occurs x (Tamarin.app sig f args)) : ∃ b ∈ args, Occurs x b := by
  by_cases hex : ∃ r, Redex f args r
  · obtain ⟨r, hr⟩ := hex
    rw [app_of_redex hr] at h
    rcases hr with ⟨rfl, y, z, rfl, rfl⟩ | ⟨rfl, y, z, rfl, rfl⟩ | ⟨rfl, m, k, s, rfl, rfl⟩
    · exact ⟨_, List.mem_singleton_self _, .arg (List.mem_cons_self ..) h⟩
    · exact ⟨_, List.mem_singleton_self _, .arg (List.mem_cons_of_mem _ (List.mem_singleton_self _)) h⟩
    · exact ⟨_, List.mem_cons_self .., .arg (List.mem_cons_self ..) h⟩
  · rw [app_of_not_redex (fun r hr => hex ⟨r, hr⟩)] at h
    exact Occurs.of_node h hx

theorem evalList_length {fr : List Bytes} : ∀ {rs : List Recipe} {bs : List Bytes},
    Recipe.evalList sig fr rs = some bs → bs.length = rs.length
  | [], bs, h => by simp [Recipe.evalList] at h; subst h; rfl
  | r :: rs, bs, h => by
    simp only [Recipe.evalList] at h
    split at h
    · next b cs h1 h2 =>
      cases h
      simp [evalList_length h2]
    · cases h

theorem hasSym_of_isPublic {f : String} {n : Nat} (h : sig.isPublic f n = true) : sig.hasSym f n = true := by
  simp only [Semantics.Signature.isPublic, Semantics.Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨s, hs, ⟨h1, h2⟩, -⟩ := h
  exact ⟨s, hs, h1, h2⟩

variable {fr : List Bytes} {x : Bytes} (hx : x.view? AppF = none)
  (hxl : ∀ l : ByteArray, x ≠ Literal.literalToBytes l)

include hx hxl in
mutual
/-- An atom (not a literal) of a recipe's value occurs in a message the environment has seen. -/
theorem eval_occurs : ∀ (ρ : Recipe) (m : Bytes), ρ.eval sig fr = some m → Occurs x m → ∃ b ∈ fr, Occurs x b
  | .out n, m, h, ho => ⟨m, List.mem_of_getElem? h, ho⟩
  | .lit l, m, h, ho => by
    simp only [Recipe.eval, Option.some.injEq] at h
    subst h
    exact absurd (ho.of_atom (bytes_disjoint.app_lit l)) (hxl l)
  | .app f args, m, h, ho => by
    simp only [Recipe.eval] at h
    split at h
    · split at h
      · next bs hl =>
        cases h
        obtain ⟨b, hb, hob⟩ := app_occurs hx ho
        exact evalList_occurs args bs hl b hb hob
      · cases h
    · cases h
  | .destr f args, m, h, ho => by
    simp only [Recipe.eval] at h
    split at h
    · split at h
      · next bs hl =>
        split at h
        · cases h
          obtain ⟨b, hb, hob⟩ := app_occurs hx ho
          exact evalList_occurs args bs hl b hb hob
        · cases h
      · cases h
    · cases h
/-- The atoms of a list of recipes' values. -/
theorem evalList_occurs : ∀ (rs : List Recipe) (bs : List Bytes), Recipe.evalList sig fr rs = some bs →
    ∀ b ∈ bs, Occurs x b → ∃ c ∈ fr, Occurs x c
  | [], bs, h, b, hb, _ => by
    simp only [Recipe.evalList, Option.some.injEq] at h
    subst h
    simp at hb
  | r :: rs, bs, h, b, hb, ho => by
    simp only [Recipe.evalList] at h
    split at h
    · next c cs h1 h2 =>
      cases h
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact eval_occurs r b h1 ho
      · exact evalList_occurs rs cs h2 b hb ho
    · cases h
end

theorem isPub_lit (l : ByteArray) : isPub (Literal.literalToBytes l : Bytes) = true := by
  simp [isPub, Literal.bytesToLiteral_literalToBytes]

variable (hfn : ∀ b ∈ fr, IsNormal sig b)

include hfn in
mutual
/-- A recipe's value is in normal form, if the messages the environment has seen are. -/
theorem eval_normal : ∀ (ρ : Recipe) (m : Bytes), ρ.eval sig fr = some m → IsNormal sig m
  | .out n, m, h => hfn m (List.mem_of_getElem? h)
  | .lit l, m, h => by
    simp only [Recipe.eval, Option.some.injEq] at h
    subst h
    exact .pub _ (isPub_lit l)
  | .app f args, m, h => by
    simp only [Recipe.eval] at h
    split at h
    · next hp =>
      split at h
      · next bs hl =>
        cases h
        exact .app f bs (by rw [evalList_length hl]; exact hasSym_of_isPublic (by simp only [Bool.and_eq_true] at hp; exact hp.1)) (evalList_normal args bs hl)
      · cases h
    · cases h
  | .destr f args, m, h => by
    simp only [Recipe.eval] at h
    split at h
    · next hp =>
      split at h
      · next bs hl =>
        split at h
        · cases h
          exact .app f bs (by rw [evalList_length hl]; exact hasSym_of_isPublic hp) (evalList_normal args bs hl)
        · cases h
      · cases h
    · cases h
/-- The values of a list of recipes are in normal form. -/
theorem evalList_normal : ∀ (rs : List Recipe) (bs : List Bytes), Recipe.evalList sig fr rs = some bs →
    ∀ b ∈ bs, IsNormal sig b
  | [], bs, h, b, hb => by
    simp only [Recipe.evalList, Option.some.injEq] at h
    subst h
    simp at hb
  | r :: rs, bs, h, b, hb => by
    simp only [Recipe.evalList] at h
    split at h
    · next c cs h1 h2 =>
      cases h
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact eval_normal r b h1
      · exact evalList_normal rs cs h2 b hb
    · cases h
end

end Extend

/-! ## The two sides' traces -/

section Traces

abbrev Ent := Entry Fact Action

/-- What corresponding entries of the two sides have in common: everything but the messages. -/
inductive Shape where
  | net
  | rnd (s : Nat)
  | fact (f : Fact)
  | inp
  | ev (rule : String) (lin per : List Nat)

def shapeOf : Ent → Shape
  | .net _ => .net
  | .rnd s => .rnd s
  | .st (.user f) => .fact f
  | .st (.In _) => .inp
  | .ev ri => .ev ri.rule ri.linear ri.persistent

theorem getElem?_shape {esL esR : List Ent} (h : esL.map shapeOf = esR.map shapeOf) (i : Nat) :
    (esL[i]?).map shapeOf = (esR[i]?).map shapeOf := by
  rw [← List.getElem?_map, ← List.getElem?_map, h]

theorem shape_user {esL esR : List Ent} (h : esL.map shapeOf = esR.map shapeOf) {i : Nat} {f : Fact}
    (hi : esL[i]? = some (.st (.user f))) : esR[i]? = some (.st (.user f)) := by
  have := getElem?_shape h i
  rw [hi] at this
  cases he : esR[i]? with
  | none => rw [he] at this; cases this
  | some e =>
    rw [he] at this
    simp only [Option.map_some, Option.some.injEq] at this
    cases e with
    | st f' => cases f' <;> simp_all [shapeOf]
    | _ => simp [shapeOf] at this

theorem shape_inp {esL esR : List Ent} (h : esL.map shapeOf = esR.map shapeOf) {i : Nat} {m : Bytes}
    (hi : esL[i]? = some (.st (.In m))) : ∃ m', esR[i]? = some (.st (.In m')) := by
  have := getElem?_shape h i
  rw [hi] at this
  cases he : esR[i]? with
  | none => rw [he] at this; cases this
  | some e =>
    rw [he] at this
    simp only [Option.map_some, Option.some.injEq] at this
    cases e with
    | st f' => cases f' <;> simp_all [shapeOf]
    | _ => simp [shapeOf] at this

theorem shape_ev {esL esR : List Ent} (h : esL.map shapeOf = esR.map shapeOf) {i : Nat} {r : RuleInstance Action}
    (hi : esR[i]? = some (.ev r)) : ∃ r', esL[i]? = some (.ev r') ∧ r'.linear = r.linear := by
  have := getElem?_shape h i
  rw [hi] at this
  cases he : esL[i]? with
  | none => rw [he] at this; cases this
  | some e =>
    rw [he] at this
    simp only [Option.map_some, Option.some.injEq] at this
    cases e with
    | ev r' => simp only [shapeOf, Shape.ev.injEq] at this; exact ⟨r', rfl, this.2.1⟩
    | st f' => cases f' <;> simp [shapeOf] at this
    | _ => simp [shapeOf] at this

/-- Linearity depends only on the shapes. -/
theorem linearE_of_shape {esL esR : List Ent} (h : esL.map shapeOf = esR.map shapeOf) (hl : LinearE esL) :
    LinearE esR := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  obtain ⟨r₁', h1', hl1⟩ := shape_ev h h1
  obtain ⟨r₂', h2', hl2⟩ := shape_ev h h2
  exact hl i₁ i₂ k₁ k₂ hh r₁' r₂' h1' h2' (hl1 ▸ hk1) (hl2 ▸ hk2)

/-- The secrets and replacement of a pair of traces, as lists. -/
def θOf (encs : List (Bytes × Bytes)) : Bytes → Bytes → Prop := fun a b => (a, b) ∈ encs
def SOf (ks bs : List Bytes) : Secrets := ⟨(· ∈ bs), (· ∈ ks)⟩

/-- **The relation between the two sides' traces.** -/
structure TrInv (esL esR : List Ent) : Prop where
  shape : esL.map shapeOf = esR.map shapeOf
  wit : ∃ (encs : List (Bytes × Bytes)) (ks bs : List Bytes),
    Good (θOf encs) (SOf ks bs) ∧
    (∀ p ∈ encs, ∃ t, p.1 = freshValue t 32 ∧ t < esL.length) ∧
    (∀ k ∈ ks, ∃ t, k = freshValue t 32 ∧ t < esL.length) ∧
    (∀ r ∈ bs, ∃ t, r = freshValue t 32 ∧ t < esL.length) ∧
    (∀ (i : Nat) (k : Bytes), esL[i]? = some (.st (.user (.Key k))) → k ∈ ks) ∧
    CorrL (θOf encs) (frameE esL) (frameE esR) ∧
    (∀ a ∈ frameE esL, Clean (SOf ks bs) a ∧ ∀ t s, Occurs (freshValue t s) a → t < esL.length)
  normL : (∀ a ∈ frameE esL, IsNormal sig a) ∧
    ∀ (i : Nat) (m : Bytes), esL[i]? = some (.st (.In m)) → IsNormal sig m
  normR : (∀ a ∈ frameE esR, IsNormal sig a) ∧
    ∀ (i : Nat) (m : Bytes), esR[i]? = some (.st (.In m)) → IsNormal sig m

theorem TrInv.nil : TrInv [] [] where
  shape := rfl
  wit := ⟨[], [], [], {
      dom_fresh := fun h => absurd h List.not_mem_nil
      dom_clean := fun h => absurd h List.not_mem_nil
      img := fun h => absurd h List.not_mem_nil
      func := fun h => absurd h List.not_mem_nil
      inj := fun h => absurd h List.not_mem_nil
      key_fresh := fun h => absurd h List.not_mem_nil
      bad_fresh := fun h => absurd h List.not_mem_nil },
    by simp, by simp, by simp, by simp, CorrL.nil, by simp [frameE]⟩
  normL := ⟨by simp [frameE], by simp⟩
  normR := ⟨by simp [frameE], by simp⟩

theorem st_of_bind {es : List Ent} {h : Nat} {f : LFact Fact} (hb : es[h]?.bind Entry.st? = some f) :
    es[h]? = some (.st f) := by
  cases he : es[h]? with
  | none => rw [he] at hb; cases hb
  | some e =>
    rw [he] at hb
    cases e <;> simp_all [Entry.st?]

/-- The premises of `gen`: none. -/
theorem gen_checks_left {σ : left.gen.Vars} {hs : List Nat} {es : List Ent} :
    left.gen.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, -⟩
    simpa [left.gen] using hl
  · rintro rfl
    simp [left.gen, checkOK]

theorem gen_checks_right {σ : right.gen.Vars} {hs : List Nat} {es : List Ent} :
    right.gen.checksAt σ hs es ↔ hs = [] := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, -⟩
    simpa [right.gen] using hl
  · rintro rfl
    simp [right.gen, checkOK]

/-- The premises of `enc`: the key fact and an input. -/
theorem enc_checks_left {σ : left.enc.Vars} {hs : List Nat} {es : List Ent} :
    left.enc.checksAt σ hs es ↔ ∃ h1 h2, hs = [h1, h2] ∧ es[h1]? = some (.st (.user (.Key σ.k))) ∧
      es[h2]? = some (.st (.In σ.x)) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h1, h2], _ =>
      simp only [left.enc, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h1, h2, rfl, st_of_bind hc.1, st_of_bind hc.2⟩
  · rintro ⟨h1, h2, rfl, ha, hb⟩
    refine ⟨rfl, ?_⟩
    simp [left.enc, checkOK, ha, hb, Entry.st?, Prem.fact]

theorem enc_checks_right {σ : right.enc.Vars} {hs : List Nat} {es : List Ent} :
    right.enc.checksAt σ hs es ↔ ∃ h1 h2, hs = [h1, h2] ∧ es[h1]? = some (.st (.user (.Key σ.k))) ∧
      es[h2]? = some (.st (.In σ.x)) := by
  unfold Rule.checksAt
  constructor
  · rintro ⟨hl, hc⟩
    match hs, hl with
    | [h1, h2], _ =>
      simp only [right.enc, checkOK, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq, Prem.fact] at hc
      exact ⟨h1, h2, rfl, st_of_bind hc.1, st_of_bind hc.2⟩
  · rintro ⟨h1, h2, rfl, ha, hb⟩
    refine ⟨rfl, ?_⟩
    simp [right.enc, checkOK, ha, hb, Entry.st?, Prem.fact]

/-- The event of `gen` and of `enc`. -/
def genInst : RuleInstance Action := { rule := "gen", actions := [], linear := [], persistent := [] }
def encInst (h1 h2 : Nat) : RuleInstance Action :=
  { rule := "enc", actions := [], linear := [h2], persistent := [h1] }

theorem gen_okAt_left (σ : left.gen.Vars) (L : Nat) :
    left.gen.okAt σ [] L = [.rnd 32, .ev genInst, .st (.user (.Key (freshValue L 32))),
      .net (Tamarin.app sig "pk" [freshValue L 32])] := by
  simp [Rule.okAt, okEntries, Rule.instAt, mkInstance, left.gen, genInst, freshVec_get]

theorem gen_okAt_right (σ : right.gen.Vars) (L : Nat) :
    right.gen.okAt σ [] L = [.rnd 32, .ev genInst, .st (.user (.Key (freshValue L 32))),
      .net (Tamarin.app sig "pk" [freshValue L 32])] := by
  simp [Rule.okAt, okEntries, Rule.instAt, mkInstance, right.gen, genInst, freshVec_get]

theorem enc_okAt_left (σ : left.enc.Vars) (h1 h2 L : Nat) :
    left.enc.okAt σ [h1, h2] L = [.rnd 32, .rnd 32, .ev (encInst h1 h2), .net (freshValue L 32)] := by
  simp [Rule.okAt, okEntries, Rule.instAt, mkInstance, left.enc, encInst, freshVec_get, Prem.isLinear]

theorem enc_okAt_right (σ : right.enc.Vars) (h1 h2 L : Nat) :
    right.enc.okAt σ [h1, h2] L = [.rnd 32, .rnd 32, .ev (encInst h1 h2),
      .net (Tamarin.app sig "penc" [σ.x, Tamarin.app sig "pk" [σ.k], freshValue (L + 1) 32])] := by
  simp [Rule.okAt, okEntries, Rule.instAt, mkInstance, right.enc, encInst, freshVec_get, Prem.isLinear]

end Traces

/-! ## The relation is preserved by matching steps -/

section Preserve

theorem getElem?_append_cases {α : Type} {l new : List α} {i : Nat} {x : α} (h : (l ++ new)[i]? = some x) :
    l[i]? = some x ∨ x ∈ new := by
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at h
    exact .inl h
  · rw [List.getElem?_append_right (by omega)] at h
    exact .inr (List.mem_of_getElem? h)

theorem CorrL.append {θ : Bytes → Bytes → Prop} {as bs as' bs' : List Bytes} (h : CorrL θ as bs)
    (h' : CorrL θ as' bs') : CorrL θ (as ++ as') (bs ++ bs') := by
  induction as generalizing bs with
  | nil => obtain rfl := h.nil_left; simpa using h'
  | cons a as ih =>
    obtain ⟨b, bs0, rfl, hab, hrest⟩ := h.cons_left
    exact CorrL.cons hab (ih hrest)

theorem CorrL.extend {θ θ' : Bytes → Bytes → Prop} {as bs : List Bytes} (h : CorrL θ as bs)
    (hsub : ∀ x y, θ x y → θ' x y) (hnew : ∀ a ∈ as, ∀ x y, θ' x y → θ x y ∨ ¬ Occurs x a) :
    CorrL θ' as bs :=
  ⟨h.1, fun i hi hi' => (h.2 i hi hi').extend hsub (hnew _ (List.getElem_mem _))⟩

theorem fresh_isFresh (t s : Nat) : isFresh (freshValue t s) = true := by
  simp [isFresh, freshValue, BytesView.view?_pack]

theorem fresh_ne {t t' s s' : Nat} (h : t ≠ t') : freshValue t s ≠ freshValue t' s' :=
  fun he => h (freshValue_inj₂ he).1

/-- A value whose fresh atoms are older than `L` does not contain the fresh value of time `L`. -/
theorem not_occurs_young {a : Bytes} {L : Nat} (h : ∀ t s, Occurs (freshValue t s) a → t < L) (s : Nat) :
    ¬ Occurs (freshValue L s) a := fun ho => Nat.lt_irrefl _ (h L s ho)

theorem TrInv.length {esL esR : List Ent} (h : TrInv esL esR) : esR.length = esL.length := by
  have := congrArg List.length h.shape
  simpa using this.symm

theorem TrInv.fresh {esL esR : List Ent} (h : TrInv esL esR) (s : Nat) :
    TrInv (esL ++ [.rnd s, .net (freshValue esL.length s)]) (esR ++ [.rnd s, .net (freshValue esR.length s)]) := by
  rw [h.length]
  obtain ⟨encs, ks, bs, hG, hencs, hks, hbs, hkey, hcorr, hcl⟩ := h.wit
  have hdom : ∀ b, ¬ θOf encs (freshValue esL.length s) b := by
    intro b hb
    obtain ⟨t, he, ht⟩ := hencs _ hb
    exact fresh_ne (Nat.ne_of_gt ht) he
  refine ⟨by simp [h.shape, shapeOf], ⟨encs, ks, bs, hG, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp; obtain ⟨t, he, ht⟩ := hencs p hp; exact ⟨t, he, by simp; omega⟩
  · intro k hk; obtain ⟨t, he, ht⟩ := hks k hk; exact ⟨t, he, by simp; omega⟩
  · intro r hr; obtain ⟨t, he, ht⟩ := hbs r hr; exact ⟨t, he, by simp; omega⟩
  · intro i k hi
    rcases getElem?_append_cases hi with hi | hi
    · exact hkey i k hi
    · simp at hi
  · simp only [frameE_append]
    refine hcorr.append (CorrL.cons (.atom (fresh_view _ _) hdom) CorrL.nil)
  · simp only [frameE_append]
    intro a ha
    simp only [frameE, List.filterMap_cons, List.filterMap_nil, Entry.net?, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl
    · obtain ⟨hc, hy⟩ := hcl a ha
      exact ⟨hc, fun t s' ho => by have := hy t s' ho; simp; omega⟩
    · refine ⟨.atom (fresh_view _ _) ?_ ?_, ?_⟩
      · intro hb; obtain ⟨t, he, ht⟩ := hbs _ hb; exact fresh_ne (Nat.ne_of_gt ht) he
      · intro hk; obtain ⟨t, he, ht⟩ := hks _ hk; exact fresh_ne (Nat.ne_of_gt ht) he
      · intro t s' ho
        have := (freshValue_inj₂ (ho.of_atom (fresh_view _ _))).1
        simp; omega
  · refine ⟨?_, ?_⟩
    · intro a ha
      rw [frameE_append] at ha
      simp only [frameE, List.filterMap_cons, List.filterMap_nil, Entry.net?,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact h.normL.1 a ha
      · exact .fresh _ (fresh_isFresh _ _)
    · intro i m hi
      rcases getElem?_append_cases hi with hi | hi
      · exact h.normL.2 i m hi
      · simp at hi
  · refine ⟨?_, ?_⟩
    · intro a ha
      rw [frameE_append] at ha
      simp only [frameE, List.filterMap_cons, List.filterMap_nil, Entry.net?,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact h.normR.1 a ha
      · exact .fresh _ (fresh_isFresh _ _)
    · intro i m hi
      rcases getElem?_append_cases hi with hi | hi
      · exact h.normR.2 i m hi
      · simp at hi

theorem TrInv.send {esL esR : List Ent} (h : TrInv esL esR) {vs : List Seen} (hn : NetOnly vs)
    {ρ : Recipe} {mL mR : Bytes}
    (hL : ρ.eval sig (viewE esL vs) = some mL) (hR : ρ.eval sig (viewE esR vs) = some mR) :
    TrInv (esL ++ [.ev (isendInst mL), .st (.In mL)]) (esR ++ [.ev (isendInst mR), .st (.In mR)]) := by
  obtain ⟨encs, ks, bs, hG, hencs, hks, hbs, hkey, hcorr, hcl⟩ := h.wit
  have hfr : ∀ (m : Bytes), frameE (esL ++ [.ev (isendInst (A := Action) m), .st (.In m)] : List Ent) = frameE esL := by
    intro m; simp [frameE_append, frameE, Entry.net?]
  have hfr' : ∀ (m : Bytes), frameE (esR ++ [.ev (isendInst (A := Action) m), .st (.In m)] : List Ent) = frameE esR := by
    intro m; simp [frameE_append, frameE, Entry.net?]
  refine ⟨by simp [h.shape, shapeOf, isendInst], ⟨encs, ks, bs, hG, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp; obtain ⟨t, he, ht⟩ := hencs p hp; exact ⟨t, he, by simp; omega⟩
  · intro k hk; obtain ⟨t, he, ht⟩ := hks k hk; exact ⟨t, he, by simp; omega⟩
  · intro r hr; obtain ⟨t, he, ht⟩ := hbs r hr; exact ⟨t, he, by simp; omega⟩
  · intro i k hi
    rcases getElem?_append_cases hi with hi | hi
    · exact hkey i k hi
    · simp at hi
  · rw [hfr, hfr']; exact hcorr
  · rw [hfr]
    intro a ha
    obtain ⟨hc, hy⟩ := hcl a ha
    exact ⟨hc, fun t s' ho => by have := hy t s' ho; simp; omega⟩
  · refine ⟨by rw [hfr]; exact h.normL.1, ?_⟩
    intro i m hi
    rcases getElem?_append_cases hi with hi | hi
    · exact h.normL.2 i m hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Entry.st.injEq,
        LFact.In.injEq] at hi
      subst hi
      exact eval_normal (fun b hb => h.normL.1 b (viewOf_mem hn hb)) ρ _ hL
  · refine ⟨by rw [hfr']; exact h.normR.1, ?_⟩
    intro i m hi
    rcases getElem?_append_cases hi with hi | hi
    · exact h.normR.2 i m hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Entry.st.injEq,
        LFact.In.injEq] at hi
      subst hi
      exact eval_normal (fun b hb => h.normR.1 b (viewOf_mem hn hb)) ρ _ hR

theorem hasSym_pk : sig.hasSym "pk" 1 = true := by decide
theorem hasSym_penc : sig.hasSym "penc" 3 = true := by decide

theorem app_pk (k : Bytes) : Tamarin.app sig "pk" [k] = nd "pk" [k] :=
  app_of_not_redex (by
    intro r hr
    rcases hr with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1 (by decide))

theorem app_penc (x p r : Bytes) : Tamarin.app sig "penc" [x, p, r] = nd "penc" [x, p, r] :=
  app_of_not_redex (by
    intro r hr
    rcases hr with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact absurd h1 (by decide))

theorem frameE_net (m : Bytes) : frameE ([.net m] : List Ent) = [m] := rfl

theorem TrInv.gen {esL esR : List Ent} (h : TrInv esL esR) (σL : left.gen.Vars) (σR : right.gen.Vars) :
    TrInv (esL ++ left.gen.okAt σL [] esL.length) (esR ++ right.gen.okAt σR [] esR.length) := by
  rw [gen_okAt_left, gen_okAt_right, h.length]
  obtain ⟨encs, ks, bs, hG, hencs, hks, hbs, hkey, hcorr, hcl⟩ := h.wit
  have hold : ∀ {x : Bytes} {L' : Nat}, (∃ t, x = freshValue t 32 ∧ t < esL.length) →
      x ≠ freshValue esL.length 32 := by
    rintro x L' ⟨t, rfl, ht⟩
    exact fresh_ne (Nat.ne_of_lt ht)
  have hdomk : ∀ b, ¬ θOf encs (freshValue esL.length 32) b := by
    intro b hb
    obtain ⟨t, he, ht⟩ := hencs _ hb
    exact fresh_ne (Nat.ne_of_gt ht) he
  have hG' : Good (θOf encs) (SOf (ks ++ [freshValue esL.length 32]) bs) := {
    dom_fresh := hG.dom_fresh
    dom_clean := fun {a b} hab => by
      refine ⟨(hG.dom_clean hab).1, ?_⟩
      show ¬ a ∈ ks ++ [freshValue esL.length 32]
      rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨(hG.dom_clean hab).2, hold (L' := 0) (hencs _ hab)⟩
    img := fun hab => by
      obtain ⟨x, k', r, he, hk', hr⟩ := hG.img hab
      exact ⟨x, k', r, he, List.mem_append_left _ hk', hr⟩
    func := hG.func
    inj := hG.inj
    key_fresh := fun {k} hk => by
      rcases List.mem_append.1 hk with hk | hk
      · exact hG.key_fresh hk
      · exact ⟨_, _, List.mem_singleton.1 hk⟩
    bad_fresh := hG.bad_fresh }
  rw [app_pk]
  refine ⟨by simp [h.shape, shapeOf, genInst], ⟨encs, ks ++ [freshValue esL.length 32], bs, hG', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp; obtain ⟨t, he, ht⟩ := hencs p hp; exact ⟨t, he, by simp; omega⟩
  · intro k hk
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨t, he, ht⟩ := hks k hk; exact ⟨t, he, by simp; omega⟩
    · exact ⟨esL.length, List.mem_singleton.1 hk, by simp⟩
  · intro r hr; obtain ⟨t, he, ht⟩ := hbs r hr; exact ⟨t, he, by simp; omega⟩
  · intro i k hi
    rcases getElem?_append_cases hi with hi | hi
    · exact List.mem_append_left _ (hkey i k hi)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Entry.st.injEq,
        LFact.user.injEq, Fact.Key.injEq] at hi
      rw [hi]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  · have hfr : frameE ([.rnd 32, .ev genInst, .st (.user (.Key (freshValue esL.length 32))),
        .net (nd "pk" [freshValue esL.length 32])] : List Ent) = [nd "pk" [freshValue esL.length 32]] := rfl
    rw [frameE_append, frameE_append, hfr]
    have hpk : Corr (θOf encs) (nd "pk" [freshValue esL.length 32]) (nd "pk" [freshValue esL.length 32]) := by
      have hc := CorrL.cons (.atom (fresh_view _ _) hdomk) (CorrL.nil (θ := θOf encs))
      exact .node hc.1 hc.2
    exact hcorr.append (CorrL.cons hpk CorrL.nil)
  · simp only [frameE_append]
    intro a ha
    simp only [frameE, List.filterMap_cons, List.filterMap_nil, Entry.net?, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, Option.some.injEq] at ha
    rcases ha with ha | rfl
    · obtain ⟨hc, hy⟩ := hcl a ha
      refine ⟨hc.extend (fun x hx => List.mem_append_left _ hx) (fun x hx => .inl hx) ?_,
        fun t s' ho => by have := hy t s' ho; simp; omega⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl hx
      · rw [List.mem_singleton.1 hx]
        exact .inr (not_occurs_young hy 32)
    · refine ⟨.pk (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
      intro t s' ho
      obtain ⟨b, hb, hob⟩ := ho.of_node (fresh_view _ _)
      rw [List.mem_singleton.1 hb] at hob
      have := (freshValue_inj₂ (hob.of_atom (fresh_view _ _))).1
      simp; omega
  · refine ⟨?_, ?_⟩
    · intro a ha
      rw [frameE_append] at ha
      simp only [frameE, List.filterMap_cons, List.filterMap_nil, Entry.net?, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact h.normL.1 a ha
      · rw [← app_pk]
        exact .app "pk" _ hasSym_pk (by simpa using IsNormal.fresh _ (fresh_isFresh _ _))
    · intro i m hi
      rcases getElem?_append_cases hi with hi | hi
      · exact h.normL.2 i m hi
      · simp at hi
  · refine ⟨?_, ?_⟩
    · intro a ha
      rw [frameE_append] at ha
      simp only [frameE, List.filterMap_cons, List.filterMap_nil, Entry.net?, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl
      · exact h.normR.1 a ha
      · rw [← app_pk]
        exact .app "pk" _ hasSym_pk (by simpa using IsNormal.fresh _ (fresh_isFresh _ _))
    · intro i m hi
      rcases getElem?_append_cases hi with hi | hi
      · exact h.normR.2 i m hi
      · simp at hi

theorem TrInv.enc {esL esR : List Ent} (h : TrInv esL esR) {σL : left.enc.Vars} {σR : right.enc.Vars}
    {h1 h2 : Nat} (hkL : esL[h1]? = some (.st (.user (.Key σL.k))))
    (hkR : esR[h1]? = some (.st (.user (.Key σR.k)))) (hxR : esR[h2]? = some (.st (.In σR.x))) :
    TrInv (esL ++ left.enc.okAt σL [h1, h2] esL.length) (esR ++ right.enc.okAt σR [h1, h2] esR.length) := by
  rw [enc_okAt_left, enc_okAt_right, h.length]
  obtain ⟨encs, ks, bs, hG, hencs, hks, hbs, hkey, hcorr, hcl⟩ := h.wit
  have hkk : σR.k = σL.k := by
    have := shape_user h.shape hkL
    rw [hkR] at this
    simpa using this
  have hkks : σR.k ∈ ks := hkk ▸ hkey h1 σL.k hkL
  -- The new output on each side, and the new pair of `θ`.
  have himg : Tamarin.app sig "penc" [σR.x, Tamarin.app sig "pk" [σR.k], freshValue (esL.length + 1) 32] =
      nd "penc" [σR.x, nd "pk" [σR.k], freshValue (esL.length + 1) 32] := by
    rw [app_pk, app_penc]
  rw [himg]
  generalize hr1 : freshValue esL.length 32 = r1
  generalize hr2 : freshValue (esL.length + 1) 32 = r2
  generalize hb : nd "penc" [σR.x, nd "pk" [σR.k], r2] = img
  have hold : ∀ {x : Bytes} {T : Nat}, (∃ t, x = freshValue t 32 ∧ t < esL.length) → esL.length ≤ T →
      x ≠ freshValue T 32 := by
    rintro x T ⟨t, rfl, ht⟩ hT
    exact fresh_ne (by omega)
  have hr1old : ∀ x, (∃ t, x = freshValue t 32 ∧ t < esL.length) → x ≠ r1 :=
    fun x hx => hr1 ▸ hold hx (Nat.le_refl _)
  have hr2old : ∀ x, (∃ t, x = freshValue t 32 ∧ t < esL.length) → x ≠ r2 :=
    fun x hx => hr2 ▸ hold hx (Nat.le_succ _)
  have hr12 : r1 ≠ r2 := by rw [← hr1, ← hr2]; exact fresh_ne (by omega)
  have hr1view : r1.view? AppF = none := hr1 ▸ fresh_view _ _
  have hr2view : r2.view? AppF = none := hr2 ▸ fresh_view _ _
  have hG' : Good (θOf (encs ++ [(r1, img)])) (SOf ks (bs ++ [r2])) := {
    dom_fresh := fun {a b} hab => by
      rcases List.mem_append.1 hab with hab | hab
      · exact hG.dom_fresh hab
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab
        rw [hab.1, ← hr1]
        exact ⟨_, _, rfl⟩
    dom_clean := fun {a b} hab => by
      show ¬ a ∈ bs ++ [r2] ∧ ¬ a ∈ ks
      rw [List.mem_append, List.mem_singleton, not_or]
      rcases List.mem_append.1 hab with hab | hab
      · exact ⟨⟨(hG.dom_clean hab).1, hr2old a (hencs _ hab)⟩, (hG.dom_clean hab).2⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab
        rw [hab.1]
        exact ⟨⟨fun hm => hr1old r1 (hbs _ hm) rfl, hr12⟩, fun hm => hr1old r1 (hks _ hm) rfl⟩
    img := fun {a b} hab => by
      rcases List.mem_append.1 hab with hab | hab
      · obtain ⟨x, k', r, he, hk', hr⟩ := hG.img hab
        exact ⟨x, k', r, he, hk', List.mem_append_left _ hr⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab
        rw [hab.2, ← hb]
        exact ⟨_, _, _, rfl, hkks, List.mem_append_right _ (List.mem_singleton_self _)⟩
    func := fun {a b b'} hab hab' => by
      rcases List.mem_append.1 hab with hab | hab <;> rcases List.mem_append.1 hab' with hab' | hab'
      · exact hG.func hab hab'
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab'
        exact absurd hab'.1 (hr1old a (hencs _ hab))
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab
        exact absurd hab.1 (hr1old a (hencs _ hab'))
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab hab'
        rw [hab.2, hab'.2]
    inj := fun {a a' b} hab hab' => by
      -- the new image has the new bad randomness `r2`, which no old image has
      have himg_old : ∀ {c}, (c, img) ∈ encs → False := by
        intro c hc
        obtain ⟨x, k', r, he, -, hr⟩ := hG.img hc
        rw [← hb] at he
        obtain ⟨-, he⟩ := node_inj he
        simp only [List.cons.injEq, and_true] at he
        exact hr2old r (hbs _ hr) he.2.2.symm
      rcases List.mem_append.1 hab with hab | hab <;> rcases List.mem_append.1 hab' with hab' | hab'
      · exact hG.inj hab hab'
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab'
        rw [hab'.2] at hab
        exact (himg_old hab).elim
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab
        rw [hab.2] at hab'
        exact (himg_old hab').elim
      · simp only [List.mem_singleton, Prod.mk.injEq] at hab hab'
        rw [hab.1, hab'.1]
    key_fresh := hG.key_fresh
    bad_fresh := fun {r} hr => by
      rcases List.mem_append.1 hr with hr | hr
      · exact hG.bad_fresh hr
      · rw [List.mem_singleton.1 hr, ← hr2]
        exact ⟨_, _, rfl⟩ }
  have hfrL : frameE ([.rnd 32, .rnd 32, .ev (encInst h1 h2), .net r1] : List Ent) = [r1] := rfl
  have hfrR : frameE ([.rnd 32, .rnd 32, .ev (encInst h1 h2), .net img] : List Ent) = [img] := rfl
  refine ⟨by simp [h.shape, shapeOf, encInst], ⟨encs ++ [(r1, img)], ks, bs ++ [r2], hG', ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨t, he, ht⟩ := hencs p hp; exact ⟨t, he, by simp; omega⟩
    · rw [List.mem_singleton.1 hp, ← hr1]; exact ⟨esL.length, rfl, by simp⟩
  · intro k hk; obtain ⟨t, he, ht⟩ := hks k hk; exact ⟨t, he, by simp; omega⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨t, he, ht⟩ := hbs r hr; exact ⟨t, he, by simp; omega⟩
    · rw [List.mem_singleton.1 hr, ← hr2]; exact ⟨esL.length + 1, rfl, by simp⟩
  · intro i k hi
    rcases getElem?_append_cases hi with hi | hi
    · exact hkey i k hi
    · simp at hi
  · rw [frameE_append, frameE_append, hfrL, hfrR]
    refine (hcorr.extend (fun x y hxy => List.mem_append_left _ hxy) ?_).append
      (CorrL.cons (.sub (List.mem_append_right _ (List.mem_singleton_self _))) CorrL.nil)
    intro a ha x y hxy
    rcases List.mem_append.1 hxy with hxy | hxy
    · exact .inl hxy
    · simp only [List.mem_singleton, Prod.mk.injEq] at hxy
      rw [hxy.1, ← hr1]
      exact .inr (not_occurs_young (hcl a ha).2 32)
  · rw [frameE_append, hfrL]
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨hc, hy⟩ := hcl a ha
      refine ⟨hc.extend (fun x hx => hx) ?_ (fun x hx => .inl hx), fun t s' ho => by have := hy t s' ho; simp; omega⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl hx
      · rw [List.mem_singleton.1 hx, ← hr2]
        exact .inr (fun ho => by have := hy _ _ ho; omega)
    · rw [List.mem_singleton.1 ha]
      refine ⟨.atom hr1view ?_ ?_, ?_⟩
      · show ¬ r1 ∈ bs ++ [r2]
        rw [List.mem_append, List.mem_singleton, not_or]
        exact ⟨fun hm => hr1old r1 (hbs _ hm) rfl, hr12⟩
      · show ¬ r1 ∈ ks
        exact fun hm => hr1old r1 (hks _ hm) rfl
      · intro t s' ho
        rw [← hr1] at ho
        have := (freshValue_inj₂ (ho.of_atom (fresh_view _ _))).1
        simp; omega
  · refine ⟨?_, ?_⟩
    · rw [frameE_append, hfrL]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h.normL.1 a ha
      · rw [List.mem_singleton.1 ha, ← hr1]
        exact .fresh _ (fresh_isFresh _ _)
    · intro i m hi
      rcases getElem?_append_cases hi with hi | hi
      · exact h.normL.2 i m hi
      · simp at hi
  · refine ⟨?_, ?_⟩
    · rw [frameE_append, hfrR]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h.normR.1 a ha
      · rw [List.mem_singleton.1 ha, ← hb, ← hr2, ← app_pk, ← app_penc]
        refine .app "penc" _ hasSym_penc ?_
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact h.normR.2 h2 _ hxR
        · obtain ⟨t, s', he⟩ := hG.key_fresh hkks
          refine .app "pk" _ hasSym_pk ?_
          intro z hz
          rw [List.mem_singleton.1 hz, he]
          exact .fresh _ (fresh_isFresh _ _)
        · exact .fresh _ (fresh_isFresh _ _)
    · intro i m hi
      rcases getElem?_append_cases hi with hi | hi
      · exact h.normR.2 i m hi
      · simp at hi

end Preserve

/-! ## Lockstep equivalence, hence observational equivalence -/

/-- The two frames have the same length. -/
theorem TrInv.frame_length {esL esR : List Ent} (h : TrInv esL esR) :
    (frameE esL).length = (frameE esR).length := by
  obtain ⟨_, _, _, _, _, _, _, _, hcorr, _⟩ := h.wit
  exact hcorr.1

/-- **Lockstep equivalence** (notion (c)) of the two sides of `probEnc`: the traces are related
    by `TrInv`, and the environment's views take the same network messages (the views
    correspond because the frames do). -/
theorem lockstep :
    Tamarin.Diff.LockstepEquivalence sig left.rules left.Restrictions right.rules right.Restrictions := by
  refine lockstep_of_entries trace_disjoint (fun esL vsL esR vsR => TrInv esL esR ∧ vsL = vsR ∧ NetOnly vsL)
    ⟨TrInv.nil, rfl, NetOnly.nil⟩ ?_ ?_
  · rintro esL vsL esR _ ⟨h, rfl, hn⟩ l esL' vsL' hL
    cases hL with
    | fresh s hlin _ =>
      have hI := h.fresh s
      exact ⟨_, _, .fresh esR vsL s (linearE_of_shape hI.shape hlin) trivial, hI, by rw [h.frame_length],
        hn.append_net _⟩
    | send ρ mL hm hlin _ =>
      obtain ⟨encs, ks, bs, hG, -, -, -, -, hcorr, hcl⟩ := h.wit
      have hvc : CorrL (θOf encs) (viewE esL vsL) (viewE esR vsL) := viewOf_pointwise hcorr.1 hcorr.2 hn
      have hoc := eval_corr hG hvc (fun a ha => (hcl a (viewOf_mem hn ha)).1) ρ
      rw [hm] at hoc
      cases hmR : ρ.eval sig (viewE esR vsL) with
      | none => rw [hmR] at hoc; simp [OCorr] at hoc
      | some mR =>
        have hI := h.send hn hm hmR
        exact ⟨_, _, .send esR vsL ρ mR hmR (linearE_of_shape hI.shape hlin) trivial, hI, rfl, hn⟩
    | test ρ₁ ρ₂ h1 h2 hlin _ =>
      obtain ⟨encs, ks, bs, hG, -, -, -, -, hcorr, hcl⟩ := h.wit
      have hvc : CorrL (θOf encs) (viewE esL vsL) (viewE esR vsL) := viewOf_pointwise hcorr.1 hcorr.2 hn
      have ht := (test_iff hG hvc (fun a ha => (hcl a (viewOf_mem hn ha)).1) ρ₁ ρ₂).1 ⟨h1, h2⟩
      exact ⟨esR, vsL, .test esR vsL ρ₁ ρ₂ ht.1 ht.2 (linearE_of_shape h.shape hlin) trivial, h, rfl, hn⟩
    | recv i hi hni =>
      exact ⟨esR, _, .recv esR vsL i (h.frame_length ▸ hi) hni, h, rfl, hn.append_net i⟩
    | elem ρ x m hx hm => exact absurd hm (not_mem_elems sig_multiset)
    | rule j σ hs hwf hc hlin _ =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hwf, hc, hlin with
      | 0, hj, σ, hwf, hc, hlin =>
        change left.gen.checksAt σ hs esL at hc
        obtain rfl := gen_checks_left.1 hc
        have hI := h.gen σ ⟨⟩
        exact ⟨_, _, StepE.rule (rules := right.rules) esR vsL ⟨0, by decide⟩ (⟨⟩ : right.gen.Vars) [] trivial
          (gen_checks_right.2 rfl) (linearE_of_shape hI.shape hlin) trivial, hI, rfl, hn⟩
      | 1, hj, σ, hwf, hc, hlin =>
        change left.enc.checksAt σ hs esL at hc
        obtain ⟨h1, h2, rfl, hk, hx⟩ := enc_checks_left.1 hc
        have hkR := shape_user h.shape hk
        obtain ⟨mR, hxR⟩ := shape_inp h.shape hx
        have hI := h.enc (σR := ⟨σ.k, mR⟩) hk hkR hxR
        have hwfR : right.enc.wf ⟨σ.k, mR⟩ := ⟨hwf.1, h.normR.2 h2 mR hxR⟩
        exact ⟨_, _, StepE.rule (rules := right.rules) esR vsL ⟨1, by decide⟩ (⟨σ.k, mR⟩ : right.enc.Vars) [h1, h2] hwfR
          (enc_checks_right.2 ⟨h1, h2, rfl, hkR, hxR⟩) (linearE_of_shape hI.shape hlin) trivial, hI, rfl, hn⟩
      | n + 2, hj, _, _, _, _ => exact absurd hj (by simp)
  · rintro esL vsL esR _ ⟨h, rfl, hn⟩ l esR' vsR' hR
    cases hR with
    | fresh s hlin _ =>
      have hI := h.fresh s
      exact ⟨_, _, .fresh esL vsL s (linearE_of_shape hI.shape.symm hlin) trivial, hI, by rw [h.frame_length],
        hn.append_net _⟩
    | send ρ mR hm hlin _ =>
      obtain ⟨encs, ks, bs, hG, -, -, -, -, hcorr, hcl⟩ := h.wit
      have hvc : CorrL (θOf encs) (viewE esL vsL) (viewE esR vsL) := viewOf_pointwise hcorr.1 hcorr.2 hn
      have hoc := eval_corr hG hvc (fun a ha => (hcl a (viewOf_mem hn ha)).1) ρ
      rw [hm] at hoc
      cases hmL : ρ.eval sig (viewE esL vsL) with
      | none => rw [hmL] at hoc; simp [OCorr] at hoc
      | some mL =>
        have hI := h.send hn hmL hm
        exact ⟨_, _, .send esL vsL ρ mL hmL (linearE_of_shape hI.shape.symm hlin) trivial, hI, rfl, hn⟩
    | test ρ₁ ρ₂ h1 h2 hlin _ =>
      obtain ⟨encs, ks, bs, hG, -, -, -, -, hcorr, hcl⟩ := h.wit
      have hvc : CorrL (θOf encs) (viewE esL vsL) (viewE esR vsL) := viewOf_pointwise hcorr.1 hcorr.2 hn
      have ht := (test_iff hG hvc (fun a ha => (hcl a (viewOf_mem hn ha)).1) ρ₁ ρ₂).2 ⟨h1, h2⟩
      exact ⟨esL, vsL, .test esL vsL ρ₁ ρ₂ ht.1 ht.2 (linearE_of_shape h.shape.symm hlin) trivial, h, rfl, hn⟩
    | recv i hi hni =>
      exact ⟨esL, _, .recv esL vsL i (h.frame_length ▸ hi) hni, h, rfl, hn.append_net i⟩
    | elem ρ x m hx hm => exact absurd hm (not_mem_elems sig_multiset)
    | rule j σ hs hwf hc hlin _ =>
      obtain ⟨jv, hj⟩ := j
      match jv, hj, σ, hwf, hc, hlin with
      | 0, hj, σ, hwf, hc, hlin =>
        change right.gen.checksAt σ hs esR at hc
        obtain rfl := gen_checks_right.1 hc
        have hI := h.gen ⟨⟩ σ
        exact ⟨_, _, StepE.rule (rules := left.rules) esL vsL ⟨0, by decide⟩ (⟨⟩ : left.gen.Vars) [] trivial
          (gen_checks_left.2 rfl) (linearE_of_shape hI.shape.symm hlin) trivial, hI, rfl, hn⟩
      | 1, hj, σ, hwf, hc, hlin =>
        change right.enc.checksAt σ hs esR at hc
        obtain ⟨h1, h2, rfl, hk, hx⟩ := enc_checks_right.1 hc
        have hkL := shape_user h.shape.symm hk
        obtain ⟨mL, hxL⟩ := shape_inp h.shape.symm hx
        have hI := h.enc (σL := ⟨σ.k, mL⟩) hkL hk hx
        have hwfL : left.enc.wf ⟨σ.k, mL⟩ := ⟨hwf.1, h.normL.2 h2 mL hxL⟩
        exact ⟨_, _, StepE.rule (rules := left.rules) esL vsL ⟨1, by decide⟩ (⟨σ.k, mL⟩ : left.enc.Vars) [h1, h2] hwfL
          (enc_checks_left.2 ⟨h1, h2, rfl, hkL, hxL⟩) (linearE_of_shape hI.shape.symm hlin) trivial, hI, rfl, hn⟩
      | n + 2, hj, _, _, _, _ => exact absurd hj (by simp)

/-- **Observational equivalence of `probEnc`** (Tamarin's `diffLemma Observational_equivalence`,
    which Tamarin verifies in 75 steps): statement (a), through lockstep equivalence (c). -/
theorem Observational_equivalence_proof : Observational_equivalence :=
  lockstep.observational

end MacroDiffprobEnc
