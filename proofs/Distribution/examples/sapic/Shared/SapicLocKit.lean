/-
  Helpers for the proofs of the SAPIC location lemmas that need secrecy (`feature-locations/SOC`,
  `licensing`; design document §14 item 31, D148, D203).

  As in `SapicXKit`, the lemmas are proven on the attacker's knowledge itself, DyLean's least
  fixpoint, with an invariant that the messages on the network have and the attacker's rules keep.
  Here the invariant is a property `Q` of every **visible** subterm of a known value
  (`VisInv H Q`): the subterms that the attacker could extract. A node `f(args)` with `H f args`
  hides its arguments, e.g. `senc(m, k)` with a secret key `k`, `aenc(m, pk(sk))` with a secret
  `sk`, and the arguments of symbols that no equation takes apart (`pk`, `prog`, …). In Tamarin
  terms: the secrecy invariant of a key whose secrecy depends on another message (a session key is
  secret iff the party at `<'loc', pkV>` that generated it received an honest verifier's `pkV`),
  together with the reports' invariant of `SapicXKit` (`rep` is private), as one invariant on the
  attacker's knowledge (`KU`), proven by induction on its deductions.

  The term lemmas are stated for the signatures of `SOC` and `licensing`, whose equations are
  pairs, `adec`, `sdec`, `check_rep` and `get_rep` (`LocSig`).
-/
import Distribution.examples.sapic.Shared.SapicXKit

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tamarin.SapicLoc

open DY Tamarin Tamarin.SapicX

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-! ## Visible subterms -/

/-- `s` is a visible subterm of `b`: `b` itself, or a visible subterm of an argument of `b`, if `H`
    does not hide `b`'s arguments. -/
inductive VisSub (H : String → List Bytes → Prop) (s : Bytes) : Bytes → Prop
  | refl : VisSub H s s
  | arg {b : Bytes} {f : String} {args : List Bytes} {a : Bytes} :
      b.view? AppF = some ⟨f, args⟩ → ¬ H f args → a ∈ args → VisSub H s a → VisSub H s b

/-- Every visible subterm of `b` satisfies `Q`. -/
def VisInv (H : String → List Bytes → Prop) (Q : Bytes → Prop) (b : Bytes) : Prop :=
  ∀ s, VisSub H s b → Q s

section Vis

variable {H : String → List Bytes → Prop} {Q : Bytes → Prop}

theorem VisInv.self {b : Bytes} (h : VisInv H Q b) : Q b := h b .refl

theorem VisInv.mono {Q' : Bytes → Prop} (hq : ∀ s, Q s → Q' s) {b : Bytes} (h : VisInv H Q b) :
    VisInv H Q' b := fun s hs => hq s (h s hs)

/-- A value that is no application (a name, a fresh value). -/
theorem visInv_atom {b : Bytes} (hb : b.view? AppF = none) (hq : Q b) : VisInv H Q b := by
  intro s hs
  cases hs with
  | refl => exact hq
  | arg hv _ _ _ => rw [hb] at hv; cases hv

/-- A node: itself, and its arguments unless it hides them. -/
theorem visInv_node {f : String} {args : List Bytes} (hq : Q (node f args))
    (h : ¬ H f args → ∀ a ∈ args, VisInv H Q a) : VisInv H Q (node f args) := by
  intro s hs
  generalize e : node f args = b at hs
  cases hs with
  | refl => exact e ▸ hq
  | arg hv hH ha hs' =>
    rw [← e, node_view] at hv
    simp only [Option.some.injEq, AppF.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact h hH _ ha s hs'

/-- An argument of a node that does not hide it. -/
theorem VisInv.arg {f : String} {args : List Bytes} (h : VisInv H Q (node f args)) (hH : ¬ H f args)
    {a : Bytes} (ha : a ∈ args) : VisInv H Q a :=
  fun s hs => h s (.arg (node_view f args) hH ha hs)

/-- An argument of an argument. -/
theorem VisInv.arg2 {f g : String} {args args' : List Bytes} (h : VisInv H Q (node f args))
    (hH : ¬ H f args) (ha : node g args' ∈ args) (hH' : ¬ H g args') {a : Bytes} (ha' : a ∈ args') :
    VisInv H Q a :=
  (h.arg hH ha).arg hH' ha'

end Vis

/-- A literal is no fresh value. -/
theorem lit_ne_fresh (hd : BytesDisjoint) (l : ByteArray) (t s : Nat) :
    (Literal.literalToBytes l : Bytes) ≠ freshValue t s := by
  intro he
  have := congrArg (fun b => (Literal.bytesToLiteral b : Option ByteArray)) he
  simp [Literal.bytesToLiteral_literalToBytes, hd.lit_rnd] at this

/-- A node is no fresh value. -/
theorem node_ne_fresh (hd : BytesDisjoint) (f : String) (args : List Bytes) (t s : Nat) :
    node f args ≠ freshValue t s := by
  intro he
  have := congrArg (fun b => b.view? AppF) he
  simp only [node_view, hd.app_rnd] at this
  cases this

/-! ## The equations of `SOC` and `licensing` -/

/-- Their equations, as the DSL orders them: pairs, `adec`, `check_rep`, `fst`, `get_rep`, `sdec`,
    `snd`. -/
def locRules : List Semantics.Equation :=
  [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
   ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩,
   ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩,
   ⟨.app "check_rep" [.app "rep" [.var 0, .var 1], .var 1], .var 0⟩,
   ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
   ⟨.app "get_rep" [.app "rep" [.var 0, .var 1]], .var 0⟩,
   ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩,
   ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩]

/-- A signature with these equations, a private `rep` and the destructor `check_rep`, without
    multisets, Diffie-Hellman, exclusive or and AC symbols. -/
structure LocSig (sig : Semantics.Signature) : Prop where
  rules : sig.rules = locRules
  ms : sig.multiset = false
  dh : sig.dh = false
  xor : sig.xor = false
  ac : sig.ac = []
  rep_priv : ∀ n, sig.isPublic "rep" n = false
  check_rep_destr : sig.destructors.contains "check_rep" = true

section Sig

variable {sig : Semantics.Signature} (hs : LocSig sig)
include hs

/-- No roles are needed here; `rewrite_transp2k` and `rewrite_transp2` are stated in a section with
    an `AppRoles` instance. -/
local instance : AppRoles := { role := fun _ => none }

theorem loc_mem_rules {r : Semantics.Equation} (h : r ∈ sig.rules) :
    r = ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩ ∨
    r = ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ ∨
    r = ⟨.app "check_rep" [.app "rep" [.var 0, .var 1], .var 1], .var 0⟩ ∨
    r = ⟨.app "get_rep" [.app "rep" [.var 0, .var 1]], .var 0⟩ ∨
    r = ⟨.app "sdec" [.app "senc" [.var 0, .var 1], .var 1], .var 0⟩ := by
  rw [hs.rules] at h
  simp only [locRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> simp [h]

/-- `f(args)` is a node, or an equation rewrites it. -/
theorem loc_app_cases (f : String) (args : List Bytes) :
    (sig.reduces f args = false ∧ Tamarin.app sig f args = node f args) ∨
    (∃ r ∈ sig.rules, r.rewrite? f args = some (Tamarin.app sig f args)) := by
  unfold Tamarin.app Semantics.Signature.reduces
  simp only [hs.ms, hs.dh, hs.xor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => left; simp [hs.ac]
  | some b =>
    right
    obtain ⟨r, hr, hrw⟩ := List.exists_of_findSome?_eq_some hfs
    exact ⟨r, hr, hrw⟩

/-- An equation that rewrites `f(args)` makes `sig.reduces f args` true. -/
theorem loc_reduces_of {r : Semantics.Equation} (hr : r ∈ sig.rules) {f : String} {args : List Bytes} {b : Bytes}
    (h : r.rewrite? f args = some b) : sig.reduces f args = true := by
  unfold Semantics.Signature.reduces
  cases hfs : sig.rules.findSome? (fun r => r.rewrite? f args) with
  | none => rw [List.findSome?_eq_none_iff] at hfs; rw [hfs r hr] at h; cases h
  | some _ => rfl

theorem loc_root_ne {r : Semantics.Equation} {g f : String} {ps : List Semantics.EquationTerm} {args : List Bytes} {b : Bytes}
    (hl : r.lhs = .app g ps) (h : r.rewrite? f args = some b) (hne : g ≠ f) : False :=
  hne (rewrite_root hl h)

/-- A symbol without an equation at its root builds a node. -/
theorem loc_app_node {f : String} (hf : f ∉ ["fst", "snd", "adec", "check_rep", "get_rep", "sdec"])
    (xs : List Bytes) : Tamarin.app sig f xs = node f xs := by
  rcases loc_app_cases hs f xs with ⟨-, h⟩ | ⟨q, hq, hrw⟩
  · exact h
  · exfalso
    rcases loc_mem_rules hs hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · have := rewrite_root rfl hrw; subst this; simp at hf

/-- `check_rep(r, l)` reduces exactly for a report `r = rep(m, l)`, to `m`; otherwise it is stuck. -/
theorem loc_app_check_rep (r l : Bytes) :
    Tamarin.app sig "check_rep" [r, l] = node "check_rep" [r, l] ∨
    (∃ m, r = node "rep" [m, l] ∧ Tamarin.app sig "check_rep" [r, l] = m) := by
  rcases loc_app_cases hs "check_rep" [r, l] with h | ⟨q, hq, hrw⟩
  · exact .inl h.2
  · right
    rcases loc_mem_rules hs hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (loc_root_ne hs rfl hrw (by decide)).elim)
    obtain ⟨m, y, he, hb⟩ := rewrite_transp2k hrw
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨m, rfl, hb⟩

/-- `sdec(c, k)` reduces exactly for `c = senc(m, k)`, to `m`; otherwise it is stuck. -/
theorem loc_app_sdec (c k : Bytes) :
    Tamarin.app sig "sdec" [c, k] = node "sdec" [c, k] ∨
    (∃ m, c = node "senc" [m, k] ∧ Tamarin.app sig "sdec" [c, k] = m) := by
  rcases loc_app_cases hs "sdec" [c, k] with h | ⟨q, hq, hrw⟩
  · exact .inl h.2
  · right
    rcases loc_mem_rules hs hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (loc_root_ne hs rfl hrw (by decide)).elim)
    obtain ⟨m, k', he, hb⟩ := rewrite_sdec hrw
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨m, rfl, hb⟩

/-- `fst(<a, b>) = a`. -/
theorem loc_app_fst (a b : Bytes) : Tamarin.app sig "fst" [node "pair" [a, b]] = a := by
  have hrw : Semantics.Equation.rewrite? ⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ "fst" [node "pair" [a, b]] = some a := by
    simp [Semantics.Equation.rewrite?, matchEquationTerms, matchEquationTerm, node_view, instEquationTerm, List.lookup]
  have hmem : (⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩ : Semantics.Equation) ∈ sig.rules := by
    rw [hs.rules]; simp [locRules]
  rcases loc_app_cases hs "fst" [node "pair" [a, b]] with ⟨hred, -⟩ | ⟨q, hq, hrw'⟩
  · rw [loc_reduces_of hs hmem hrw] at hred; cases hred
  · rcases loc_mem_rules hs hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (loc_root_ne hs rfl hrw' (by decide)).elim)
    exact ((rewrite_proj_pair hrw').1 rfl)

/-- `adec(aenc(m, pk(k)), k) = m`. -/
theorem loc_app_adec (m k : Bytes) : Tamarin.app sig "adec" [node "aenc" [m, node "pk" [k]], k] = m := by
  have hrw : Semantics.Equation.rewrite? ⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ "adec"
      [node "aenc" [m, node "pk" [k]], k] = some m := by
    simp [Semantics.Equation.rewrite?, matchEquationTerms, matchEquationTerm, node_view, instEquationTerm, List.lookup]
  have hmem : (⟨.app "adec" [.app "aenc" [.var 0, .app "pk" [.var 1]], .var 1], .var 0⟩ : Semantics.Equation) ∈ sig.rules := by
    rw [hs.rules]; simp [locRules]
  rcases loc_app_cases hs "adec" [node "aenc" [m, node "pk" [k]], k] with ⟨hred, -⟩ | ⟨q, hq, hrw'⟩
  · rw [loc_reduces_of hs hmem hrw] at hred; cases hred
  · rcases loc_mem_rules hs hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (exact (loc_root_ne hs rfl hrw' (by decide)).elim)
    obtain ⟨m', k', he, hb⟩ := rewrite_adec hrw'
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨-, hargs⟩ := node_inj he.1
    simp only [List.cons.injEq] at hargs
    rw [hb, ← hargs.1]

/-- **The attacker's rules keep `VisInv H Q`**, if a node of a public symbol other than `check_rep`
    with visible arguments satisfies `Q` (`hnode`), pairs and reports never hide their arguments,
    and encryptions hide theirs only under keys whose visible subterms do not all satisfy `Q`: the
    attacker cannot apply the private `rep`, it applies `check_rep` only where it reduces, and the
    other equations give a visible subterm of an argument. -/
theorem visInv_app {H : String → List Bytes → Prop} {Q : Bytes → Prop}
    (hnode : ∀ f args, f ≠ "rep" → f ≠ "check_rep" → (∀ a ∈ args, VisInv H Q a) → Q (node f args))
    (hpair : ∀ x y, ¬ H "pair" [x, y]) (hrep : ∀ m y, ¬ H "rep" [m, y])
    (hadec : ∀ m k, VisInv H Q k → ¬ H "aenc" [m, node "pk" [k]])
    (hsdec : ∀ m k, VisInv H Q k → ¬ H "senc" [m, k])
    {f : String} {args : List Bytes} (hc : sig.canApply f args = true) (h : ∀ a ∈ args, VisInv H Q a) :
    VisInv H Q (Tamarin.app sig f args) := by
  have hpub := Semantics.Signature.isPublic_of_canApply hc
  have hfr : f ≠ "rep" := by rintro rfl; rw [hs.rep_priv] at hpub; cases hpub
  rcases loc_app_cases hs f args with ⟨hred, he⟩ | ⟨q, hq, hrw⟩
  · rw [he]
    have hfc : f ≠ "check_rep" := by
      rintro rfl
      simp [Semantics.Signature.canApply, hred] at hc
      exact hc.2 (by simpa using hs.check_rep_destr)
    exact visInv_node (hnode f args hfr hfc h) (fun _ => h)
  · rcases loc_mem_rules hs hq with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inl rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (hpair x y) (by simp)
    · obtain ⟨x, y, rfl, hb | hb⟩ := rewrite_proj (.inr rfl) hrw <;> rw [hb] <;>
        exact (h (node "pair" [x, y]) (by simp)).arg (hpair x y) (by simp)
    · obtain ⟨m, k, rfl, hb⟩ := rewrite_adec hrw
      rw [hb]
      exact (h (node "aenc" [m, node "pk" [k]]) (by simp)).arg (hadec m k (h k (by simp))) (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2k hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (hrep m y) (by simp)
    · obtain ⟨m, y, rfl, hb⟩ := rewrite_transp2 hrw
      rw [hb]; exact (h (node "rep" [m, y]) (by simp)).arg (hrep m y) (by simp)
    · obtain ⟨m, k, rfl, hb⟩ := rewrite_sdec hrw
      rw [hb]
      exact (h (node "senc" [m, k]) (by simp)).arg (hsdec m k (h k (by simp))) (by simp)

end Sig

end Tamarin.SapicLoc
