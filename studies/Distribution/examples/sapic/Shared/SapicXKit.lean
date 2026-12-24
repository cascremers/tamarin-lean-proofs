/-
  Helpers for the proofs of SAPIC lemmas that depend on what the attacker cannot build (design
  document §14 items 31 and 34, D148): the reports `rep(m, loc)` of `locations-report` (`rep` is
  private) and stuck destructors (`check_rep(r, loc)` for an `r` that is no report).

  The label theory makes `rep` transparent (D97), as a pair: a publishable `rep(m, loc)` says
  nothing about who built it. These lemmas use the attacker's knowledge itself instead, DyLean's
  least fixpoint (`Bytes.AttackerKnows.induction`, as `MiscSubtermWitnessPublicProofs`):
  a property of every subterm of a value (`AllSub Q`) that the messages on the network have and
  that the attacker's rules keep holds for everything the attacker knows. In Tamarin terms: an
  invariant on the attacker's knowledge, as Tamarin's `KU` facts, proven by induction on the
  attacker's deductions.
-/
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.Secrecy

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tamarin.SapicX

open DY Tamarin

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Every subterm of `b` (`b` itself and its strict subterms) satisfies `Q`. -/
def AllSub (Q : Bytes → Prop) (b : Bytes) : Prop := ∀ s, s = b ∨ StrictSubterm s b → Q s

/-- A strict subterm lies below an application. -/
theorem strictSubterm_app {x y : Bytes} (h : StrictSubterm x y) : ∃ v, y.view? AppF = some v := by
  induction h with
  | arg hv _ => exact ⟨_, hv⟩
  | union hv _ _ _ => exact ⟨_, hv⟩
  | trans _ _ _ ih2 => exact ih2

/-- The strict subterms of a node other than a union: its arguments and their strict subterms. -/
theorem strictSubterm_node {y z : Bytes} (h : StrictSubterm y z) :
    ∀ {f : String} {args : List Bytes}, z.view? AppF = some ⟨f, args⟩ → f ≠ "union" →
      ∃ a ∈ args, y = a ∨ StrictSubterm y a := by
  induction h with
  | arg hv hx =>
    intro f args hz _
    rw [hv] at hz
    simp only [Option.some.injEq, AppF.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨_, hx, .inl rfl⟩
  | union hv _ _ _ =>
    intro f args hz hf
    rw [hv] at hz
    simp only [Option.some.injEq, AppF.mk.injEq] at hz
    exact (hf hz.1.symm).elim
  | trans h1 _ _ ih2 =>
    intro f args hz hf
    obtain ⟨a, ha, h | h⟩ := ih2 hz hf
    · subst h; exact ⟨_, ha, .inr h1⟩
    · exact ⟨a, ha, .inr (.trans h1 h)⟩

variable {Q : Bytes → Prop}

theorem AllSub.self {b : Bytes} (h : AllSub Q b) : Q b := h b (.inl rfl)

/-- A value that is no application (a name, a fresh value). -/
theorem allSub_atom {b : Bytes} (hb : b.view? AppF = none) (hq : Q b) : AllSub Q b := by
  rintro s (rfl | hs)
  · exact hq
  · obtain ⟨v, hv⟩ := strictSubterm_app hs
    rw [hb] at hv; cases hv

/-- A node other than a union. -/
theorem allSub_node {f : String} {args : List Bytes} (hu : f ≠ "union") (hq : Q (node f args))
    (h : ∀ a ∈ args, AllSub Q a) : AllSub Q (node f args) := by
  rintro s (rfl | hs)
  · exact hq
  · obtain ⟨a, ha, he | hs'⟩ := strictSubterm_node hs (node_view f args) hu
    · exact h a ha s (.inl he)
    · exact h a ha s (.inr hs')

/-- An argument of a node. -/
theorem AllSub.arg {f : String} {args : List Bytes} (h : AllSub Q (node f args)) {a : Bytes}
    (ha : a ∈ args) : AllSub Q a := by
  have hs : StrictSubterm a (node f args) := .arg (node_view f args) ha
  rintro s (rfl | hs')
  · exact h _ (.inr hs)
  · exact h _ (.inr (.trans hs' hs))

theorem AllSub.mono {Q' : Bytes → Prop} (hq : ∀ s, Q s → Q' s) {b : Bytes} (h : AllSub Q b) : AllSub Q' b :=
  fun s hs => hq s (h s hs)

/-- A subterm of an argument of a node. -/
theorem AllSub.arg2 {f g : String} {args args' : List Bytes} (h : AllSub Q (node f args))
    (ha : node g args' ∈ args) {a : Bytes} (ha' : a ∈ args') : AllSub Q a :=
  (h.arg ha).arg ha'

/-- **A symbol that no equation has at its root builds a node** (for a signature without multisets,
    Diffie-Hellman, exclusive or and user AC symbols). -/
theorem app_node_of_noRoot {sig : Semantics.Signature} {f : String} (args : List Bytes)
    (hms : sig.multiset = false) (hdh : sig.dh = false) (hxor : sig.xor = false) (hac : sig.ac = [])
    (hr : (sig.rules.all fun r => r.root? != some f) = true) :
    Tamarin.app sig f args = node f args := by
  unfold Tamarin.app
  simp only [hms, hdh, hxor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have : sig.rules.findSome? (fun r => r.rewrite? f args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hmem
    cases hrw : r.rewrite? f args with
    | none => rfl
    | some b =>
      have h1 := Semantics.Equation.root?_of_rewrite hrw
      have h2 := List.all_eq_true.1 hr r hmem
      simp [h1] at h2
  rw [this]
  simp [Semantics.Signature.acSym?, hac]

/-- `<a, b> = <c, d>` gives `a = c` and `b = d`, if `pair` builds nodes. -/
theorem pair_inj {sig : Semantics.Signature} (hp : ∀ xs, Tamarin.app sig "pair" xs = node "pair" xs) {a b c d : Bytes}
    (h : Tamarin.tuple sig [a, b] = Tamarin.tuple sig [c, d]) : a = c ∧ b = d := by
  simp only [Tamarin.tuple, hp] at h
  obtain ⟨-, h⟩ := node_inj h
  simp only [List.cons.injEq, and_true] at h
  exact h

/-! ## The attacker's knowledge -/

section Knows

variable {F A : Type} [DecidableEq F]
variable [ExecTrace.Def]
variable [ExecTrace.Has Network.TracePart.Exec] [ExecTrace.Has Random.TracePart.Exec]
variable [ExecTrace.Has (PersistentGlobalState.State.TracePart.Exec (LFact F))]
variable [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]
variable [Trace.BaseAttackerKnows.Def] [Bytes.AttackerKnows.Def]
variable {rules : List (Rule F A)} {es : List (Entry F A)}

/-- **What the attacker knows before a step**: by strong induction on the length of the prefix, a
    property `P` of the attacker's knowledge at every prefix of `es` follows from one step of the
    least fixpoint, given the property at all shorter prefixes. -/
theorem knows_prefix_induction {P : Bytes → Prop}
    (step : ∀ pre : List (Entry F A), pre <+: es →
      (∀ pre' : List (Entry F A), pre' <+: es → pre'.length < pre.length →
        ∀ b, b.AttackerKnows (build pre') → P b) →
      ∀ b, b.AttackerKnows (build pre) → P b) :
    ∀ pre : List (Entry F A), pre <+: es → ∀ b, b.AttackerKnows (build pre) → P b := by
  intro pre
  induction h : pre.length using Nat.strongRecOn generalizing pre with
  | _ n ih =>
    intro hp
    exact step pre hp (fun pre' hp' hlt => ih pre'.length (h ▸ hlt) pre' rfl hp')

/-- `knows_prefix_induction` for a property that depends on the prefix (e.g. on its length, for an
    event that must come before the attacker learns a value). -/
theorem knows_prefix_inductionP {P : List (Entry F A) → Bytes → Prop}
    (step : ∀ pre : List (Entry F A), pre <+: es →
      (∀ pre' : List (Entry F A), pre' <+: es → pre'.length < pre.length →
        ∀ b, b.AttackerKnows (build pre') → P pre' b) →
      ∀ b, b.AttackerKnows (build pre) → P pre b) :
    ∀ pre : List (Entry F A), pre <+: es → ∀ b, b.AttackerKnows (build pre) → P pre b := by
  intro pre
  induction h : pre.length using Nat.strongRecOn generalizing pre with
  | _ n ih =>
    intro hp
    exact step pre hp (fun pre' hp' hlt => ih pre'.length (h ▸ hlt) pre' rfl hp')

/-- **The attacker's knowledge and the store, together**: a property `P` of what the attacker knows
    at every prefix of `es` and a property `S u` of the entry at each position `u` (e.g. of the
    values stored by `insert`), by strong induction on the position. What the attacker knows at a
    prefix may use `S` below its length and its knowledge at shorter prefixes; `S u` may use `S`
    below `u` and the attacker's knowledge at prefixes shorter than `u` (for a value that a step
    received with `in`). -/
theorem knows_store_induction {P : Bytes → Prop} {S : Nat → Prop}
    (hk : ∀ pre : List (Entry F A), pre <+: es → (∀ u, u < pre.length → S u) →
      (∀ pre' : List (Entry F A), pre' <+: es → pre'.length < pre.length →
        ∀ b, b.AttackerKnows (build pre') → P b) →
      ∀ b, b.AttackerKnows (build pre) → P b)
    (hs : ∀ u, (∀ u', u' < u → S u') →
      (∀ pre' : List (Entry F A), pre' <+: es → pre'.length < u → ∀ b, b.AttackerKnows (build pre') → P b) →
      S u) :
    (∀ pre : List (Entry F A), pre <+: es → ∀ b, b.AttackerKnows (build pre) → P b) ∧ ∀ u, S u := by
  have key : ∀ n, S n ∧ ∀ pre : List (Entry F A), pre <+: es → pre.length = n →
      ∀ b, b.AttackerKnows (build pre) → P b := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      have hS : ∀ u, u < n → S u := fun u hu => (ih u hu).1
      have hK : ∀ pre' : List (Entry F A), pre' <+: es → pre'.length < n →
          ∀ b, b.AttackerKnows (build pre') → P b :=
        fun pre' hp' hl => (ih _ hl).2 pre' hp' rfl
      refine ⟨hs n hS hK, fun pre hp hl => ?_⟩
      subst hl
      exact hk pre hp hS hK
  exact ⟨fun pre hp => (key pre.length).2 pre hp rfl, fun u => (key u).1⟩

end Knows

end Tamarin.SapicX
