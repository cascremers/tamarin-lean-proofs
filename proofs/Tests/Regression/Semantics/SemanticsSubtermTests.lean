/-
  Tests of the subterm relation `<<` of the semantics (`Subterm`, `Tamarin/Semantics/Subterm.lean`), on
  small messages. `Tests/Regression/Semantics/SemanticsTests.lean` has two examples without rewriting rules; here
  are examples with rewriting rules, and examples where the relation does not hold. They use
  the lemmas of `Correspondence/SubtermRelation.lean` that need no values of the DSL.

  * With pairing, whose equations are `fst(<x, y>) = x` and `snd(<x, y>) = y`: `'a' << <'a', 'b'>`
    and `fst(<'a', 'b'>) << <'a', 'b'>`, since the normal form of `fst(<'a', 'b'>)` is `'a'`; but
    not `<'a', 'b'> << fst(<'a', 'b'>)`, although `<'a', 'b'>` is an argument of
    `fst(<'a', 'b'>)`. So the relation is one between normal forms.
  * No message is below itself: with pairing on an example, and with the built-in `multiset`
    for every message.
  * With the built-in `natural-numbers` the relation is the less-than relation on numbers:
    `%1 << %1 %+ %1`, no number is below itself, and `%1 %+ %1` is not below `%1`. A number is
    also below a message that has a larger number as a subterm: `%1 << h(%1 %+ %1)`.
  * The signatures on which `<<` is in the fragment (`subtermInFragment`), and the theorem
    that the DSL's relation on values is the book's, for the signatures of `builtins: multiset`
    and of `builtins: natural-numbers, hashing`.
  * With `builtins: xor` the two relations agree: both the semantics and the DSL have
    `a XOR b << (a XOR b) XOR c` (`xor_agree`) and `a << a XOR b` (`xor_elem_agree`) for
    distinct public constants.

  Fresh values are natural numbers and public constants are strings.
-/
import TamarinDyLean.Correspondence
import TamarinDyLean.Correspondence.FragmentCheck
import TamarinDyLean.Equations.ConfluenceCheck

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace TamarinDyLean.SubtermTests
open Tamarin Tamarin.Semantics

open Tamarin.Semantics

abbrev M := Msg Nat String

/-! ## Pairing: the relation is between normal forms -/

/-- The signature of pairing, which every theory has: `fst(<x0, x1>) = x0` and
    `snd(<x0, x1>) = x1`. -/
def psig : Signature :=
  { funs := [⟨"pair", 2, false⟩, ⟨"fst", 1, false⟩, ⟨"snd", 1, false⟩],
    rules := [⟨.app "fst" [.app "pair" [.var 0, .var 1]], .var 0⟩,
              ⟨.app "snd" [.app "pair" [.var 0, .var 1]], .var 1⟩] }

example : psig = Signature.pairing := rfl

/-- `<s, t>`, for messages. -/
def pair (s t : M) : M := .app "pair" [s, t]

/-- `fst(s)`, for messages. -/
def fst (s : M) : M := .app "fst" [s]

/-- The pair `<'a', 'b'>`. -/
def ab : M := pair (.pub "a") (.pub "b")

/-- The normal form of `fst(<'a', 'b'>)` is `'a'`. -/
theorem nf_fst : nf psig.rules (fst ab) = .pub "a" := by
  simp [nf, rootNf, fst, ab, pair, psig, Equation.grewrite?, gmatchs, gmatch, EquationTerm.inst_var, MatchSubst.fn, List.lookup]

/-- A public constant is in normal form. -/
theorem nf_pub (p : String) : nf psig.rules (.pub p : M) = .pub p := by simp [nf]

/-- `<'a', 'b'>` is in normal form. -/
theorem nf_pair : nf psig.rules ab = ab := by
  simp [nf, rootNf, ab, pair, psig, Equation.grewrite?]

theorem ab_built : ab.Built psig :=
  .app "pair" _ rfl (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact .pub _)

/-- With pairing, `s << t` holds iff the normal form of `s` is a syntactic subterm of the
    normal form of `t`: pairing has no associative-commutative symbol, and its equations are
    subterm-convergent and confluent. -/
theorem psig_sub_iff {s t : M} (hs : (nf psig.rules s).Built psig) (ht : (nf psig.rules t).Built psig) :
    Subterm psig s t ↔ SubSynt (nf psig.rules s) (nf psig.rules t) :=
  sub_iff_nf rfl rfl (by rw [Signature.subtermConvergent_eq]; decide +kernel)
    (confluent_of_check (by decide +kernel)) hs ht

/-- No message is a syntactic subterm of a public constant. -/
theorem not_subSynt_pub {u : M} {p : String} : ¬ SubSynt u (.pub p) := by
  intro h
  have hlt := h.nodes_lt
  cases h.sub with
  | refl => simp [Term.nodes] at hlt

/-- `'a' << <'a', 'b'>`. -/
example : Subterm psig (.pub "a") ab := by
  rw [psig_sub_iff (by rw [nf_pub]; exact .pub _) (by rw [nf_pair]; exact ab_built), nf_pub, nf_pair]
  exact .arg (by simp)

/-- `fst(<'a', 'b'>) << <'a', 'b'>`: the normal form of the first message is `'a'`. -/
example : Subterm psig (fst ab) ab := by
  rw [psig_sub_iff (by rw [nf_fst]; exact .pub _) (by rw [nf_pair]; exact ab_built), nf_fst, nf_pair]
  exact .arg (by simp)

/-- Not `<'a', 'b'> << fst(<'a', 'b'>)`, although `<'a', 'b'>` is an argument of
    `fst(<'a', 'b'>)`: the normal form of `fst(<'a', 'b'>)` is `'a'`. -/
example : SubSynt ab (fst ab) ∧ ¬ Subterm psig ab (fst ab) := by
  refine ⟨.arg (by simp), ?_⟩
  rw [psig_sub_iff (by rw [nf_pair]; exact ab_built) (by rw [nf_fst]; exact .pub _), nf_fst]
  exact not_subSynt_pub

/-- Not `<'a', 'b'> << <'a', 'b'>`: a message is not below itself. -/
example : ¬ Subterm psig ab ab := by
  rw [psig_sub_iff (by rw [nf_pair]; exact ab_built) (by rw [nf_pair]; exact ab_built)]
  exact fun h => Nat.lt_irrefl _ h.nodes_lt

/-! ## Multisets: no message is below itself -/

/-- The signature of a theory with `builtins: multiset`. -/
def msig : Signature := Signature.multisets

/-- With `builtins: multiset` no message is below itself. The signature has no rewriting
    rules, so the normal forms of a message equal it modulo associativity and commutativity,
    and these equations keep the number of function applications. -/
example (m : M) : ¬ Subterm msig m m := by
  rintro ⟨s, t, ⟨-, hs, -⟩, ⟨-, ht, -⟩, hsub⟩
  exact subAC_irrefl msig m (hsub.congr hs.symm ht.symm)

/-! ## Numbers: the less-than relation

  With `builtins: natural-numbers` the equations of `%+` are associativity and commutativity,
  and they are in the part `AC` of the equations. The book introduces `<<` as "a less-than
  relation" on numbers (§"Numbers and counters"), and the paper says that "n ⊏ m can be
  rewritten to the equation ∃x. n + x = m" (§3.2). The relation `Subterm` is this relation on
  numbers. -/

/-- The signature of a theory with `builtins: natural-numbers, hashing`. -/
def nsig : Signature := Signature.naturalNumbers.merge Signature.hashing

/-- The part `AC` of its equations are the equations of `%+`, and it has no rewriting rules. -/
example : nsig.acEquations = natEqs ∧ nsig.rewriteRules = [] := ⟨rfl, rfl⟩

/-- `%1`, as a message. -/
def one : M := .app "%1" []

/-- `s %+ t`, for messages. -/
def nplus (s t : M) : M := .app "%+" [s, t]

/-- `h(s)`, for messages. -/
def hash (s : M) : M := .app "h" [s]

/-- A number is a message built from the signature, and it is its own normal form, as every
    message built from a signature without rewriting rules is. -/
theorem nsig_nf {m : M} (hm : m.Built nsig) :
    IsNormalFormOf nsig m m :=
  ⟨hm, .refl _, fun _ _ _ _ e he => by cases he⟩

theorem num_nf {m : M} (hm : m.IsNat) : IsNormalFormOf nsig m m :=
  nsig_nf (.nat m rfl hm)

/-- `%1 << %1 %+ %1`: the number one is an argument of the number two. -/
example : Subterm nsig one (nplus one one) :=
  ⟨_, _, num_nf .one, num_nf (.plus .one .one), _, _, .refl _, .refl _, .arg (by simp)⟩

/-- `%1 %+ %1 << %1 %+ (%1 %+ %1)`: the number two is an argument of `(%1 %+ %1) %+ %1`,
    which equals the number three by associativity. -/
example : Subterm nsig (nplus one one) (nplus one (nplus one one)) := by
  have e : Semantics.EqE nsig.acEquations (nplus (nplus one one) one) (nplus one (nplus one one)) := by
    have := EqE.inst (FreshValue := Nat) (PublicConstant := String) (E := nsig.acEquations)
      (e := ⟨.app "%+" [.var 0, .app "%+" [.var 1, .var 2]],
        .app "%+" [.app "%+" [.var 0, .var 1], .var 2]⟩) (List.mem_cons_self) (fun _ => one)
    simpa [EquationTerm.inst_var, EquationTerm.inst_app, nplus] using this.symm
  exact ⟨_, _, num_nf (.plus .one .one), num_nf (.plus .one (.plus .one .one)), _, _, .refl _, e,
    .arg (by simp [nplus])⟩

/-- Without rewriting rules, `s << t` holds only if `t` has more function applications than
    `s`: the normal forms of a message equal it modulo associativity and commutativity, and
    these equations keep the number of function applications. -/
theorem nsig_not_sub {s t : M} (h : t.nodes ≤ s.nodes) :
    ¬ Subterm nsig s t := by
  rintro ⟨s', t', ⟨-, hs, -⟩, ⟨-, ht, -⟩, s1, t1, h1, h2, hsub⟩
  have e1 := EqE.nodes_eq (acEquations_nodes nsig) h1
  have e2 := EqE.nodes_eq (acEquations_nodes nsig) hs
  have e3 := EqE.nodes_eq (acEquations_nodes nsig) h2
  have e4 := EqE.nodes_eq (acEquations_nodes nsig) ht
  have := hsub.nodes_lt
  omega

/-- A number is not below itself. -/
example : ¬ Subterm nsig (nplus one one) (nplus one one) :=
  nsig_not_sub (Nat.le_refl _)

/-- `%1 %+ %1` is not below `%1`. -/
example : ¬ Subterm nsig (nplus one one) one :=
  nsig_not_sub (by simp [Term.nodes, one, nplus])

/-- `%1 << h(%1 %+ %1)`: a number is below a message that has a larger number as a subterm. -/
example : Subterm nsig one (hash (nplus one one)) :=
  ⟨_, _, num_nf .one,
    nsig_nf (.app "h" _ rfl (by simp; exact .nat _ rfl (.plus .one .one))), _, _, .refl _, .refl _,
    .trans (b := nplus one one) (.arg (by simp)) (.arg (by simp))⟩

/-- `h(%1)` is not below `h(%1)`, and `h(%1 %+ %1)` is not below `%1 %+ %1`. -/
example : ¬ Subterm nsig (hash one) (hash one) ∧
    ¬ Subterm nsig (hash (nplus one one)) (nplus one one) :=
  ⟨nsig_not_sub (Nat.le_refl _), nsig_not_sub (by simp [Term.nodes, one, nplus, hash])⟩

/-! ## The signatures on which `<<` is in the fragment

  The DSL's subterm relation is the book's for every signature whose derived rules add no new
  normal-form redexes (`Signature.derivedRedexOfStated`): with `+`, `XOR`, Diffie-Hellman,
  bilinear pairing, numbers, user-defined AC symbols (with or without a neutral element), free
  `union` of any arity, and derived rules whose left-hand side contains a stated redex. It is
  outside the fragment only for a signature with a derived rule whose left-hand side contains no
  instance of a stated equation's left-hand side. -/

#guard subtermInFragment (Signature.pairing.merge Signature.multisets)
#guard subtermInFragment { funs := [⟨"add", 2, false⟩], ac := [{ name := "add" }] }
#guard subtermInFragment Signature.exclusiveOr
#guard subtermInFragment Signature.diffieHellman
#guard subtermInFragment Signature.bilinearPairing
#guard subtermInFragment (Signature.naturalNumbers.merge Signature.multisets)
#guard subtermInFragment
  { funs := [⟨"xorr", 2, false⟩, ⟨"zeroo", 0, false⟩], ac := [{ name := "xorr", unit := some "zeroo" }] }
#guard subtermInFragment { funs := [⟨"union", 3, false⟩] }
#guard subtermInFragment
  { funs := [⟨"f", 1, false⟩], rules := [⟨.app "f" [.var 0], .var 0⟩],
    derived := [⟨.app "f" [.app "f" [.var 0]], .var 0⟩] }
#guard !subtermInFragment
  { funs := [⟨"f", 1, false⟩, ⟨"g", 1, false⟩], rules := [⟨.app "f" [.var 0], .var 0⟩],
    derived := [⟨.app "g" [.var 0], .var 0⟩] }
#guard subtermIssue { derived := [⟨.app "g" [.var 0], .var 0⟩] } ==
  "subterm relation with derived rules whose left-hand side has no stated redex"

section Agreement

open DY

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- With `builtins: multiset`, the DSL's subterm relation between the values of two messages
    built from the signature is the book's relation `<<` between the messages. The hypothesis
    is that DyLean's public names, fresh names and function applications are distinct
    values. -/
example (hd : BytesDisjoint) {a b : TamarinDyLean.M} (ha : a.Built msig) (hb : b.Built msig) :
    subtermOf msig (mval msig a) (mval msig b) ↔ Subterm msig a b := by
  have hs : SigFragment msig :=
    ⟨hd, rfl, rootStable_of_check (by decide +kernel), confluent_of_check (by decide +kernel),
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have h := hs.ok.subterm (by decide +kernel) inj_id ha hb
  rwa [vl_id, vl_id] at h

/-- With `builtins: natural-numbers, hashing`, the DSL's subterm relation, which orders the
    numbers, is the book's relation `<<`, under the same hypothesis (`subterm_nat`). -/
example (hd : BytesDisjoint) {a b : TamarinDyLean.M} (ha : a.Built nsig) (hb : b.Built nsig) :
    subtermOf nsig (mval nsig a) (mval nsig b) ↔ Subterm nsig a b := by
  have hf : SigFragment nsig.noNat :=
    ⟨hd, rfl, rootStable_of_check (by decide +kernel), confluent_of_check (by decide +kernel),
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  obtain ⟨hn, heqs⟩ := nat_of_fragment (sig := nsig) (by decide +kernel) rfl
  have h := subterm_nat rfl hn heqs hf (by decide +kernel) inj_id ha hb
  rwa [vl_id, vl_id] at h

end Agreement

/-! ## Exclusive-or: agreement between the semantics and the DSL

  With `builtins: xor`, `subtermACNames` includes `"xor"`, so `StrictSubtermAC` treats proper
  sub-sums of `xor` as subterms, matching the book's subterm relation modulo AC. For three
  distinct public constants `a`, `b` and `c`, both the semantics and the DSL have
  `a XOR b << (a XOR b) XOR c` (`xor_agree`), as well as `a << a XOR b` (`xor_elem_agree`).

  To see directly in the semantics that a message is in normal form we use what all messages that
  equal it modulo associativity and commutativity have in common: the public constants at the
  leaves of the sum, up to their order (`leaves`). If they are pairwise distinct, no subterm has
  the form `x XOR x` or `x XOR zero`. -/

section XorSemantics

variable {FreshValue PublicConstant : Type}

/-- The signature of a theory with `builtins: xor`. -/
def xsig : Signature := Signature.exclusiveOr

/-- Its equations of associativity and commutativity are those of `XOR`, and its rewriting
    rules are `x0 XOR zero = x0` and `x0 XOR x0 = zero`. -/
theorem xsig_parts : xsig.acEquations = acEqs "xor" ∧ xsig.rewriteRules =
    [⟨.app "xor" [.var 0, .app "zero" []], .var 0⟩, ⟨.app "xor" [.var 0, .var 0], .app "zero" []⟩] :=
  ⟨rfl, rfl⟩

/-- `s XOR t`, for messages. -/
def xr (s t : Msg FreshValue PublicConstant) : Msg FreshValue PublicConstant := .app "xor" [s, t]

/-- The leaves of two summands, if both are sums of public constants. -/
def join : Option (List PublicConstant) → Option (List PublicConstant) → Option (List PublicConstant)
  | some l1, some l2 => some (l1 ++ l2)
  | _, _ => none

/-- The public constants at the leaves of a message that is built from public constants with
    `XOR` only; no list for another message. -/
def leaves : Msg FreshValue PublicConstant → Option (List PublicConstant)
  | .pub p => some [p]
  | .fresh _ => none
  | .app f [x, y] => if f = "xor" then join (leaves x) (leaves y) else none
  | .app _ _ => none

theorem leaves_xr (x y : Msg FreshValue PublicConstant) : leaves (xr x y) = join (leaves x) (leaves y) := by
  simp [leaves, xr]

theorem leaves_app_ne {f : String} (hf : f ≠ "xor") : ∀ args : List (Msg FreshValue PublicConstant), leaves (.app f args) = none
  | [] => by simp [leaves]
  | [_] => by simp [leaves]
  | [_, _] => by simp [leaves, hf]
  | _ :: _ :: _ :: _ => by simp [leaves]

theorem join_eq_some {o1 o2 : Option (List PublicConstant)} {l : List PublicConstant} (h : join o1 o2 = some l) :
    ∃ l1 l2, o1 = some l1 ∧ o2 = some l2 ∧ l = l1 ++ l2 := by
  cases o1 <;> cases o2 <;> simp [join] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

/-- Two messages have the same leaves, up to their order, or neither is a sum of public
    constants. -/
def SameLeaves : Option (List PublicConstant) → Option (List PublicConstant) → Prop
  | some l, some l' => l.Perm l'
  | none, none => True
  | _, _ => False

theorem SameLeaves.refl : ∀ o : Option (List PublicConstant), SameLeaves o o
  | some _ => List.Perm.refl _
  | none => trivial

theorem SameLeaves.symm : ∀ {o o' : Option (List PublicConstant)}, SameLeaves o o' → SameLeaves o' o
  | some _, some _, h => List.Perm.symm h
  | none, none, _ => trivial

theorem SameLeaves.trans : ∀ {o1 o2 o3 : Option (List PublicConstant)}, SameLeaves o1 o2 → SameLeaves o2 o3 →
    SameLeaves o1 o3
  | some _, some _, some _, h1, h2 => List.Perm.trans h1 h2
  | none, none, none, _, _ => trivial

theorem SameLeaves.join : ∀ {o1 o1' o2 o2' : Option (List PublicConstant)}, SameLeaves o1 o1' → SameLeaves o2 o2' →
    SameLeaves (join o1 o2) (join o1' o2')
  | some _, some _, some _, some _, h1, h2 => List.Perm.append h1 h2
  | some _, some _, none, none, _, _ => trivial
  | none, none, some _, some _, _, _ => trivial
  | none, none, none, none, _, _ => trivial

theorem join_assoc : ∀ o1 o2 o3 : Option (List PublicConstant), join o1 (join o2 o3) = join (join o1 o2) o3
  | some _, some _, some _ => by simp [join]
  | some _, some _, none => rfl
  | some _, none, _ => rfl
  | none, _, _ => rfl

theorem sameLeaves_join_comm : ∀ o1 o2 : Option (List PublicConstant), SameLeaves (join o1 o2) (join o2 o1)
  | some _, some _ => List.perm_append_comm
  | some _, none => trivial
  | none, some _ => trivial
  | none, none => trivial

/-- **Messages that are equal modulo associativity and commutativity of `XOR` have the same
    leaves**, up to their order. -/
theorem sameLeaves_of_eqAC {m m' : Msg FreshValue PublicConstant} (h : Semantics.EqE (acEqs "xor") m m') :
    SameLeaves (leaves m) (leaves m') := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @cong f pre post a b _ ih =>
    by_cases hf : f = "xor"
    · subst hf
      -- a sum with two arguments: the argument is the first or the second
      rcases pre with _ | ⟨x, _ | ⟨x2, pre⟩⟩
      · rcases post with _ | ⟨y, _ | ⟨y2, post⟩⟩
        · simp [leaves]; exact .refl _
        · simp only [List.nil_append, leaves, ↓reduceIte]; exact ih.join (.refl _)
        · simp [leaves]; exact .refl _
      · rcases post with _ | ⟨y, post⟩
        · simp only [List.cons_append, List.nil_append, leaves, ↓reduceIte]; exact (SameLeaves.refl _).join ih
        · simp [leaves]; exact .refl _
      · rcases pre with _ | ⟨x3, pre⟩ <;> simp [leaves] <;> exact .refl _
    · rw [leaves_app_ne hf, leaves_app_ne hf]; exact .refl _
  | @inst e he θ =>
    have he' : e ∈ [(⟨.app "xor" [.var 0, .app "xor" [.var 1, .var 2]],
          .app "xor" [.app "xor" [.var 0, .var 1], .var 2]⟩ : Equation),
        ⟨.app "xor" [.var 0, .var 1], .app "xor" [.var 1, .var 0]⟩] := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, leaves, ↓reduceIte]
      rw [join_assoc]; exact .refl _
    · simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, leaves, ↓reduceIte]
      exact sameLeaves_join_comm _ _

/-- A sum of public constants has a leaf. -/
theorem leaves_ne_nil : ∀ (m : Msg FreshValue PublicConstant) (l : List PublicConstant), leaves m = some l → l ≠ []
  | .pub p, l, h => by simp [leaves] at h; subst h; simp
  | .fresh _, l, h => by simp [leaves] at h
  | .app f [], l, h => by simp [leaves] at h
  | .app f [_], l, h => by simp [leaves] at h
  | .app f [x, y], l, h => by
    by_cases hf : f = "xor"
    · simp only [leaves, hf, ↓reduceIte] at h
      obtain ⟨l1, l2, h1, -, rfl⟩ := join_eq_some h
      have := leaves_ne_nil x l1 h1
      simp [this]
    · simp [leaves, hf] at h
  | .app f (_ :: _ :: _ :: _), l, h => by simp [leaves] at h

variable [DecidableEq FreshValue] [DecidableEq PublicConstant]

/-- The leaves of a subterm of a sum of public constants are a part of its leaves. -/
theorem leaves_sub {u t : Msg FreshValue PublicConstant} (h : Tamarin.Sub u t) :
    ∀ lt : List PublicConstant, leaves t = some lt → ∃ lu, leaves u = some lu ∧ lu.Sublist lt := by
  induction h with
  | refl => exact fun lt h => ⟨lt, h, List.Sublist.refl _⟩
  | @arg a f args ha _ ih =>
    intro lt hlt
    by_cases hf : f = "xor"
    · subst hf
      rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
      · simp at ha
      · simp [leaves] at hlt
      · simp only [leaves, ↓reduceIte] at hlt
        obtain ⟨l1, l2, h1, h2, rfl⟩ := join_eq_some hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · obtain ⟨lu, hlu, hs⟩ := ih l1 h1
          exact ⟨lu, hlu, hs.trans (List.sublist_append_left _ _)⟩
        · obtain ⟨lu, hlu, hs⟩ := ih l2 h2
          exact ⟨lu, hlu, hs.trans (List.sublist_append_right _ _)⟩
      · simp [leaves] at hlt
    · rw [leaves_app_ne hf] at hlt; cases hlt

/-- **A sum of pairwise distinct public constants is in normal form** for the rewriting rules
    of `XOR` modulo associativity and commutativity. -/
theorem normalForm_xor {m : Msg FreshValue PublicConstant} {l : List PublicConstant} (hm : leaves m = some l) (hnd : l.Nodup) :
    NormalForm xsig m := by
  rw [normalForm_iff_rules]
  intro m' hm' u hu e he θ heq
  have hs := sameLeaves_of_eqAC hm'
  rw [hm] at hs
  obtain ⟨l', hl', hp⟩ : ∃ l', leaves m' = some l' ∧ l.Perm l' := by
    cases h : leaves m' with
    | none => rw [h] at hs; exact hs.elim
    | some l' => rw [h] at hs; exact ⟨l', rfl, hs⟩
  obtain ⟨lu, hlu, hsub⟩ := leaves_sub (sub_iff.2 hu) l' hl'
  have hndu : lu.Nodup := ((hp.nodup_iff).1 hnd).sublist hsub
  rw [heq] at hlu
  rw [xsig_parts.2] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · -- `x XOR zero` has the constant `zero`, which is not a public constant
    simp [EquationTerm.inst_var, EquationTerm.inst_app, leaves, join] at hlu
  · -- `x XOR x` has every leaf twice
    simp only [EquationTerm.inst_var, EquationTerm.inst_app, List.map_cons, List.map_nil, leaves, ↓reduceIte] at hlu
    obtain ⟨l1, l2, h1, h2, rfl⟩ := join_eq_some hlu
    rw [h1] at h2
    cases h2
    have hne := leaves_ne_nil _ _ h1
    rcases l1 with _ | ⟨p, r⟩
    · exact hne rfl
    · exact (List.nodup_append.1 hndu).2.2 p (by simp) p (by simp) rfl

theorem xr_built {s t : Msg FreshValue PublicConstant} (hs : s.Built xsig) (ht : t.Built xsig) : (xr s t).Built xsig :=
  .app "xor" [s, t] rfl (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption)

/-- **The semantics has `a XOR b << (a XOR b) XOR c`**, for distinct public constants: both messages
    are in normal form, and the first is an argument of the second. -/
theorem xor_sub {a b c : PublicConstant} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Subterm xsig
      (xr (.pub a) (.pub b) : Msg FreshValue PublicConstant) (xr (xr (.pub a) (.pub b)) (.pub c)) :=
  ⟨_, _,
    ⟨xr_built (.pub _) (.pub _), .refl _,
      normalForm_xor (l := [a, b]) (by simp [leaves, xr, join]) (by simp [hab])⟩,
    ⟨xr_built (xr_built (.pub _) (.pub _)) (.pub _), .refl _,
      normalForm_xor (l := [a, b, c]) (by simp [leaves, xr, join]) (by simp [hab, hac, hbc])⟩,
    _, _, .refl _, .refl _, .arg (by simp)⟩

/-- The semantics has `a << a XOR b`. -/
theorem xor_elem_sub {a b : PublicConstant} (hab : a ≠ b) :
    Subterm xsig (.pub a : Msg FreshValue PublicConstant) (xr (.pub a) (.pub b)) :=
  ⟨_, _,
    ⟨.pub _, .refl _, normalForm_xor (l := [a]) (by simp [leaves]) (by simp)⟩,
    ⟨xr_built (.pub _) (.pub _), .refl _,
      normalForm_xor (l := [a, b]) (by simp [leaves, xr, join]) (by simp [hab])⟩,
    _, _, .refl _, .refl _, .arg (by simp)⟩

end XorSemantics

section XorModel

open DY

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- With `builtins: xor` the DSL's subterm relation is `StrictSubtermAC ["xor"]`. -/
theorem subtermOf_xsig (x y : Bytes) : subtermOf xsig x y ↔ StrictSubtermAC ["xor"] x y := Iff.rfl

/-- With `builtins: xor`, the DSL's value of `s XOR t` is the normal form of the sum. -/
theorem app_xsig (args : List Bytes) : Tamarin.app xsig "xor" args = mkXor args := by
  simp [Tamarin.app, xsig, Signature.exclusiveOr]

/-- The normal form of an exclusive-or of at least two pairwise distinct elements is the
    application of `xor` to these elements, sorted: nothing cancels. -/
theorem mkXor_distinct {args E : List Bytes} (hE : args.flatMap xorArgs = E) (hnd : E.Nodup)
    (h2 : 2 ≤ E.length) : ∃ L, L.Perm E ∧ mkXor args = node "xor" L := by
  have hp := List.mergeSort_perm E ule
  have hs : (E.mergeSort ule).Pairwise (fun a b => compare a b = .lt) := by
    refine ((List.pairwise_mergeSort ule_trans ule_total E).and ((hp.nodup_iff).2 hnd)).imp ?_
    rintro a b ⟨hle, hne⟩
    cases hc : compare a b with
    | lt => rfl
    | eq => exact absurd (compare_eq_iff.1 hc) hne
    | gt => simp [ule, hc] at hle
  unfold mkXor
  rw [hE]
  show ∃ L, L.Perm E ∧ (match xorCancel (E.mergeSort ule) with
    | [] => node "zero" []
    | [x] => x
    | xs => node "xor" xs) = node "xor" L
  rw [xorCancel_of_pairwise_lt hs]
  generalize E.mergeSort ule = L at hp
  have hl := hp.length_eq
  rcases L with _ | ⟨l1, _ | ⟨l2, r⟩⟩
  · simp only [List.length_nil] at hl; omega
  · simp only [List.length_cons, List.length_nil] at hl; omega
  · exact ⟨_, hp, rfl⟩

theorem xorArgs_node (L : List Bytes) : xorArgs (node "xor" L) = L := by
  simp [xorArgs, node_view]

variable (hd : BytesDisjoint) {a b c : PV}
include hd

theorem xorArgs_pv (l : PV) : xorArgs (pv l) = [pv l] := by
  simp [xorArgs, pv, hd.app_lit]

/-- The DSL's value of `a XOR b`, for distinct public constants: the application of `xor` to
    the two constants, in the order of the values. -/
theorem xor_value (hab : a ≠ b) :
    ∃ L2 : List Bytes, L2.Perm [pv a, pv b] ∧ mval xsig (xr (.pub a) (.pub b)) = node "xor" L2 := by
  obtain ⟨L2, hp2, e2⟩ := mkXor_distinct (args := [pv a, pv b]) (E := [pv a, pv b])
    (by simp [xorArgs_pv hd]) (by simp; exact fun e => hab (pv_inj e)) (by simp)
  refine ⟨L2, hp2, ?_⟩
  rw [mval_of_not_nat (sig := xsig) rfl]
  simp only [Term.val, xr, List.map_cons, List.map_nil]
  rw [app_xsig, e2]

/-- **The two relations agree on `a XOR b` and `(a XOR b) XOR c`** (and in general for all built
    messages under `builtins: xor`). -/
theorem xor_agree (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Subterm xsig
        (xr (.pub a) (.pub b) : TamarinDyLean.M) (xr (xr (.pub a) (.pub b)) (.pub c)) ∧
      subtermOf xsig (mval xsig (xr (.pub a) (.pub b)))
        (mval xsig (xr (xr (.pub a) (.pub b)) (.pub c))) := by
  have hs : SigFragment xsig :=
    ⟨hd, rfl, rootStable_of_check (by decide +kernel), confluent_of_check (by decide +kernel),
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  have hsub := xor_sub (FreshValue := FV) hab hac hbc
  have hiff := hs.ok.subterm (by decide +kernel) inj_id
    (xr_built (.pub a) (.pub b)) (xr_built (xr_built (.pub a) (.pub b)) (.pub c))
  rw [vl_id, vl_id] at hiff
  exact ⟨hsub, hiff.2 hsub⟩

/-- **The two relations agree on `a` and `a XOR b`**: both have `a << a XOR b`. -/
theorem xor_elem_agree (hab : a ≠ b) :
    Subterm xsig (.pub a : TamarinDyLean.M) (xr (.pub a) (.pub b)) ∧
      subtermOf xsig (mval xsig (.pub a)) (mval xsig (xr (.pub a) (.pub b))) := by
  refine ⟨xor_elem_sub hab, ?_⟩
  obtain ⟨L2, hp2, e2⟩ := xor_value hd hab
  rw [e2, subtermOf_xsig]
  exact .arg (node_view _ _) (hp2.mem_iff.2 (by simp [mval_of_not_nat (sig := xsig) rfl, Term.val]))

end XorModel

end TamarinDyLean.SubtermTests
