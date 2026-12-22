import TamarinDyLean.ProtocolProofs.PairRoute
import TamarinDyLean.ProtocolProofs.RuleOccurrence

namespace DaaLinkability
open Tamarin.Semantics CausalPredecessor

/-! Relate the J and K fields of the signature to the events required by
the equality and non-linkage restrictions. The quote has one extra field
before the basename. Both layouts use the same equations. -/

variable {T : Theory} {tr : Trace FV PV T.sig.equations}

def accompanies (T : Theory) (p q : TermProjection) : Bool :=
  (T.emitters p.name).all fun ep => ep.1.actions.any fun a =>
    PairRoute.raw p ep.2 == PairRoute.raw q a

def typed (T : Theory) (name : String) (arity : Nat) : Bool :=
  (T.actionPatterns name).all fun a =>
    !a.persistent && a.args.length == arity && a.args.all (Term.declared T.sig)

variable (fstEq : Signature.pairing.rules[0] ∈ T.sig.equations)
  (sndEq : Signature.pairing.rules[1] ∈ T.sig.equations)
  (hn : TamarinDyLean.NatSyms T.sig)
  (valid : IsTrace T.sig T.protocolAndDeductionRules tr)

include fstEq sndEq hn valid in
theorem companion (p q : TermProjection) (arity : Nat)
    (check : accompanies T p q = true) (typecheck : typed T q.name arity = true)
    {t : Rat} {args} (seen : tr.actionOccursAt ⟨p.name, false, args⟩ t)
    (k : List (MsgE FV PV T.sig.equations))
    (key : TermProjection.ground _ p ⟨p.name, false, args⟩ = some k) :
    ∃ xs : Fin arity → Msg FV PV, (∀ i, (xs i).Built T.sig) ∧
      (let a : GFact FV PV T.sig.equations :=
        ⟨q.name, false, (List.ofFn xs).map (Msg.cls _)⟩
       tr.actionOccursAt a t ∧ TermProjection.ground _ q a = some k) := by
  obtain ⟨ep, mem, σ, fire, act⟩ := Theory.emitter_of_occurs valid seen
  obtain ⟨a, ha, same⟩ := List.any_eq_true.mp (List.all_eq_true.mp check ep mem)
  have event := fire.together a ha
  have eq : TermProjection.ground T.sig.equations q (a.inst _ σ) = some k := by
    rw [← act, PairRoute.natural fstEq sndEq, beq_iff_eq.mp same] at key
    rw [PairRoute.natural fstEq sndEq]
    exact key
  have name : (a.inst T.sig.equations σ).name = q.name := by
    unfold TermProjection.ground TermProjection.key at eq
    split at eq
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs, built, row⟩ := T.action_arguments _ arity hn typecheck valid event name
  rw [row] at eq event
  exact ⟨xs, built, event, eq⟩

def sameFields (T : Theory) (p q : TermProjection) : Bool :=
  (T.emitters p.name).all fun ep => PairRoute.raw p ep.2 == PairRoute.raw q ep.2

include fstEq sndEq valid in
theorem same (p q : TermProjection) (check : sameFields T p q = true)
    {t : Rat} {args} (seen : tr.actionOccursAt ⟨p.name, false, args⟩ t) :
    TermProjection.ground (F := FV) (P := PV) T.sig.equations p ⟨p.name, false, args⟩ =
    TermProjection.ground (F := FV) (P := PV) T.sig.equations q ⟨p.name, false, args⟩ := by
  obtain ⟨ep, mem, σ, _, act⟩ := Theory.emitter_of_occurs valid seen
  have eq := List.all_eq_true.mp check ep mem
  rw [← act, PairRoute.natural fstEq sndEq, PairRoute.natural fstEq sndEq, beq_iff_eq.mp eq]

def dropFields : Nat → KeyExpr → KeyExpr
  | 0, x => x
  | n+1, x => .app "snd" [dropFields n x]

def field (n i : Nat) : KeyExpr := .app "fst" [dropFields n (.arg i)]

def basePoint : KeyExpr :=
  .app "PointG1" [.app "H_p" [.app "F1" [.arg 0]], .app "F2" [.arg 0]]

def comparison (event : String) (n : Nat) : TermProjection :=
  ⟨event, false, [basePoint, field n 1]⟩

def product (event : String) (n : Nat) : TermProjection :=
  ⟨event, false, [.app "multp" [.arg 2, field n 1]]⟩

def reported (event : String) (n : Nat) : TermProjection :=
  ⟨event, false, [field (n+1) 1]⟩

def unlink (n : Nat) : TermProjection :=
  ⟨"UnlinkedSignatures", false, [field n 0, field n 1, field (n+1) 0, field (n+1) 1]⟩

def eqEvent : TermProjection := ⟨"Eq", false, [.arg 0, .arg 1]⟩
def diffEvent : TermProjection := ⟨"NotLinked", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩

noncomputable def component {E : List Equation} (n : Nat) (s : MsgE FV PV E) :=
  (field n 0).eval (KeyExpr.classAlgebra FV PV E) [s]

noncomputable def point {E : List Equation} (b : MsgE FV PV E) :=
  basePoint.eval (KeyExpr.classAlgebra FV PV E) [b]

end DaaLinkability

namespace DaaLinkability
open Tamarin.Semantics CausalPredecessor
variable {T : Theory} {tr : Trace FV PV T.sig.equations}

/-- The field expression depends only on the signature at the selected index. -/
theorem selectField {E : List Equation} (xs : List (MsgE FV PV E)) (i n : Nat)
    (s : MsgE FV PV E) (atIndex : xs[i]? = some s) :
    (field n i).eval (KeyExpr.classAlgebra FV PV E) xs = component n s := by
  let A := KeyExpr.classAlgebra FV PV E
  have aux : (dropFields n (.arg i)).eval A xs = (dropFields n (.arg 0)).eval A [s] := by
    induction n with
    | zero => simp [dropFields, KeyExpr.eval, atIndex]
    | succ n ih => simp only [dropFields, KeyExpr.eval, KeyExpr.evals, ih]
  exact congrArg (fun y => A.app "fst" [y]) aux

structure Checks (T : Theory) (event : String) (n : Nat) : Prop where
  fstEq : Signature.pairing.rules[0] ∈ T.sig.equations
  sndEq : Signature.pairing.rules[1] ∈ T.sig.equations
  natSyms : TamarinDyLean.NatSyms T.sig
  eqTyped : typed T "Eq" 2
  diffTyped : typed T "NotLinked" 4
  compares : accompanies T (comparison event n) eqEvent
  computes : sameFields T (product event n) (reported event n)
  separates : accompanies T (unlink n) diffEvent

abbrev cls (T : Theory) := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations

variable {event : String} {n : Nat} (c : Checks T event n)
  (valid : IsTrace T.sig T.protocolAndDeductionRules tr)

include c valid in
theorem verified (eq : ∀ t (x : Msg FV PV), x.Built T.sig → ∀ y, y.Built T.sig →
      tr.actionOccursAt ⟨"Eq", false, [cls T x, cls T y]⟩ t → EqE T.sig.equations x y)
    {b s f : Msg FV PV} {t : Rat}
    (seen : tr.actionOccursAt ⟨event, false, [cls T b, cls T s, cls T f]⟩ t) :
    component n (cls T s) = point (cls T b) ∧
    component (n+1) (cls T s) = MsgE.applySym "multp" [cls T f, point (cls T b)] := by
  let args := [cls T b, cls T s, cls T f]
  let A := KeyExpr.classAlgebra FV PV T.sig.equations
  have j := selectField args 1 n (cls T s) rfl
  obtain ⟨xs, built, observed, key⟩ :=
    companion c.fstEq c.sndEq c.natSyms valid (comparison event n) eqEvent 2
      c.compares c.eqTyped seen [point (cls T b), (field n 1).eval A args]
        (by simp only [TermProjection.ground, TermProjection.key, comparison, and_self, ite_true, eq_self]; rfl)
  change some [cls T (xs 0), cls T (xs 1)] = some [point (cls T b), (field n 1).eval A args] at key
  have linked := Msg.cls_eq_iff.mpr (eq t (xs 0) (built 0) (xs 1) (built 1) observed)
  change cls T (xs 0) = cls T (xs 1) at linked
  obtain ⟨x, y⟩ := List.cons.inj (Option.some.inj key)
  have jeq : component n (cls T s) = point (cls T b) :=
    j.symm.trans ((List.cons.inj y).1.symm.trans (linked.symm.trans x))
  have hk := same c.fstEq c.sndEq valid (product event n) (reported event n) c.computes seen
  simp only [TermProjection.ground, TermProjection.key, product, reported, and_self, ite_true, eq_self] at hk
  change some [MsgE.applySym "multp" [cls T f, (field n 1).eval A args]] =
    some [(field (n+1) 1).eval A args] at hk
  have he := (List.cons.inj (Option.some.inj hk)).1
  change MsgE.applySym "multp" [cls T f, (field n 1).eval (KeyExpr.classAlgebra FV PV _) args] =
    (field (n+1) 1).eval (KeyExpr.classAlgebra FV PV _) args at he
  rw [j, jeq, selectField args 1 (n+1) (cls T s) rfl] at he
  exact ⟨jeq, he.symm⟩

include c valid in
theorem distinct (diff : ∀ t (a : Msg FV PV), a.Built T.sig → ∀ b, b.Built T.sig →
      ∀ x, x.Built T.sig → ∀ y, y.Built T.sig →
      tr.actionOccursAt ⟨"NotLinked", false, [cls T a, cls T b, cls T x, cls T y]⟩ t →
      (¬ EqE T.sig.equations a b) ∨ (¬ EqE T.sig.equations x y))
    {s u : Msg FV PV} {t : Rat}
    (seen : tr.actionOccursAt ⟨"UnlinkedSignatures", false, [cls T s, cls T u]⟩ t)
    (j : component n (cls T s) = component n (cls T u))
    (k : component (n+1) (cls T s) = component (n+1) (cls T u)) : False := by
  let args := [cls T s, cls T u]
  let A := KeyExpr.classAlgebra FV PV T.sig.equations
  obtain ⟨xs, built, observed, key⟩ :=
    companion c.fstEq c.sndEq c.natSyms valid (unlink n) diffEvent 4
      c.separates c.diffTyped seen
      [(field n 0).eval A args, (field n 1).eval A args,
       (field (n+1) 0).eval A args, (field (n+1) 1).eval A args] rfl
  change some [cls T (xs 0), cls T (xs 1), cls T (xs 2), cls T (xs 3)] =
    some [(field n 0).eval A args, (field n 1).eval A args,
          (field (n+1) 0).eval A args, (field (n+1) 1).eval A args] at key
  unfold A at key
  rw [selectField args 0 n (cls T s) rfl, selectField args 1 n (cls T u) rfl,
      selectField args 0 (n+1) (cls T s) rfl, selectField args 1 (n+1) (cls T u) rfl] at key
  simp only [Option.some.injEq, List.cons.injEq, and_true] at key
  obtain ⟨a, b, x, y⟩ := key
  rcases diff t _ (built 0) _ (built 1) _ (built 2) _ (built 3) observed with d | d
  · exact d (Msg.cls_eq_iff.mp (a.trans (j.trans b.symm)))
  · exact d (Msg.cls_eq_iff.mp (x.trans (k.trans y.symm)))

end DaaLinkability
