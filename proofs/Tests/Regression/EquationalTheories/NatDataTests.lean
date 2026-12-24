/-
  Tests of the data of theories with natural numbers and with the subterm relation `<<`
  (design document §15.4; `Tamarin/Semantics/Terms.lean`, `FormulaSyntax.lean`,
  `TamarinDyLean/Semantics/ModelOfData.lean`).

  The theory `NatData` has the built-in `natural-numbers`: a counter per session, with a
  variable `%c` of sort `nat`, the constant `%1`, the addition `%+`, a public variable `$A`,
  and `<<` in a restriction and in a lemma. The theory `SubData`, further down, has no numbers:
  a user-defined AC symbol and `<<`. We check, for both,
  * that the data is what one expects: `%c` is a variable of sort `nat`, `%1` and `%+` are the
    applications of `%1` and `%+`, and `s << t` is the atom `subterm`;
  * that a rule is the rule that its data defines (`R.eq_1`, with the rule as Tamarin writes
    it on the right), and agrees with the model of its data (`R.agrees`);
  * that a restriction and a lemma are the model's formulas of their data (`L.deep_iff`);
  * what the model of the data means: the values of `%1` and `%+`, the values that `$x`
    takes, and the relation that `<<` is, with and without numbers.
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory NatData begin

builtins: natural-numbers, hashing

rule Start:
  [ Fr(~s), In($A) ] -[ Start(~s, $A) ]-> [ Ctr(~s, $A, %1) ]

rule Inc:
  [ Ctr(~s, $A, %c), In(%d) ]
  -[ Number(~s, %c %+ %1), Step(h(%c %+ %d)) ]->
  [ Ctr(~s, $A, %c %+ %1), Out(<$A, %c>) ]

restriction small:
  All s %n #i. Number(s, %n)@i ==> %n << %1 %+ %1 %+ %1 %+ %1

lemma increasing:
  All s %m %n #i #j. Number(s, %m)@i & Number(s, %n)@j & #i < #j ==> %m << %n

lemma second:
  exists-trace Ex s %a #i. Number(s, %a %+ %1)@i

lemma started:
  exists-trace Ex s $A #i. Start(s, $A)@i

end

open Tamarin Tamarin.Semantics TamarinDyLean

/-! ## The data -/

namespace NatData

/-- The variables of `Inc`, as data: `~s` is fresh, `$A` public, `%c` and `%d` are of sort
    `nat`. -/
def s : TheoryTerm := .var ⟨"s", .fresh⟩
def A : TheoryTerm := .var ⟨"A", .pub⟩
def c : TheoryTerm := .var ⟨"c", .nat⟩
def d : TheoryTerm := .var ⟨"d", .nat⟩
/-- `%1` is the application of `%1`, and `a %+ b` that of `%+`. -/
def one : TheoryTerm := .app "%1" []
def plus (a b : TheoryTerm) : TheoryTerm := .app "%+" [a, b]

example : Start.deep =
    { name := "Start",
      premises := [⟨"Fr", false, [s]⟩, ⟨"In", false, [A]⟩],
      actions := [⟨"Start", false, [s, A]⟩],
      conclusions := [⟨"Ctr", false, [s, A, one]⟩] } := rfl

example : Inc.deep =
    { name := "Inc",
      premises := [⟨"Ctr", false, [s, A, c]⟩, ⟨"In", false, [d]⟩],
      actions := [⟨"Number", false, [s, plus c one]⟩, ⟨"Step", false, [.app "h" [plus c d]]⟩],
      conclusions := [⟨"Ctr", false, [s, A, plus c one]⟩, ⟨"Out", false, [.app "pair" [A, c]]⟩] } := rfl

/-- `%+` associates to the left: `%1 %+ %1 %+ %1 %+ %1` is `((%1 %+ %1) %+ %1) %+ %1`. -/
example : small.deep =
    .all (.msg ⟨"s", .msg⟩) (.all (.msg ⟨"n", .nat⟩) (.all (.time ⟨"i"⟩)
      (.imp (.action ⟨"Number", false, [.var ⟨"s", .msg⟩, .var ⟨"n", .nat⟩]⟩ ⟨"i"⟩)
        (.subterm (.var ⟨"n", .nat⟩) (plus (plus (plus one one) one) one))))) := rfl

example : increasing.deep.formula =
    .all (.msg ⟨"s", .msg⟩) (.all (.msg ⟨"m", .nat⟩) (.all (.msg ⟨"n", .nat⟩)
      (.all (.time ⟨"i"⟩) (.all (.time ⟨"j"⟩)
        (.imp
          (.and (.action ⟨"Number", false, [.var ⟨"s", .msg⟩, .var ⟨"m", .nat⟩]⟩ ⟨"i"⟩)
            (.and (.action ⟨"Number", false, [.var ⟨"s", .msg⟩, .var ⟨"n", .nat⟩]⟩ ⟨"j"⟩)
              (.tless ⟨"i"⟩ ⟨"j"⟩)))
          (.subterm (.var ⟨"m", .nat⟩) (.var ⟨"n", .nat⟩))))))) := rfl

example : second.deep.formula =
    .ex (.msg ⟨"s", .msg⟩) (.ex (.msg ⟨"a", .nat⟩) (.ex (.time ⟨"i"⟩)
      (.action ⟨"Number", false, [.var ⟨"s", .msg⟩, plus (.var ⟨"a", .nat⟩) one]⟩ ⟨"i"⟩))) := rfl

/-- The theory as data has the two rules, the restriction and the three lemmas. -/
example : deep.rules = [Start.deep, Inc.deep] := rfl
example : deep.restrictions = [small.deep] := rfl
example : deep.lemmas = [increasing.deep, second.deep, started.deep] := rfl
example : deep.sig.nat = true := rfl

-- Only the right operand needs to be a number. Other right operands,
-- and signatures without natural numbers, stay undecided.
#guard evalNatSubterm sig natOne (natVal 2) == some true
#guard evalNatSubterm sig natOne natOne == some false
#guard evalNatSubterm sig (natVal 2) natOne == some false
#guard evalNatSubterm sig (node "h" [natOne]) natOne == some false
#guard evalNatSubterm sig natOne (node "h" [natOne]) == none
#guard evalNatSubterm { sig with nat := false } natOne (natVal 2) == none

-- The theory is in the fragment of the semantics theorem, with its restriction and its lemma with
-- `<<`: the fragment has the natural numbers and the subterm relation of a theory with them.
#guard semanticsFragment == "in (3 of 3 lemmas)"
#guard deep.fragmentReport.2 == []

/-! ## The rules and their data -/

/-- `Inc` is the rule that its data defines, and that rule is the rule as Tamarin writes it:
    `$A` is a public name that is not a number, `%c` and `%d` are numbers, and `%+` is the
    addition of numbers. -/
example : Inc =
    { name := "Inc",
      Vars := Inc.Vars,
      wf := fun σ => isFresh σ.s = true ∧ isPubName σ.A = true ∧ isNat σ.c = true ∧ isNat σ.d = true,
      nFresh := 0,
      prems := fun σ _ => [.linear (.user (Fact.Ctr σ.s σ.A σ.c)), .linear (.In σ.d)],
      actions := fun σ _ => [Action.Number σ.s (natPlus σ.c natOne),
        Action.Step (app sig "h" [natPlus σ.c σ.d])],
      concs := fun σ _ => [Fact.Ctr σ.s σ.A (natPlus σ.c natOne)],
      outs := fun σ _ => [tuple sig [σ.A, σ.c]] } := Inc.eq_1

example : Inc = Rule.exec sig Inc.deep Inc.Vars Inc.vals Fact.decode? Action.decode? := rfl

/-- The rules agree with the model of their data, for all instantiations. -/
example : Rule.AgreesE Fact.toSemantics Action.toSemantics sig Start.deep Start.Vars Start.vals
    Fact.decode? Action.decode? := Start.agrees
example : Rule.AgreesE Fact.toSemantics Action.toSemantics sig Inc.deep Inc.Vars Inc.vals
    Fact.decode? Action.decode? := Inc.agrees

/-! ## The restriction and the lemmas, and their data -/

/-- The restriction is the model's formula of its data: `%n` ranges over the numbers, and `<<`
    is the subterm relation with the order of the numbers. -/
example (tr : DY.ExecTrace) :
    (∀ (s n : DY.Bytes), isNat n = true → ∀ i : Nat,
      ActionAt tr i (.user (Action.Number s n)) →
        StrictSubtermN n (natPlus (natPlus (natPlus natOne natOne) natOne) natOne)) ↔
    Formula.dsl sig (actAtVia Action.ofSemantics? tr) (fun _ => dflt) (fun _ => 0) small.deep :=
  small.deep_iff tr

example (tr : DY.ExecTrace) :
    (∀ (s m : DY.Bytes), isNat m = true → ∀ n : DY.Bytes, isNat n = true → ∀ i j : Nat,
      ActionAt tr i (.user (Action.Number s m)) ∧ ActionAt tr j (.user (Action.Number s n)) ∧ i < j →
        StrictSubtermN m n) ↔
    Formula.dsl sig (actAtVia Action.ofSemantics? tr) (fun _ => dflt) (fun _ => 0) increasing.deep.formula :=
  increasing.deep_iff tr

/-- A public variable of a theory with numbers ranges over the public names that are not
    numbers. -/
example (tr : DY.ExecTrace) :
    (∃ (s A : DY.Bytes), isPubName A = true ∧ ∃ i : Nat, ActionAt tr i (.user (Action.Start s A))) ↔
    Formula.dsl sig (actAtVia Action.ofSemantics? tr) (fun _ => dflt) (fun _ => 0) started.deep.formula :=
  started.deep_iff tr

/-! ## The model of the data, with numbers -/

example (ρ : Var → DY.Bytes) : Term.ev sig ρ one = natOne := rfl
example (ρ : Var → DY.Bytes) :
    Term.ev sig ρ (plus c one) = natPlus (ρ ⟨"c", .nat⟩) natOne := rfl
example (ρ : Var → DY.Bytes) :
    Term.ev sig ρ (.app "h" [plus c d]) = app sig "h" [natPlus (ρ ⟨"c", .nat⟩) (ρ ⟨"d", .nat⟩)] := rfl
example (b : DY.Bytes) : isPubOf sig b = isPubName b := rfl
example (a b : DY.Bytes) : subtermOf sig a b = StrictSubtermN a b := rfl

/-! ## Axioms

  The kernel checks `R.eq_1` and `R.agrees`, and `L.deep_iff` is proven by unfolding: the
  standard axioms only. -/

/-- info: 'NatData.Inc.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inc.eq_1

/-- info: 'NatData.Inc.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inc.agrees

/-- info: 'NatData.small.deep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms small.deep_iff

/-- info: 'NatData.increasing.deep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms increasing.deep_iff

end NatData

theory SubData begin

functions: add/2 [AC], h/1

rule R:
  [ Fr(~a), Fr(~b) ] -[ A(add(~a, ~b), add(~a, add(~b, h(~a)))) ]-> [ ]

restriction proper:
  All x y #i. A(x, y)@i ==> not (y << x)

lemma sub:
  All x y #i. A(x, y)@i ==> x << y

end

namespace SubData

/-! ## Without numbers -/

example : sub.deep.formula =
    .all (.msg ⟨"x", .msg⟩) (.all (.msg ⟨"y", .msg⟩) (.all (.time ⟨"i"⟩)
      (.imp (.action ⟨"A", false, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ ⟨"i"⟩)
        (.subterm (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩))))) := rfl

example : deep.restrictions = [proper.deep] := rfl
example : deep.lemmas = [sub.deep] := rfl

/-- `<<` has the sub-sums of the AC symbol `add`, which no equation has at its root. -/
example (tr : DY.ExecTrace) :
    (∀ (x y : DY.Bytes) (i : Nat), ActionAt tr i (.user (Action.A x y)) → StrictSubtermAC ["add"] x y) ↔
    Formula.dsl sig (actAtVia Action.ofSemantics? tr) (fun _ => dflt) (fun _ => 0) sub.deep.formula :=
  sub.deep_iff tr

example (tr : DY.ExecTrace) :
    proper tr ↔ Formula.dsl sig (actAtVia Action.ofSemantics? tr) (fun _ => dflt) (fun _ => 0) proper.deep :=
  proper.deep_iff tr

-- The theory is in the fragment of the semantics theorem, with its restriction and its lemma with
-- `<<`: its AC symbol `add` has no neutral element (`TamarinDyLean.subtermInFragment`).
#guard semanticsFragment == "in (1 of 1 lemmas)"
#guard deep.fragmentReport.2 == []

/-- Without numbers the model is as before: an application is built with `app`, `$x` ranges
    over the public names, and `%1` and `%+` are function symbols as any other. -/
example (ρ : Var → DY.Bytes) (t : TheoryTerm) :
    Term.ev sig ρ (.app "h" [t]) = app sig "h" [Term.ev sig ρ t] := rfl
example (ρ : Var → DY.Bytes) : Term.ev sig ρ (.app "%1" []) = app sig "%1" [] := rfl
example (b : DY.Bytes) : isPubOf sig b = isPub b := rfl
example (a b : DY.Bytes) : subtermOf sig a b = StrictSubtermAC ["add"] a b := rfl

end SubData
