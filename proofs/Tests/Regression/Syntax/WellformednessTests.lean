/-
  Tamarin's well-formedness checks and parser decisions against the `theory` command
  (`docs/tamarin-wellformedness.md` has the table; D336–D341). A theory written in a Lean file
  does not pass Tamarin, so the `theory` command itself must read it as Tamarin does, or reject
  it. This file has, as checks of `lake build`:

  * theories that the command accepts with a reading that is easy to get wrong, and `example`s
    that state the generated definitions (`WfNames`, `WfSorts`);
  * theories that the command rejects, each under `#guard_msgs` with its error: the cases in
    which it used to accept a theory with another meaning than Tamarin's (D336, D338, D339),
    and theories that Tamarin rejects or reports as well, or that only the command rejects;
  * rules with unbound variables, which the command accepts with a warning (D340).

  Each theory in Tamarin's spelling was also run through Tamarin 1.13.0 (`tamarin-prover
  --prove`); the comments give Tamarin's outcome. `Tests/Regression/GuideExamples/GuideSugar.lean` has the
  earlier cases (D322, D324, D332, D333).
-/
import TamarinDyLean.ProofFixture
#tamarin_proof_fixture

/-! ## Names that are constants wherever they occur (D332, D337)

  Tamarin's parser reads a bare name as a nullary function symbol or a macro without parameters
  if one is declared, before it tries a variable. So such a name is never a variable, also where
  a macro's parameter, a predicate's parameter or a `let` binds it: the binding binds nothing.
  Tamarin verifies `pred`, `macroConst` and `letMacro` and falsifies `macroParam`. -/

theory WfNames begin
functions: c/0, f/1
macros: m(c) = f(c), k() = 'k'
predicates: P(c) <=> Ex #i. C(c) @ i
rule A: [ ] --[ A(m('a')) ]-> [ ]
rule B: let k = f('a') in [ ] --[ B(k) ]-> [ ]
rule C: [ In(c()) ] --[ C(c) ]-> [ ]
lemma pred: exists-trace "P('b')"
lemma macroConst: exists-trace "Ex #i. A(f(c)) @ i"
lemma macroParam: exists-trace "Ex #i. A(f('a')) @ i"
lemma letMacro: exists-trace "Ex #i. B('k') @ i"
end

namespace WfNames

open Tamarin

/-- `m('a')` is `f(c)` with the constant `c`: the macro's parameter `c` binds nothing. -/
example (σ : A.Vars) (fr : Vector DY.Bytes 0) :
    A.actions σ fr = [Action.A (app sig "f" [app sig "c" []])] := by simp [A]

/-- `k` is the macro `k()`: the `let` binds nothing. -/
example (σ : B.Vars) (fr : Vector DY.Bytes 0) : B.actions σ fr = [Action.B (pub "k")] := by simp [B]

/-- `c()` and `c` are the constant. -/
example (σ : C.Vars) (fr : Vector DY.Bytes 0) :
    C.prems σ fr = [Prem.linear (LFact.In (app sig "c" []))] ∧ C.actions σ fr = [Action.C (app sig "c" [])] := by
  simp [C]

/-- `P('b')` is `Ex #i. C(c) @ i` with the constant `c`: the predicate's parameter binds nothing. -/
example : pred = ExistsTrace Action transition Restrictions fun tr =>
    ∃ i, ActionAt tr i (LAction.user (Action.C (app sig "c" []))) := rfl

end WfNames

/-! ## Sorts, timepoints, precedence and multiplicities

  Tamarin's verdicts: `teq` falsified, `twoSorts` verified, `prec` verified, `quantScope`
  falsified, `sorted` verified, `missing` falsified. It reports the action `D` used with two
  multiplicities ("Fact multiplicity issues") and the quantifiers of `sorted` ("Quantifier
  sorts"), and reads both as written here. -/

theory WfSorts begin
builtins: diffie-hellman, xor
-- `let x` binds the message variable `x` only: `~x` is another variable
rule A: let x = 'a' in [ Fr(~x), In($z) ] --[ A(x, ~x, $z) ]-> [ ]
-- `DH_neutral`, `one` and `zero` are constants of the builtins; `D` and `!D` are two actions
rule C: [ In(x) ] --[ C(DH_neutral, one, zero), D(x), !D(x) ]-> [ ]
-- `#i = j` is an equality of timepoints (`i = j` is not, and `i = #j` is a parse error for Tamarin)
lemma teq: all-traces "All x #i #j. D(x) @ i & D(x) @ j ==> #i = j"
-- `x` and `#x` are two variables
lemma twoSorts: exists-trace "Ex x #x. D(x) @ x"
-- `not` binds tighter than `&`, `&` than `|`, `|` than `==>`
lemma prec: all-traces "not T | T & F ==> F"
-- a quantifier's formula extends as far as possible, also below `not` and `&`
lemma quantScope: all-traces "not Ex #i. D('a') @ i & Ex #j. !D('a') @ j"
-- `x:pub`, `y:fresh` and `i:node` are `$x`, `~y` and `#i`
lemma sorted: exists-trace "Ex x:pub y:fresh i:node. A('a', ~y, $x) @ i"
-- an action that no rule has: the atom is false (Tamarin: no warning by default)
lemma missing: exists-trace "Ex #i. Nope('a') @ i"
end

namespace WfSorts

open Tamarin

example (σ : A.Vars) (fr : Vector DY.Bytes 1) :
    A.actions σ fr = [Action.A (pub "a") (A.x fr) σ.z] := by simp [A]

example (σ : C.Vars) (fr : Vector DY.Bytes 0) :
    C.actions σ fr = [Action.C (app sig "DH_neutral" []) (app sig "one" []) (app sig "zero" []),
                      Action.D σ.x, Action.«!D» σ.x] := by simp [C]

example : teq = AllTraces Action transition Restrictions fun tr =>
    ∀ (x : DY.Bytes) (i j : Nat),
      ActionAt tr i (LAction.user (Action.D x)) ∧ ActionAt tr j (LAction.user (Action.D x)) → i = j := rfl

example : twoSorts = ExistsTrace Action transition Restrictions fun tr =>
    ∃ (x : DY.Bytes) (x_t : Nat), ActionAt tr x_t (LAction.user (Action.D x)) := rfl

example : prec = AllTraces Action transition Restrictions fun _ => (¬ True ∨ (True ∧ False)) → False := rfl

example : quantScope = AllTraces Action transition Restrictions fun tr =>
    ¬ ∃ i, ActionAt tr i (LAction.user (Action.D (pub "a"))) ∧
        ∃ j, ActionAt tr j (LAction.user (Action.«!D» (pub "a"))) := rfl

example : sorted = ExistsTrace Action transition Restrictions fun tr =>
    ∃ x, isPub x = true ∧ ∃ y, isFresh y = true ∧ ∃ i, ActionAt tr i (LAction.user (Action.A (pub "a") y x)) := rfl

example : missing = ExistsTrace Action transition Restrictions fun tr =>
    ∃ i, ActionAt tr i (LAction.user (Action.Nope (pub "a"))) := rfl

end WfSorts

/-! # Theories that the command rejects, or accepts with a warning -/

/-! ## A constant is declared before its first use (D336) -/

/- Tamarin reads a theory in order: the rule's `c` is a variable (probe a01: the lemma
    `exists-trace "Ex #i. A('x') @ i"` is verified, without a warning). -/
/--
error: `c` is declared here as a constant, but it is used above this declaration. Tamarin reads a theory in order: above the declaration `c` is a variable, and only below it a constant. Declare `c` before its first use, or rename the variable
-/
#guard_msgs in
theory WfConstAfterUse begin
rule A: [ In(c) ] --[ A(c) ]-> [ ]
functions: c/0
lemma var_reading: exists-trace "Ex #i. A('x') @ i"
end

/- The same for a macro without parameters (probe a02). -/
/--
error: `m` is declared here as a macro without parameters, but it is used above this declaration. Tamarin reads a theory in order: above the declaration `m` is a variable, and only below it a macro without parameters. Declare `m` before its first use, or rename the variable
-/
#guard_msgs in
theory WfMacroAfterUse begin
rule A: [ In(m) ] --[ A(m) ]-> [ ]
macros: m() = 'k'
lemma var_reading: exists-trace "Ex #i. A('x') @ i"
end

/- The same for a builtin's constant (probe h09: `true` of `signing`). -/
/--
error: `true` is declared here as a constant of the builtin `signing`, but it is used above this declaration. Tamarin reads a theory in order: above the declaration `true` is a variable, and only below it a constant of the builtin `signing`. Declare `true` before its first use, or rename the variable
-/
#guard_msgs in
theory WfBuiltinAfterUse begin
rule A: [ In(true) ] --[ A(true) ]-> [ ]
builtins: signing
lemma var_reading: exists-trace "Ex #i. A('x') @ i"
end

/- `DH_neutral` is a reserved word of Tamarin's parser: the constant also above the builtin's
    declaration, so the error of D336 does not apply to it. -/
theory WfDHNeutralAboveBuiltin begin
rule A: [ ] --[ A(DH_neutral) ]-> [ ]
builtins: diffie-hellman
end

example (σ : WfDHNeutralAboveBuiltin.A.Vars) (fr : Vector DY.Bytes 0) :
    WfDHNeutralAboveBuiltin.A.actions σ fr =
      [WfDHNeutralAboveBuiltin.Action.A (Tamarin.app WfDHNeutralAboveBuiltin.sig "DH_neutral" [])] := by
  simp [WfDHNeutralAboveBuiltin.A]

/- A public name in an equation (probe f01): a parse error in Tamarin; the command used to read
    the name as the equation's first variable, that is `f(x) = x` (D342). -/
/--
error: an equation is built from variables and function symbols only: a public name such as `'a'` cannot occur in it (a parse error in Tamarin)
-/
#guard_msgs in
theory WfPublicNameInEquation begin
functions: f/1
equations: f('a') = 'b'
rule A: [ ] --[ A(f('a')) ]-> [ ]
end

/-! ## Every variable of a formula is bound, with its sort (D338) -/

/- `x` and `~x` are two variables (probe b01): the formula's `x` is free. -/
/--
error: the variable `x` of the formula is not bound by a quantifier (it binds `~x`, which is another variable). For Tamarin it is a free variable, which its well-formedness check reports ("Formula terms")
-/
#guard_msgs in
theory WfFreeVarSort begin
rule A: [ Fr(~x) ] --[ A(~x) ]-> [ ]
lemma l: exists-trace "Ex ~x #i. A(x) @ i"
end

/- Tamarin reads `i = j` without `#` as an equality of two free message variables (probe b03:
    "Formula terms", and the lemma is falsified). -/
/--
error: the variable `i` of the formula is not bound by a quantifier (it binds the timepoint `#i`: write `#i`, Tamarin reads `i = j` without `#` as an equality of messages). For Tamarin it is a free variable, which its well-formedness check reports ("Formula terms")
-/
#guard_msgs in
theory WfBareTimeEq begin
rule A: [ ] --[ A() ]-> [ ]
lemma l: all-traces "All #i #j. A() @ i & A() @ j ==> i = j"
end

/- A free message variable (probe b15). -/
/--
error: the variable `y` of the formula is not bound by a quantifier. For Tamarin it is a free variable, which its well-formedness check reports ("Formula terms")
-/
#guard_msgs in
theory WfFreeVar begin
rule A: [ ] --[ A('a') ]-> [ ]
lemma l: exists-trace "Ex #i. A(y) @ i"
end

/- A free timepoint (probe b11). -/
/--
error: unbound timepoint `#j`
-/
#guard_msgs in
theory WfFreeTime begin
rule A: [ ] --[ A('a') ]-> [ ]
lemma l: all-traces "All #i. A('a') @ i ==> i < j"
end

/- A message variable used as a timepoint (probe b12). -/
/--
error: unbound timepoint `#x` (the formula binds `x`, which is not a timepoint)
-/
#guard_msgs in
theory WfMsgAsTime begin
rule A: [ ] --[ A('a') ]-> [ ]
lemma l: exists-trace "Ex x #i. A(x) @ i & i < x"
end

/- A binder without `#` is a message variable (probe b13; an error before D338 too). -/
/--
error: unbound timepoint `#i`
-/
#guard_msgs in
theory WfBinderNotTime begin
rule A: [ ] --[ A('a') ]-> [ ]
lemma l: all-traces "All i. A('a') @ i ==> F"
end

/- A free variable of a predicate's formula would be captured where the predicate is used (probe
    b16: for Tamarin `Ex y. P(y)` is `Ex y. Ex #i. A(y, y')` with `y'` free, and verified). -/
/--
error: predicate `P`: the variable `y` of its formula is neither a parameter nor bound in it. In a lemma or a restriction it is a free variable, which Tamarin's well-formedness check reports ("Formula terms")
-/
#guard_msgs in
theory WfPredicateFreeVar begin
rule A: [ ] --[ A('a', 'b') ]-> [ ]
predicates: P(x) <=> Ex #i. A(x, y) @ i
lemma l: exists-trace "Ex y. P(y)"
end

/- A restriction, likewise. -/
/--
error: the variable `x` of the formula is not bound by a quantifier. For Tamarin it is a free variable, which its well-formedness check reports ("Formula terms")
-/
#guard_msgs in
theory WfRestrictionFreeVar begin
rule A: [ ] --[ A('a') ]-> [ ]
restriction r: "All #i. A(x) @ i ==> F"
end

/-! ## No reducible function symbol in a formula (D339) -/

/- Probe d02: Tamarin reports "Formula terms" and falsifies the lemma (no action equals the
    term `g(f(x))` as written); in the model `g(f(x))` is `x` and the lemma would hold. -/
/--
error: lemma `red`: the formula applies the reducible function symbol `g` (in `g(f(x))`). Tamarin's well-formedness check reports it ("Formula terms") and compares the formula's terms without rewriting them, whereas here a term stands for its normal form; write the term in normal form, or let a rule log it in an action
-/
#guard_msgs in
theory WfReducibleLemma begin
functions: f/1, g/1
equations: g(f(x)) = x
rule A: [ Fr(~x) ] --[ A(~x) ]-> [ ]
lemma red: exists-trace "Ex x #i. A(g(f(x))) @ i"
end

/- A restriction (probe h11). -/
/--
error: restriction `red`: the formula applies the reducible function symbol `g` (in `g(x)`). Tamarin's well-formedness check reports it ("Formula terms") and compares the formula's terms without rewriting them, whereas here a term stands for its normal form; write the term in normal form, or let a rule log it in an action
-/
#guard_msgs in
theory WfReducibleRestriction begin
functions: f/1, g/1
equations: g(f(x)) = x
rule A: [ In(x) ] --[ Eq(g(x), 'a') ]-> [ ]
restriction red: "All x #i. Eq(g(x), 'b') @ i ==> F"
end

/- The builtins' reducible symbols: `fst`, and `^` (Tamarin's `dhReducibleFunSig`). -/
/--
error: lemma `l`: the formula applies the reducible function symbol `fst` (in `fst(x)`). Tamarin's well-formedness check reports it ("Formula terms") and compares the formula's terms without rewriting them, whereas here a term stands for its normal form; write the term in normal form, or let a rule log it in an action
-/
#guard_msgs in
theory WfReducibleFst begin
rule A: [ In(x) ] --[ A(x) ]-> [ ]
lemma l: exists-trace "Ex x y #i. A(x) @ i & y = fst(x)"
end

/--
error: lemma `l`: the formula applies the reducible function symbol `exp` (in `('g')^(x)`). Tamarin's well-formedness check reports it ("Formula terms") and compares the formula's terms without rewriting them, whereas here a term stands for its normal form; write the term in normal form, or let a rule log it in an action
-/
#guard_msgs in
theory WfReducibleExp begin
builtins: diffie-hellman
rule A: [ In(x) ] --[ A('g'^x) ]-> [ ]
lemma l: exists-trace "Ex x #i. A('g'^x) @ i"
end

/-! ## Unbound variables of a rule: a warning, in Tamarin's spelling (D340)

  The command accepts these theories with the literal reading and warns, as Tamarin does
  ("Unbound variables"). It cannot reject them: the rules of a SAPIC `lookup` have unbound
  variables by design. The converter's output, in the DSL's spelling, has passed Tamarin's check
  and gets no warning (`WfUnboundDsl` below). -/

/- Probe h07: Tamarin's lemma `early` (the attacker knows `~k` before rule `B` generates it) is
    falsified, whereas read literally rule `A` may output any message, also a fresh value that is
    generated later. -/
/--
warning: rule `A`: the variable `x` occurs in an action or a conclusion but in no premise. Tamarin reports this ("Unbound variables") unless a SAPIC `lookup` binds the variable, and its verdicts can then differ from the rule as it is read here: `x` stands for any message, also for a fresh value that is generated later
-/
#guard_msgs in
theory WfUnbound begin
rule A: [ ] --[ A(x) ]-> [ Out(x) ]
rule B: [ Fr(~k) ] --[ B(~k) ]-> [ ]
lemma early: exists-trace "Ex k #i #j. B(k) @ i & K(k) @ j & j < i"
end

/- `x` and `~x` are two variables (probe e03). -/
/--
warning: rule `A`: the variable `~x` occurs in an action or a conclusion but in no premise. Tamarin reports this ("Unbound variables") unless a SAPIC `lookup` binds the variable, and its verdicts can then differ from the rule as it is read here: `~x` stands for any fresh value, also for a fresh value that is generated later
-/
#guard_msgs in
theory WfUnboundSort begin
rule A: [ Fr(x) ] --[ A(~x) ]-> [ ]
end

/- A free variable of an embedded restriction is a variable of the rule. -/
/--
warning: rule `A`: the variable `y` occurs in an action or a conclusion but in no premise. Tamarin reports this ("Unbound variables") unless a SAPIC `lookup` binds the variable, and its verdicts can then differ from the rule as it is read here: `y` stands for any message, also for a fresh value that is generated later
-/
#guard_msgs in
theory WfUnboundRestrict begin
rule A: [ In(x) ] --[ A(x), _restrict(not (x = y)) ]-> [ ]
end

/- The same rule in the DSL's spelling: no warning. -/
#guard_msgs in
theory WfUnboundDsl begin
rule A: [ ] -[ A(x) ]-> [ Out(x) ]
end

/-! ## Symbols with one arity -/

/- For Tamarin `A/1` and `A/2` are two actions (probe c02, "Fact arity issues"); `Action` has one
    constructor per name. -/
/--
error: action `A` is used with arities 1 and 2, here in rule `A`. Tamarin treats them as two different facts and reports the theory as ill-formed ("Fact arity issues"); use two names
-/
#guard_msgs in
theory WfActionArities begin
rule A: [ ] --[ A('x'), A('x', 'y') ]-> [ ]
end

/- Probe c03. -/
/--
error: action `A` is used with arities 1 and 2, here in lemma `l`. Tamarin treats them as two different facts and reports the theory as ill-formed ("Fact arity issues"); use two names
-/
#guard_msgs in
theory WfLemmaActionArity begin
rule A: [ ] --[ A('x') ]-> [ ]
lemma l: exists-trace "Ex x y #i. A(x, y) @ i"
end

/- Probe c04 ("Fact arity issues"). -/
/--
error: fact `S` is used with arities 1 and 2
-/
#guard_msgs in
theory WfFactArities begin
rule A: [ ] --> [ S('a') ]
rule B: [ S(x, y) ] --[ B() ]-> [ ]
end

/- Probe a12: for Tamarin a parse error. -/
/--
error: function symbol f/2 (public, constructor) is already declared as f/1 (public, constructor), by a builtin or an earlier declaration (for Tamarin a parse error: conflicting arities/options)
-/
#guard_msgs in
theory WfFunArities begin
functions: f/1, f/2
rule A: [ ] --[ A(f('a'), f('a', 'b')) ]-> [ ]
end

/- Probe a14: a builtin's symbol with another arity. -/
/--
error: function symbol h/2 (public, constructor) is already declared as h/1 (public, constructor), by a builtin or an earlier declaration (for Tamarin a parse error: conflicting arities/options)
-/
#guard_msgs in
theory WfBuiltinArity begin
builtins: hashing
functions: h/2
rule A: [ ] --[ A(h('a', 'b')) ]-> [ ]
end

/- Probe i06. -/
/--
error: unknown function symbol `f/1`
-/
#guard_msgs in
theory WfWrongArity begin
functions: f/2
rule A: [ In(x) ] --[ A(f(x)) ]-> [ ]
end

/-! ## Other theories that Tamarin and the command reject, or that only the command rejects -/

/- Tamarin's check "Special facts": `Out` is not a premise, `Fr` and `In` are not conclusions. -/
/--
error: rule `A`: `Out` cannot be a premise
-/
#guard_msgs in
theory WfOutPremise begin
rule A: [ Out(x) ] --[ A(x) ]-> [ ]
end

/--
error: rule `A`: `In` cannot be a conclusion
-/
#guard_msgs in
theory WfInConclusion begin
rule A: [ Fr(~x) ] --[ A(~x) ]-> [ In(~x) ]
end

/- A timepoint in a rule's term (probe b07): for Tamarin a parse error. -/
/--
error: the timepoint `#i` cannot occur in a term: only a predicate takes a timepoint as an argument (for Tamarin this is a parse error)
-/
#guard_msgs in
theory WfTimeInRule begin
rule A: [ In(#i) ] --[ A(#i) ]-> [ ]
end

/- Probe d04: for Tamarin "duplicate predicate". -/
/--
error: predicate `P` is declared twice (for Tamarin an error: duplicate predicate)
-/
#guard_msgs in
theory WfDuplicatePredicate begin
rule A: [ ] --[ A('a') ]-> [ ]
predicates: P(x) <=> Ex #i. A(x) @ i
predicates: P(x) <=> F
lemma l: exists-trace "P('a')"
end

/- Probe d05: for Tamarin "undefined predicate P/2". -/
/--
error: predicate `P` expects 1 arguments
-/
#guard_msgs in
theory WfPredicateArity begin
rule A: [ ] --[ A('a') ]-> [ ]
predicates: P(x) <=> Ex #i. A(x) @ i
lemma l: exists-trace "P('a', 'b')"
end

/- Probe a08: Tamarin reads `1` as `one` without the builtin, and then fails in Maude. -/
/--
error: `1` (the unit of Diffie-Hellman exponents) needs `builtins: diffie-hellman`
-/
#guard_msgs in
theory WfOneWithoutDH begin
rule A: [ ] --[ A(1) ]-> [ ]
end

/- Probe a09: for Tamarin `2` is a variable (a name may start with a digit); not supported here. -/
/--
error: the only number in a term is `1`, the unit of Diffie-Hellman exponents
-/
#guard_msgs in
theory WfNumber begin
rule A: [ In(2) ] --[ A(2) ]-> [ ]
end

/- Probe d09: Tamarin reports the fresh constant `~'n'` in a formula ("Formula terms"), and in a rule ("Fresh
    public constants"). -/
/--
error: fresh constants `~'n'` are not supported in v1
-/
#guard_msgs in
theory WfFreshName begin
rule A: [ Fr(~x) ] --[ A(~x) ]-> [ ]
lemma l: exists-trace "Ex x #i. A(x) @ i & x = ~'c'"
end

/- Probe h15: `c` is the constant (D332), and `Fr` of a constant is ill-formed for Tamarin too. -/
/--
error: rule `A`: `Fr` must have a single variable argument
-/
#guard_msgs in
theory WfFrConstant begin
functions: c/0
rule A: let c = 'a' in [ Fr(c) ] --[ A(c) ]-> [ ]
end

/- Probe f02: Tamarin accepts sorted variables in equations (the equation then applies to public
    names only); not supported here. -/
/--
error: equations with public or fresh variables (`$x`, `~x`) are not supported: their matching depends on the sort (planned for v3, design decision D14)
-/
#guard_msgs in
theory WfSortedEquation begin
functions: f/1, ok/0
equations: f($x) = ok
end

/- Probe f03: for Tamarin "Not a correct equation". -/
/--
error: the right-hand side of an equation may only use variables of the left-hand side
-/
#guard_msgs in
theory WfEquationVars begin
functions: f/1, g/1
equations: f(x) = g(y)
end
