/-
  The second example of the reader's guide (`docs/checking-the-embedding.md`, §6): Tamarin's
  syntactic sugar and what the `theory` command generates for it, stated as examples that
  `lake build` checks. One theory with a user equation and a destructor, a private symbol, a
  macro, predicates, `let`, an embedded restriction, a constant, a tuple pattern in `In`, and
  quantifiers over public and fresh variables; then names that Tamarin reads in a way of its
  own (a `let` of a declared constant, `DED`), and the ill-formed theories that the command
  rejects as Tamarin's parser and well-formedness check do (D322, D324, D332, D333).
-/
import TamarinDyLean.ProofFixture
#tamarin_proof_fixture

theory GuideSugar begin

builtins: hashing, symmetric-encryption

functions: mac/2, check/3 [destructor], ok/0, secret/1 [private]
equations: check(mac(m, k), m, k) = ok

macros: tag(x, y) = h(<x, y>)

predicates: Before(#i, #j) <=> #i < #j, Same(x, y) <=> x = y

rule Setup:
  [ Fr(~k) ] --[ Key(~k) ]-> [ !Shared(~k) ]

rule Send:
  let t = tag(~n, $A)
      c = senc(<t, ~n>, k)
  in
  [ Fr(~n), !Shared(k) ]
  --[ Sent(t), _restrict(not (Ex #j. Revealed(k) @ #j & #j < #NOW)) ]->
  [ Out(<c, mac(c, k)>) ]

rule Receive:
  [ !Shared(k), In(<c, m>) ] --[ Eq(check(m, c, k), ok), Got(sdec(c, k)) ]-> [ St(c, m, 'done') ]

rule Reveal:
  [ !Shared(k) ] --[ Revealed(k) ]-> [ Out(k) ]

restriction Equality: All x y #i. Eq(x, y) @ #i ==> Same(x, y)

lemma Order:
  All t #i x #j. Sent(t) @ #i & Got(x) @ #j ==> Before(#i, #j) | Ex k #r. Revealed(k) @ #r

lemma PubFresh:
  All $A ~n #i. Sent(h(<~n, $A>)) @ #i ==> Ex k #j. Key(k) @ #j & #j < #i

end

namespace GuideSugar

open Tamarin

/-! ## The signature: symbols and equations as data -/

/-- The builtins' signatures merged with the theory's own symbols and equation; `check` is a
    destructor and `secret` private. -/
example : sig =
    ((Semantics.Signature.pairing.merge Semantics.Signature.hashing).merge Semantics.Signature.symmetricEncryption).merge
      { funs := [⟨"mac", 2, false⟩, ⟨"check", 3, false⟩, ⟨"ok", 0, false⟩, ⟨"secret", 1, true⟩],
        rules := [⟨.app "check" [.app "mac" [.var 0, .var 1], .var 0, .var 1], .app "ok" []⟩],
        destructors := ["check"] } := rfl

section Values

/-- Two fresh values and a public name, as concrete messages. -/
def m : DY.Bytes := freshValue 1
def k : DY.Bytes := freshValue 2
def a : DY.Bytes := pub "a"

-- The user equation and a builtin's equation hold of the values that `app` builds.
#guard app sig "check" [app sig "mac" [m, k], m, k] = app sig "ok" []
#guard app sig "sdec" [app sig "senc" [m, k], k] = m
#guard app sig "fst" [tuple sig [m, k, a]] = m
-- An application that no equation rewrites stays a term.
#guard app sig "check" [app sig "mac" [m, k], m, a] = node "check" [node "mac" [m, k], m, a]
-- The attacker applies a destructor only where an equation rewrites, and no private symbol.
#guard sig.canApply "check" [app sig "mac" [m, k], m, k] = true
#guard sig.canApply "check" [app sig "mac" [m, k], m, a] = false
#guard sig.canApply "mac" [m, k] = true
#guard sig.canApply "secret" [m] = false

end Values

/-! ## `let` and macros -/

/-- `let t = tag(~n, $A)`: the macro is expanded, and the binding is a definition. -/
example (σ : Send.Vars) (fr : Vector DY.Bytes 1) :
    Send.t σ fr = app sig "h" [tuple sig [Send.n fr, σ.A]] := rfl

/-- `let c = senc(<t, ~n>, k)` sees the earlier binding. -/
example (σ : Send.Vars) (fr : Vector DY.Bytes 1) :
    Send.c σ fr = app sig "senc" [tuple sig [Send.t σ fr, Send.n fr], σ.k] := rfl

/-! ## An embedded restriction -/

/-- `_restrict(φ)` is an action of the rule, with the rule's terms that `φ` mentions … -/
example : Send =
    { name := "Send", Vars := Send.Vars,
      wf := fun σ => IsNormal sig σ.k ∧ isPub σ.A = true,
      nFresh := 1,
      prems := fun σ _ => [Prem.persistent (LFact.user (Fact.Shared σ.k))],
      actions := fun σ fr => [Action.Sent (Send.t σ fr), Action.Restr_Send_1 σ.k],
      concs := fun _ _ => [],
      outs := fun σ fr => [tuple sig [Send.c σ fr, app sig "mac" [Send.c σ fr, σ.k]]] } := Send.eq_1

/-- … and a restriction of the theory about that action (`#NOW` is the rule instance's
    timepoint). -/
example (tr : DY.ExecTrace) : Restr_Send_1 tr =
    ∀ (x : DY.Bytes) (NOW : Nat), ActionAt tr NOW (LAction.user (Action.Restr_Send_1 x)) →
      ¬ ∃ j, ActionAt tr j (LAction.user (Action.Revealed x)) ∧ j < NOW := rfl

/-- All restrictions, written and embedded, are a hypothesis of every lemma. -/
example (tr : DY.ExecTrace) : Restrictions tr = (Restr_Send_1 tr ∧ Equality tr ∧ True) := rfl

/-! ## A premise `In` with a pattern, a destructor in an action, a constant -/

example : Receive =
    { name := "Receive", Vars := Receive.Vars,
      wf := fun σ => IsNormal sig σ.k ∧ IsNormal sig σ.c ∧ IsNormal sig σ.m,
      nFresh := 0,
      prems := fun σ _ => [Prem.persistent (LFact.user (Fact.Shared σ.k)),
                           Prem.linear (LFact.In (tuple sig [σ.c, σ.m]))],
      actions := fun σ _ => [Action.Eq (app sig "check" [σ.m, σ.c, σ.k]) (app sig "ok" []),
                             Action.Got (app sig "sdec" [σ.c, σ.k])],
      concs := fun σ _ => [Fact.St σ.c σ.m (pub "done")],
      outs := fun _ _ => [] } := Receive.eq_1

/-! ## Predicates and quantifiers -/

/-- The predicate `Same(x, y)` is inlined. -/
example (tr : DY.ExecTrace) : Equality tr =
    ∀ (x y : DY.Bytes) (i : Nat), ActionAt tr i (LAction.user (Action.Eq x y)) → x = y := rfl

/-- The predicate `Before(#i, #j)` is inlined; timepoints are trace indices. -/
example : Order =
    AllTraces Action transition Restrictions fun tr =>
      ∀ (t : DY.Bytes) (i : Nat) (x : DY.Bytes) (j : Nat),
        ActionAt tr i (LAction.user (Action.Sent t)) ∧ ActionAt tr j (LAction.user (Action.Got x)) →
          i < j ∨ ∃ (k : DY.Bytes) (r : Nat), ActionAt tr r (LAction.user (Action.Revealed k)) := rfl

/-- `$A` ranges over the public names and `~n` over the fresh values; a message variable
    (`k`) over all values. -/
example : PubFresh =
    AllTraces Action transition Restrictions fun tr =>
      ∀ (A : DY.Bytes), isPub A = true → ∀ (n : DY.Bytes), isFresh n = true → ∀ (i : Nat),
        ActionAt tr i (LAction.user (Action.Sent (app sig "h" [tuple sig [n, A]]))) →
          ∃ (k : DY.Bytes) (j : Nat), ActionAt tr j (LAction.user (Action.Key k)) ∧ j < i := rfl

end GuideSugar

/-! ## Names that Tamarin reads in its own way (D332, D333) -/

theory GuideNames begin
functions: c/0, f/1
-- `c` is a declared constant: Tamarin reads `c` as the constant, and the `let` binds nothing.
rule A: let c = f('a') in [ ] --[ A(c) ]-> [ ]
-- `DED` and `Ded` are one fact, as `OUT` and `Out` are (Tamarin's special names).
rule B: [ Fr(~x) ] --> [ Ded(~x) ]
rule C: [ DED(x) ] --[ Got(x) ]-> [ ]
end

namespace GuideNames

open Tamarin

example (σ : A.Vars) (fr : Vector DY.Bytes 0) : A.actions σ fr = [Action.A (app sig "c" [])] := by
  simp [A]

example (σ : C.Vars) (fr : Vector DY.Bytes 0) :
    C.prems σ fr = [Prem.linear (LFact.user (Fact.Ded σ.x))] := by simp [C]

example (σ : B.Vars) (fr : Vector DY.Bytes 1) : B.concs σ fr = [Fact.Ded (B.x fr)] := by simp [B]

end GuideNames

/-! ## Ill-formed theories that the command rejects, as Tamarin's check reports them -/

/--
error: fact `F` is used both as a linear fact (`F(…)`) and as a persistent fact (`!F(…)`), here in rule `Use`. Tamarin treats them as two different facts and reports the theory as ill-formed ("Fact multiplicity issues"); use two names
-/
#guard_msgs in
theory GuideTwoMultiplicities begin
rule Make: [ Fr(~x) ] --[ Made(~x) ]-> [ F(~x) ]
rule Use: [ !F(x) ] --[ Used(x) ]-> [ ]
end

/--
error: rule `Leak`: `K` cannot be an action of a rule: Tamarin reserves the name and reports the rule as ill-formed ("Reserved names")
-/
#guard_msgs in
theory GuideReservedAction begin
rule Leak: [ Fr(~x) ] --[ K(~x) ]-> [ ]
end

/--
error: rule `A`: `Fr($y)`: a `Fr` fact must use a fresh or a message variable (Tamarin reports the rule as ill-formed, and it never fires)
-/
#guard_msgs in
theory GuideFreshPublic begin
rule A: [ Fr($y) ] --[ A($y) ]-> [ Out($y) ]
end

/--
error: `K` is the attacker's action `K(m)`: it takes one argument and is not persistent (for Tamarin, `K` with another arity or a `!` is a different, reserved fact)
-/
#guard_msgs in
theory GuideKArity begin
rule A: [ In(x) ] --[ A(x) ]-> [ ]
lemma k2: exists-trace Ex x y #i. K(x, y) @ #i
end

/--
error: fact `In` used with arity 2 instead of arity one
-/
#guard_msgs in
theory GuideInArity begin
rule A: [ In(x, y) ] --[ A(x) ]-> [ ]
end
