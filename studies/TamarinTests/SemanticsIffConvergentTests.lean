/-
  Tests of `#tamarin_semantics_iff` for theories whose equations are not subterm-convergent
  (`equations [convergent]:`, design document §15.8): the theorem `semantics_iff_dsl` covers them when
  rewriting at the root gives normal forms, which the kernel checks (`rulesStable`,
  `Equations/ConvergentCheck.lean`), and the command proves its hypotheses for each theory, and
  `L.semantics_iff` for each lemma `L`, without hypotheses and with Lean's standard axioms only.

  Each theory has a module of its own in `TamarinTests/SemanticsIffConvergent/`. Three corpus theories
  have blind signatures, whose equation `unblind(sign(blind(m, r), k), r) = sign(m, k)` has a
  right-hand side that is neither a subterm of the left-hand side nor ground
  (`Chaum_Unforgeability`, `FOO_Eligibility`, and `Chaum_Offline_Anonymity` with the built-in
  `xor`). `Okamoto_Eligibilty` has trapdoor commitments, whose left-hand sides overlap, and `CTA`
  (`issue216.spthy`) has an equation whose right-hand side can be rewritten again, with derived
  rules; for these two the confluence of the equations is proven by the check that all critical
  pairs join. The derived rules are rules of the model only: the equational theory of the
  semantics has the equations that the theory states, and the adversary's deconstruction
  rules come from them (the last two sections).
-/
import TamarinTests.SemanticsIffConvergent.ChaumUnforgeability
import TamarinTests.SemanticsIffConvergent.FOOEligibility
import TamarinTests.SemanticsIffConvergent.ChaumOffline
import TamarinTests.SemanticsIffConvergent.OkamotoEligibility
import TamarinTests.SemanticsIffConvergent.Issue216

open Tamarin Tamarin.Semantics TamarinDyLean

/-- The theories above are in the fragment, by the kernel's evaluation of the report, although
    their equations are not subterm-convergent. -/
example : Chaum_Unforgeability.deep.fragmentFailsK = [] ∧
    Chaum_Unforgeability.deep.sig.subtermConvergentK = false := by decide +kernel
example : FOO_Eligibility.deep.fragmentFailsK = [] := by decide +kernel
example : Chaum_Offline_Anonymity.deep.fragmentFailsK = [] := by decide +kernel
example : Okamoto_Eligibilty.deep.fragmentFailsK = [] := by decide +kernel

/-- The equations of trapdoor commitments overlap, so the check without overlaps fails for
    them; all their critical pairs join. The same holds with the derived rules of `CTA`. -/
example : Okamoto_Eligibilty.deep.sig.rules.all (Equation.overlapFree Okamoto_Eligibilty.deep.sig.rules) = false ∧
    equationsCheckC Okamoto_Eligibilty.deep.sig.rules = true := by decide +kernel
example : CTA.deep.sig.rules.all (Equation.overlapFree CTA.deep.sig.rules) = false ∧
    equationsCheckC CTA.deep.sig.rules = true := by decide +kernel

/-- Without its derived rules, the equations of `CTA` do not pass the check: rewriting
    `comb(pdec(enc(m, pk(plus(a, b))), a), pdec(enc(m, pk(plus(a, b))), b))` at the root gives
    a term that can be rewritten again. -/
example : rulesStable CTA.deep.sig.stated = false := by decide +kernel

/-! ## The equational theory has no derived rules

  The model of `CTA` normalises with seven rules: the five equations of the theory (two of them
  for pairs) and two derived rules. The equations of the signature (`Signature.equations`,
  `Tamarin/Semantics/BuiltinEquationalTheories.lean`), with respect to which the semantics is given, are the
  five equations. The derived rules follow from them, which is a condition of the fragment
  (`Signature.derivedFollow`, `Equations/DerivedRules.lean`) that the kernel evaluates. -/

#guard CTA.deep.sig.equations.map (fun e => e.lhs.spthy ++ " = " ++ e.rhs.spthy) =
  ["fst(pair(x0, x1)) = x0", "snd(pair(x0, x1)) = x1", "dec(enc(x0, pk(x1)), x1) = x0",
   "comb(pdec(x0, x1), pdec(x0, x2)) = dec(x0, plus(x1, x2))",
   "transform(pdec(x0, x1)) = dec(x0, x1)"]

#guard CTA.deep.sig.derived.map (fun e => e.lhs.spthy ++ " = " ++ e.rhs.spthy) =
  ["comb(pdec(enc(x0, pk(plus(x1, x2))), x1), pdec(enc(x0, pk(plus(x1, x2))), x2)) = x0",
   "transform(pdec(enc(x0, pk(x1)), x1)) = x0"]

#guard CTA.deep.sig.rules.length == 7

example : CTA.deep.sig.derivedFollow = true := by decide +kernel

/-- The rules of `CTA` and its equations generate the same equational theory. -/
example {a b : Msg FV PV} :
    Tamarin.EqE (CTA.deep.sig.rules ++ []) a b ↔ Tamarin.EqE (CTA.deep.sig.stated ++ []) a b :=
  Signature.eqE_stated (by decide +kernel) []

/-- A signature with a rule that is listed as derived and does not follow from the equations:
    the theory states `f(g(x)) = x`, and the rule is `g(f(x)) = x`. -/
def notDerived : Signature :=
  { funs := [⟨"f", 1, false⟩, ⟨"g", 1, false⟩],
    rules := [⟨.app "g" [.app "f" [.var 0]], .var 0⟩, ⟨.app "f" [.app "g" [.var 0]], .var 0⟩],
    derived := [⟨.app "g" [.app "f" [.var 0]], .var 0⟩] }

#guard notDerived.equations.map (fun e => e.lhs.spthy ++ " = " ++ e.rhs.spthy) = ["f(g(x0)) = x0"]

/-- The check fails for it, and the signature is outside the fragment. With the rule as an
    equation of the theory it is in the fragment. -/
example : notDerived.derivedFollow = false ∧ sigInFragmentK notDerived = false ∧
    sigInFragmentK { notDerived with derived := [] } = true := by decide +kernel

#guard (Theory.fragmentReport ⟨notDerived, [], [], []⟩).1 =
  ["a derived rule that does not follow from the equations of the theory"]

/-! ## The adversary's deconstruction rules come from the equations of the theory

  The book's attacker has a deconstruction rule for each equation of a destructor that the
  theory states (`destKRules`, `Tamarin/Semantics/MessageDeduction.lean`), and none for a derived rule. A signature
  in which a destructor has a derived rule is outside the fragment. -/

/-- A destructor with a derived rule: the theory states `f(g(x)) = x` for the destructor `f`,
    and the derived rule is the instance `f(g(g(x))) = g(x)` of this equation. -/
def destrDerived : Signature :=
  { funs := [⟨"f", 1, false⟩, ⟨"g", 1, false⟩], destructors := ["f"],
    rules := [⟨.app "f" [.app "g" [.app "g" [.var 0]]], .app "g" [.var 0]⟩,
      ⟨.app "f" [.app "g" [.var 0]], .var 0⟩],
    derived := [⟨.app "f" [.app "g" [.app "g" [.var 0]]], .app "g" [.var 0]⟩] }

#guard (destKRules destrDerived).map (·.name) = ["Dest_f"]

/-- The derived rule follows from the equation, and the signature is outside the fragment
    because the rule is for a destructor. Without the derived rule it is in the fragment. -/
example : destrDerived.derivedFollow = true ∧ derivedNoDestr destrDerived = false ∧
    sigInFragmentK destrDerived = false ∧
    sigInFragmentK { destrDerived with rules := destrDerived.stated, derived := [] } = true := by
  decide +kernel

#guard (Theory.fragmentReport ⟨destrDerived, [], [], []⟩).1 = ["a destructor with a derived rule"]

/-- For `CTA`, which has derived rules and no destructor, the condition holds. -/
example : destrInFragment CTA.deep.sig = true := by decide +kernel
