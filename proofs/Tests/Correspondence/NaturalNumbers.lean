/-
  Tests of `#tamarin_semantics_iff` for theories with the built-in `natural-numbers` (design
  document §15.8): the theorem `semantics_iff_dsl` covers them, and the command proves its
  hypotheses for each theory, and `L.semantics_iff` for each lemma `L` of the fragment, without
  hypotheses and with Lean's standard axioms only.

  Each theory has a module of its own in `Tests/Correspondence/NaturalNumbers/`. `NatSubtermSorts` is the
  corpus theory `examples/regression/trace/nat-subterm-sorts.spthy`: its twelve lemmas are in
  the fragment, nine of them with the subterm relation `<<` between numbers and other
  messages. `NatCounter` is a counter with `%1` and `%+` in its rules and in the formulas of
  its lemmas, and with `<<` in a restriction and in lemmas. The second corpus theory with the
  built-in, `partial-evaluation-export.spthy`, has explicit rule variants and is outside the
  fragment for that reason, as every theory with such variants is.
-/
import Correspondence.NaturalNumbers.NatSubtermSorts
import Correspondence.NaturalNumbers.NatCounter
import Regression.SAPIC.SapicDPartialEvaluationExport

open Tamarin Tamarin.Semantics TamarinDyLean

/-- The theories above are in the fragment, by the kernel's evaluation of the report. -/
example : NatSubtermSorts.deep.fragmentFailsK = [] := by decide
example : NatCounter.deep.fragmentFailsK = [] := by decide

#guard NatSubtermSorts.semanticsFragment == "in (12 of 12 lemmas)"
#guard NatCounter.semanticsFragment == "in (8 of 8 lemmas)"
#guard PartialEvaluationExport.semanticsFragment == "out: explicit rule variants"

/-- The built-in as it is declared meets the fragment's condition, alone and with the other
    built-ins. -/
example : natInFragment Signature.naturalNumbers = true ∧
    natInFragment (Signature.naturalNumbers.merge Signature.multisets) = true := by
  decide

/-- The condition of the fragment, on signatures that do not meet it: a function symbol with
    the name of `%1` or `%+`, an equation that mentions `%+`, and a user-defined AC symbol with
    the name of `%+`. -/
example : natInFragment { funs := [⟨"%1", 0, false⟩], nat := true } = false := by decide
example : natInFragment { funs := [⟨"%+", 2, false⟩], nat := true } = false := by decide
example : natInFragment
    { funs := [⟨"f", 1, false⟩], rules := [⟨.app "f" [.app "%+" [.var 0, .var 1]], .var 0⟩],
      nat := true } = false := by
  decide
example : natInFragment { funs := [⟨"%+", 2, false⟩], ac := [{ name := "%+" }], nat := true } = false := by
  decide

/-- `%+` is not reducible: a formula may use it. -/
example : isReducible Signature.naturalNumbers "%+" = false := by decide

/-- Terms with numbers. In a theory with the built-in, `%x %+ %1` is declared, and so is a
    message variable in the place of a number of a fact; `%x %+ y` and `%x %+ 'a'` are not,
    since `%+` takes numbers, nor is a constant with a quote. Without the built-in, a variable
    `%x` is not declared. -/
example : Term.declared Signature.naturalNumbers
    (.app "%+" [.var ⟨"x", .nat⟩, .app "%1" []]) = true := by decide
example : Term.declared Signature.naturalNumbers
    (.app "%+" [.var ⟨"x", .nat⟩, .var ⟨"y", .msg⟩]) = false := by decide
example : Term.declared Signature.naturalNumbers
    (.app "%+" [.var ⟨"x", .nat⟩, .pub "a"]) = false := by decide
example : Term.declared Signature.naturalNumbers (.pub "'11") = false := by decide
example : Term.declared Signature.naturalNumbers (.pub "a") = true := by decide
example : Term.declared {} (.var ⟨"x", .nat⟩) = false := by decide

/-- The re-encoding of the public constants (`Correspondence/Numbers.lean`): it leaves a constant
    without a quote as it is, and puts a zero byte in front of the literal that spells the
    number two, which then spells no number. -/
example : encLit "abc".toUTF8 = "abc".toUTF8 := encLit_of_noQuote (by decide)
#guard isNumLit "'11".toUTF8
#guard !isNumLit "'".toUTF8 && !isNumLit "'12".toUTF8 && !isNumLit "abc".toUTF8
#guard (encLit "'11".toUTF8).data.toList == 0 :: "'11".toUTF8.data.toList
#guard !isNumLit (encLit "'11".toUTF8)
#guard (decLit (encLit "'11".toUTF8)).data.toList == "'11".toUTF8.data.toList
