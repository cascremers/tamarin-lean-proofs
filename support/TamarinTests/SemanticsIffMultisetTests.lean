/-
  Tests of `#tamarin_semantics_iff` for theories with the built-ins `multiset` and `xor` and with
  user-defined AC symbols (design document §15.8): the theorem `semantics_iff_dsl` covers them, and
  the command proves its hypotheses for each theory, and `L.semantics_iff` for each lemma `L`,
  without hypotheses and with Lean's standard axioms only.

  Each theory has a module of its own in `TamarinTests/SemanticsIffMultiset/`. Three have the built-in
  `multiset` (`Counter`, `AletheaSel`, `PR1`), two the built-in `xor` (`CRxor`, `KCL07`), and one
  has both (`FiveGAka`). The theory `CH07` of `examples/features/xor` is in the fragment as well,
  although its rule `reader2` contains the variable `hash` only below `XOR` in its premises (the
  check below).

  Theories with user-defined AC symbols (`f/2 [AC]`). `ACYubiHSM` has `add/2 [AC]` with an element
  destructor. The other theories of `examples/csf26-ac` repeat the names of theories of this
  library, so their modules are with their theories: `TamarinTestsAlt/SemanticsIffACCounter.lean` and
  `TamarinTestsAlt/SemanticsIffACYubikey.lean` (`add/2 [AC]` with an element destructor),
  `TamarinTestsAlt/SemanticsIffACLAK06.lean` and `TamarinTestsAlt3/SemanticsIffACCRxor.lean` (`xorr/2 [AC]`
  with the neutral element `zeroo`), and `TamarinTests5G/SemanticsIffACAKABindFix.lean` (the built-in
  `xor` together with `add/2 [AC]`).
-/
import TamarinTests.SemanticsIffMultiset.Counter
import TamarinTests.SemanticsIffMultiset.AletheaSel
import TamarinTests.SemanticsIffMultiset.PR1
import TamarinTests.SemanticsIffMultiset.CRxor
import TamarinTests.SemanticsIffMultiset.KCL07
import TamarinTests.SemanticsIffMultiset.FiveGAka
import TamarinTests.SemanticsIffMultiset.ACYubiHSM
import TamarinTests.XorCH07

open Tamarin Tamarin.Semantics TamarinDyLean

/-- The theories above are in the fragment, by the kernel's evaluation of the report. -/
example : counter.deep.fragmentFailsK = [] := by decide
example : CRXOR.deep.fragmentFailsK = [] := by decide

/-- So is `CH07`. Its rule `reader2` has a variable that the premises contain only below
    `XOR`; the fragment does not ask that the premises bind the variables of a rule (decision
    D345). -/
example : CH07.deep.fragmentFailsK = [] := by decide

/-- The conditions of the fragment on the two built-ins, on signatures that do not meet them:
    an equation that mentions `+`, a private `+`, and an equation that rewrites `zero`. -/
example : multisetInFragment
    { Signature.multisets with rules := [⟨.app "f" [.app "union" [.var 0, .var 1]], .var 0⟩] } = false := by
  decide
example : multisetInFragment { funs := [⟨"union", 2, true⟩], multiset := true } = false := by decide
example : xorInFragment
    { Signature.exclusiveOr with rules := [⟨.app "zero" [], .app "one" []⟩] } = false := by decide
example : multisetInFragment Signature.multisets = true ∧ xorInFragment Signature.exclusiveOr = true := by
  decide

/-- The conditions of the fragment on user-defined AC symbols. A symbol with an element
    destructor, and one with a neutral element, are in the fragment. A symbol with both is not,
    nor is a private symbol with an element destructor, nor one that an equation mentions. -/
example : acInFragment
    { funs := [⟨"add", 2, false⟩, ⟨"el", 1, false⟩], destructors := ["el"],
      ac := [⟨"add", none, some "el"⟩] } = true := by decide
example : acInFragment
    { funs := [⟨"xorr", 2, false⟩, ⟨"zeroo", 0, false⟩],
      ac := [⟨"xorr", some "zeroo", none⟩] } = true := by decide
example : acInFragment
    { funs := [⟨"xorr", 2, false⟩, ⟨"zeroo", 0, false⟩, ⟨"el", 1, false⟩], destructors := ["el"],
      ac := [⟨"xorr", some "zeroo", some "el"⟩] } = false := by decide
example : acInFragment
    { funs := [⟨"add", 2, true⟩, ⟨"el", 1, false⟩], destructors := ["el"],
      ac := [⟨"add", none, some "el"⟩] } = false := by decide
example : acInFragment
    { funs := [⟨"add", 2, false⟩, ⟨"f", 1, false⟩],
      rules := [⟨.app "f" [.app "add" [.var 0, .var 1]], .var 0⟩],
      ac := [⟨"add", none, none⟩] } = false := by decide

/-- A user-defined AC symbol with a neutral element is reducible, one without is not. -/
example : isReducible { ac := [⟨"xorr", some "zeroo", none⟩] } "xorr" = true ∧
    isReducible { ac := [⟨"add", none, some "el"⟩] } "add" = false := by decide

/-- `XOR` is reducible, `+` is not. -/
example : isReducible Signature.exclusiveOr "xor" = true ∧ isReducible Signature.multisets "union" = false := by
  decide
