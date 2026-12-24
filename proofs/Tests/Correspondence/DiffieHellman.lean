/-
  Tests of `#tamarin_semantics_iff` for theories with the built-ins `diffie-hellman` and
  `bilinear-pairing` (design document §15.8): the theorem `semantics_iff_dsl` covers them, alone and
  together with `multiset` and `xor`, and the command proves its hypotheses for each theory, and
  `L.semantics_iff` for each lemma `L`, without hypotheses and with Lean's standard axioms only.

  Each theory has a module of its own in `Tests/Correspondence/DiffieHellman/`. Three have the built-in
  `diffie-hellman` (`DHExample`, `SignedDH`, `NAXOS`), two have `bilinear-pairing` (`RYY`, and
  `Scott` with the constant `DH_neutral` in a restriction), one has `bilinear-pairing` and
  `multiset` (`Joux`), and one has `diffie-hellman` and `multiset` (`UMThreePass`). All lemmas
  of the seven theories are in the fragment: none has a power, a product, an inverse, a point
  multiplication or a pairing in its formula.

  Two theories of `examples/csf26-ac` combine the built-ins with a user-defined AC symbol,
  `add/2 [AC]` with an element destructor: `ACUMThreePass` (`diffie-hellman`), and
  `Tests/Correspondence/AssociativeCommutative/SemanticsIffACJoux.lean` (`bilinear-pairing`; the theory repeats the name `Joux`,
  so its module is with its theory).
-/
import Correspondence.DiffieHellman.DHExample
import Correspondence.DiffieHellman.SignedDH
import Correspondence.DiffieHellman.NAXOS
import Correspondence.DiffieHellman.RYY
import Correspondence.DiffieHellman.Scott
import Correspondence.DiffieHellman.Joux
import Correspondence.DiffieHellman.UMThreePass
import Correspondence.DiffieHellman.ACUMThreePass

open Tamarin Tamarin.Semantics TamarinDyLean

/-- The theories above are in the fragment, by the kernel's evaluation of the report. -/
example : ex1.deep.fragmentFailsK = [] := by decide
example : RYY.deep.fragmentFailsK = [] := by decide
example : Scott.deep.fragmentFailsK = [] := by decide
example : UM_three_pass_combined_fixed.deep.fragmentFailsK = [] := by decide

/-- The built-ins as they are declared meet the fragment's condition. -/
example : dhInFragment Signature.diffieHellman = true ∧ dhInFragment Signature.bilinearPairing = true := by
  decide

/-- The condition of the fragment, on signatures that do not meet it: an equation that
    mentions `^`, a private `^`, a second `inv` with two arguments, and a user-defined AC
    symbol with the name of `*`, or with the neutral element `1`. A user-defined AC symbol
    with a name of its own is allowed. -/
example : dhInFragment
    { Signature.diffieHellman with rules := [⟨.app "f" [.app "exp" [.var 0, .var 1]], .var 0⟩] } = false := by
  decide
example : dhInFragment
    { funs := [⟨"exp", 2, true⟩, ⟨"mult", 2, false⟩, ⟨"inv", 1, false⟩, ⟨"one", 0, false⟩,
               ⟨"DH_neutral", 0, false⟩], dh := true } = false := by
  decide
example : dhInFragment
    { Signature.diffieHellman with funs := Signature.diffieHellman.funs ++ [⟨"inv", 2, false⟩] } = false := by
  decide
example : dhInFragment { Signature.diffieHellman with ac := [{ name := "mult" }] } = false := by decide
example : dhInFragment
    { Signature.diffieHellman with ac := [{ name := "plus", unit := some "one" }] } = false := by decide
example : dhInFragment { Signature.diffieHellman with ac := [{ name := "plus" }] } = true := by decide

/-- `^`, `*` and `inv` are reducible, and with `bilinear-pairing` so are `pmult` and `em`. The
    constants `1` and `DH_neutral` are not. -/
example : isReducible Signature.diffieHellman "exp" = true ∧ isReducible Signature.diffieHellman "mult" = true ∧
    isReducible Signature.diffieHellman "inv" = true ∧ isReducible Signature.diffieHellman "one" = false ∧
    isReducible Signature.diffieHellman "DH_neutral" = false ∧
    isReducible Signature.diffieHellman "pmult" = false ∧
    isReducible Signature.bilinearPairing "pmult" = true ∧ isReducible Signature.bilinearPairing "em" = true := by
  decide

/-- The formula `All x y #i. A(x^y) @ i ==> F` is outside the fragment, and the formula
    `All x #i. A(x) @ i ==> not (x = 1)` is inside it. -/
example : (Formula.all (.msg ⟨"x", .msg⟩) (.all (.msg ⟨"y", .msg⟩) (.all (.time ⟨"i"⟩)
    (.imp (.action ⟨"A", false, [.app "exp" [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩ ⟨"i"⟩) .false)))).fragmentIssueK
      Signature.diffieHellman = some "reducible function symbol" := by
  decide
example : (Formula.all (.msg ⟨"x", .msg⟩) (.all (.time ⟨"i"⟩)
    (.imp (.action ⟨"A", false, [.var ⟨"x", .msg⟩]⟩ ⟨"i"⟩)
      (.not (.eq (.var ⟨"x", .msg⟩) (.app "one" [])))))).fragmentIssueK Signature.diffieHellman = none := by
  decide
