/-
  Tests of `#tamarin_semantics_iff` for theories with the subterm relation `<<` (design document
  §15): a formula with an atom `s << t` is in the fragment if the signature is one on which the
  DSL's subterm relation is the book's (`TamarinDyLean.subtermInFragment`), and the command then
  proves `L.semantics_iff` for the lemma, without hypotheses and with Lean's standard axioms only.

  Each theory has a module of its own in `TamarinTests/SemanticsIffSubterm/`: the corpus theories with
  `<<`, which are the example of the paper that introduced the relation (`YellowTest`), its
  bi-system (`YellowDiffTest`), and three regression tests of Tamarin
  (`SoundnessSubtermWitness`, `SubtermWitnessPublic`, `ProofMethodExhaustion`); and a theory
  with `<<` on a user-defined AC symbol (`ContraSubAC`). All their lemmas are in the fragment.

  The file also checks the fragment's verdict on a formula with `<<`: none for a signature with
  pairing, with multisets, with numbers or with an AC symbol without a neutral element, and for
  each other signature the reason that names what is in the way. The theories with numbers and
  `<<` are in `TamarinTests/SemanticsIffNatTests.lean`.
-/
import TamarinTests.SemanticsIffSubterm.YellowTest
import TamarinTests.SemanticsIffSubterm.YellowDiffTest
import TamarinTests.SemanticsIffSubterm.SoundnessSubtermWitness
import TamarinTests.SemanticsIffSubterm.SubtermWitnessPublic
import TamarinTests.SemanticsIffSubterm.ProofMethodExhaustion
import TamarinTests.SemanticsIffSubterm.ContraSubAC

open Tamarin Tamarin.Semantics TamarinDyLean

/-! ## The theories -/

/-- The theory with the restriction `All s t #i. Start(s, t)@i ==> s << t` is in the
    fragment, and its rules are the rules of its data. -/
example : YellowTest.deep.fragmentReport.1 = [] := YellowTest.SemanticsIff.fragment
example : YellowTest.SemanticsIff.RulesCorr := YellowTest.SemanticsIff.rules_corr

/-- Both sides of the bi-system are in the fragment. -/
example : YellowDiffTest.left.deep.fragmentReport.1 = [] := YellowDiffTest.left.SemanticsIff.fragment
example : YellowDiffTest.right.deep.fragmentReport.1 = [] := YellowDiffTest.right.SemanticsIff.fragment

/-- A lemma with `n << h(x)`. -/
example : Holds (FreshValue := FV) (PublicConstant := PV) SoundnessSubtermWitness.deep
    SoundnessSubtermWitness.hidden_nested_subterm.deep ↔ SoundnessSubtermWitness.hidden_nested_subterm :=
  SoundnessSubtermWitness.hidden_nested_subterm.semantics_iff

/-- A lemma with `"c" << x & x << y`. -/
example : Holds (FreshValue := FV) (PublicConstant := PV) SubtermWitnessPublic.deep
    SubtermWitnessPublic.dependent_containers.deep ↔ SubtermWitnessPublic.dependent_containers :=
  SubtermWitnessPublic.dependent_containers.semantics_iff

/-- A lemma with `<<` on sums of a user-defined AC symbol: `Ex a b #i. A(a, b) @ #i & a << b`,
    where the rule has `A(madd($x, $y), madd($x, madd($y, $z)))`. -/
example : Holds (FreshValue := FV) (PublicConstant := PV) ContraSubAC.deep ContraSubAC.sub_exists.deep ↔
    ContraSubAC.sub_exists :=
  ContraSubAC.sub_exists.semantics_iff

/-- info: 'ContraSubAC.sub_exists.semantics_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ContraSubAC.sub_exists.semantics_iff

/-- info: 'ProofMethodExhaustion.sibling.semantics_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProofMethodExhaustion.sibling.semantics_iff

/-! ## The fragment's verdict on a formula with `<<` -/

/-- `All x y #i. A(x, y)@i ==> x << y` -/
def subFormula : Formula :=
  .all (.msg ⟨"x", .msg⟩) (.all (.msg ⟨"y", .msg⟩) (.all (.time ⟨"i"⟩)
    (.imp (.action ⟨"A", false, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ ⟨"i"⟩)
      (.subterm (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)))))

/-- The formula is in the fragment with pairing, multisets, numbers, exclusive or,
    Diffie-Hellman, bilinear pairing, user-defined AC symbols (with or without a neutral element),
    and free `union` of any arity. -/
example : subFormula.fragmentIssueK Signature.pairing = none := by decide +kernel
example : subFormula.fragmentIssueK Signature.naturalNumbers = none := by decide +kernel
example : subFormula.fragmentIssueK (Signature.pairing.merge Signature.multisets) = none := by
  decide +kernel
example : subFormula.fragmentIssueK { funs := [⟨"add", 2, false⟩], ac := [{ name := "add" }] } = none := by
  decide +kernel
example : subFormula.fragmentIssueK Signature.exclusiveOr = none := by decide +kernel
example : subFormula.fragmentIssueK Signature.diffieHellman = none := by decide +kernel
example : subFormula.fragmentIssueK Signature.bilinearPairing = none := by decide +kernel
example : subFormula.fragmentIssueK
    { funs := [⟨"xorr", 2, false⟩, ⟨"zeroo", 0, false⟩], ac := [{ name := "xorr", unit := some "zeroo" }] } = none := by
  decide +kernel
example : subFormula.fragmentIssueK { funs := [⟨"union", 3, false⟩] } = none := by decide +kernel
example : subFormula.fragmentIssueK
    { funs := [⟨"f", 1, false⟩, ⟨"g", 1, false⟩], rules := [⟨.app "f" [.var 0], .var 0⟩],
      derived := [⟨.app "g" [.var 0], .var 0⟩] } =
    some "subterm relation with derived rules whose left-hand side has no stated redex" := by
  decide +kernel

/-- The verdict is that of the check as `Correspondence/Fragment.lean` defines it. -/
example (sig : Signature) : subFormula.fragmentIssue sig = subFormula.fragmentIssueK sig :=
  Formula.fragmentIssue_eq sig subFormula
