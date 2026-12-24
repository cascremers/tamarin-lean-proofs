/-
  Tests of `#tamarin_semantics_iff` for bi-systems (diff mode; design document §15.9): each side of a
  bi-system is an ordinary theory, and the command proves `L.semantics_iff` for each lemma `L` of each
  side that is in the fragment, without hypotheses and with Lean's standard axioms only. The
  equivalence statement of a bi-system has no meaning in the semantics, and nothing is proven
  about it.

  Each bi-system has a module of its own in `TamarinTests/SemanticsIffDiff/`: the example of the book's
  chapter on observational equivalence (`ObsEquiv`), two further theories without algorithmic
  built-ins (`InputOutput`, `RfidFeldhofer`), one with the built-ins `xor` and `multiset`
  (`CH07UK3`), and one with `multiset` (`AletheaSelAnonymity`).
-/
import TamarinTests.SemanticsIffDiff.ObsEquiv
import TamarinTests.SemanticsIffDiff.InputOutput
import TamarinTests.SemanticsIffDiff.RfidFeldhofer
import TamarinTests.SemanticsIffDiff.CH07UK3
import TamarinTests.SemanticsIffDiff.AletheaSelAnonymity

open Tamarin Tamarin.Semantics TamarinDyLean

/-- The shared hypotheses are proven once per bi-system, those of a side per side. -/
example : BytesDisjoint := ObservationalEquivalenceExample.SemanticsIff.bytes_disjoint
example : ObservationalEquivalenceExample.left.deep.fragmentReport.1 = [] :=
  ObservationalEquivalenceExample.left.SemanticsIff.fragment
example : ObservationalEquivalenceExample.right.SemanticsIff.RulesCorr :=
  ObservationalEquivalenceExample.right.SemanticsIff.rules_corr
